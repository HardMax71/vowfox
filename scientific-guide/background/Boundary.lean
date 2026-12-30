import Realize

/- Exact characterization for the fieldless Fox table. Quantification over
   the whole string universe would let unobservable garbage refute necessity. -/
namespace Boundary
open Fox Tables Realize Residual

abbrev Good (es xs : List String) := ∀ e ∈ xs, e ∈ es
def project (es xs : List String) := xs.filter (fun x => x ∈ es)
def mask (es : List String) (f : Demand) : Demand := fun h e =>
  if e ∈ es then f (project es h) e else .denied "unlisted" (by decide)

theorem legal (es xs : List String) : Good es (project es xs) := by
  intro _ hx
  exact of_decide_eq_true (List.mem_filter.mp hx).2

theorem agree (es : List String) (f : Demand) (h xs : List String)
    (hh : Good es h) (hx : Good es xs) :
    expected (mask es f) h xs = expected f h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih =>
    have ha := hx a (by simp)
    have keep : project es h = h :=
      List.filter_eq_self.mpr fun x mem => decide_eq_true (hh x mem)
    have more : Good es (h ++ [a]) := by
      intro x mem
      rcases List.mem_append.mp mem with l | r
      · exact hh _ l
      · simpa [List.mem_singleton.mp r] using ha
    rw [expected, expected, ih _ more (fun x mem => hx x (by simp [mem]))]
    simp [mask,ha,keep]

def Fits (es : List String) (f : Demand) :=
  ∃ ss ws g, Closed ss es ws g ∧ Correct (program ss es ws g) ∧
    ∀ xs, Good es xs →
      (run (program ss es ws g) (bare "fresh") xs).map (List.map observe) =
        .ok (expected f [] xs)

def step (g : TableFn) (s e : String) := after s (g s e)
def save (es : List String) (g : TableFn) (h : List String) :=
  (project es h).foldl (step g) "fresh"

private theorem point (g : TableFn) (f : Demand) (s : String) (h xs : List String)
    (e : String) (eq : (reference g s (xs ++ [e])).map observe =
                    expected f h (xs ++ [e])) :
    observe (answer (g (xs.foldl (step g) s) e)) = (f (h ++ xs) e).observe := by
  induction xs generalizing s h with
  | nil => simpa [reference, expected] using eq
  | cons a xs ih =>
    rw [List.cons_append, reference, List.map_cons, expected, List.cons.injEq] at eq
    simpa [step] using ih _ _ eq.2

private theorem inj : Function.Injective View.observe := by
  intro a b eq
  cases a <;> cases b <;> simp_all [View.observe]

private theorem necessary (es : List String) (f : Demand) (fits : Fits es f) :
    es.Nodup ∧ (∃ e ∈ es, ∃ ws, f [] e = .issued ws) ∧
    Cover (mask es f) ∧ RefusalStable (mask es f) := by
  obtain ⟨ss,ws,g,closed,_,traces⟩ := fits
  have out (xs : List String) (hx : Good es xs) (e : String) (he : e ∈ es) :
      observe (answer (g (xs.foldl (step g) "fresh") e)) = (f xs e).observe := by
    have ok : Good es (xs ++ [e]) := by
      intro a mem
      rcases List.mem_append.mp mem with l | r
      · exact hx _ l
      · simpa [List.mem_singleton.mp r] using he
    have eq := traces _ ok
    rw [all_traces _ _ _ _ (reachable closed) _ closed.fresh _ ok] at eq
    exact point g f "fresh" [] xs e (Except.ok.inj eq)
  have enough (u v : List String) (eq : save es g u = save es g v) :
      Same (mask es f) u v := by
    intro more e
    unfold mask
    split
    · rename_i he
      apply inj
      rw [← out _ (legal _ _) _ he, ← out _ (legal _ _) _ he]
      simp only [save,project,List.filter_append,List.foldl_append] at eq ⊢
      rw [eq]
    · rfl
  refine ⟨closed.events,?_,⟨ss,save es g,?_,enough⟩,?_⟩
  · obtain ⟨e,he,t,work,hg⟩ := closed.opens
    refine ⟨e,he,work,inj ?_⟩
    rw [← out [] (by simp [Good]) e he, List.foldl_nil, hg]
    simp [observe,answer,View.observe,bare,List.map_map,Function.comp_def]
  · have member (xs : List String) (legal' : Good es xs) (s : String) (mem : s ∈ ss) :
        xs.foldl (step g) s ∈ ss := by
      induction xs generalizing s with
      | nil => exact mem
      | cons a xs ih =>
        exact ih (fun x hx => legal' x (by simp [hx])) _
          (reachable closed _ mem a (legal' a (by simp)))
    exact fun h => member _ (legal es h) _ closed.fresh
  · intro h e why written denied
    apply enough
    by_cases he : e ∈ es
    · rw [mask,ite_eq_left he] at denied
      have eq := out _ (legal es h) e he
      rw [denied] at eq
      change observe (answer (g (save es g h) e)) = .error why at eq
      have last : save es g (h ++ [e]) = step g (save es g h) e := by
        simp [save,project,he,List.foldl_append]
      rw [last,step]
      cases cell : g (save es g h) e with
      | refuse => rfl
      | accept => simp [cell,answer,observe] at eq
    · simp [save,project,he]

theorem exact_boundary (es : List String) (f : Demand) :
    Fits es f ↔ es.Nodup ∧ (∃ e ∈ es, ∃ ws, f [] e = .issued ws) ∧
      Cover (mask es f) ∧ RefusalStable (mask es f) := by
  refine ⟨necessary es f, ?_⟩
  rintro ⟨nd,⟨e,he,ws,start⟩,cover,stable⟩
  obtain ⟨ss,sinks,g,closed,ok,eq⟩ := build (mask es f) cover stable es nd
    ⟨e,he,ws,by simp [mask,he,project,start]⟩
  exact ⟨ss,sinks,g,closed,ok,fun xs hx =>
    (eq xs hx).trans (congrArg Except.ok (agree es f [] xs (by simp [Good]) hx))⟩

#print axioms exact_boundary
end Boundary
