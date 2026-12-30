import Complete
import Residual

/- From finite observations to a *complete* Fox decision program.
   Observe refusals by reason and commits by the entire ordered work list.
   The compiler is free to name its private control states. -/
namespace Realize
open Fox Tables Residual

inductive View where
  | denied (reason : String) (written : reason ≠ "")
  | issued (work : List String)

abbrev System := Control String View
abbrev Demand := Requirement String View
abbrev Visible := Except String (List String)

def View.observe : View → Visible
  | .denied why _ => .error why
  | .issued ws => .ok ws

def observe : Answer → Visible
  | .reject why => .error why
  | .commit _ ws => .ok (ws.map Record.tag)

def expected (f : Demand) (h : List String) : List String → List Visible
  | [] => []
  | e :: tail => (f h e).observe :: expected f (h ++ [e]) tail

-- Refusing an ordinary input does not save a new business record.
def RefusalStable (f : Demand) :=
  ∀ h e why nonempty, f h e = .denied why nonempty → Same f h (h ++ [e])

private def uniq : List String → List String
  | [] => []
  | x :: xs => if x ∈ uniq xs then uniq xs else x :: uniq xs

private theorem unique (xs : List String) : (uniq xs).Nodup ∧ ∀ x, x ∈ uniq xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniq]
  | cons a xs ih =>
    rw [uniq]
    split
    · rename_i mem
      refine ⟨ih.1, fun x => ⟨fun h => List.mem_cons_of_mem _ ((ih.2 _).mp h), ?_⟩⟩
      intro hx
      rcases List.mem_cons.mp hx with rfl | m
      · exact mem
      · exact (ih.2 _).mpr m
    · rename_i miss
      exact ⟨List.nodup_cons.mpr ⟨miss,ih.1⟩,by simp [ih.2]⟩

private def live (s : String) := String.ofList ('L' :: s.toList)
private def read (m : System) (s : String) :=
  if s = "fresh" then m.start else String.ofList s.toList.tail

private theorem distinct (s : String) : live s ≠ "fresh" := by
  intro eq
  have contra := congrArg String.toList eq
  simp only [live,String.toList_ofList] at contra
  exact (by decide : 'L' ≠ 'f') (List.cons.inj contra).1

private theorem recover (m : System) (s : String) : read m (live s) = s := by
  rw [read,ite_eq_right (distinct s)]
  simp [live]

def table (m : System) (s e : String) : Reply :=
  match m.emit (read m s) e with
  | .denied why _ => .refuse why
  | .issued ws => .accept (live (m.move (read m s) e)) ws

def names (m : System) := uniq ("fresh" :: m.names.map live)
def sinks (m : System) (es : List String) :=
  uniq ((names m).flatMap fun s => es.flatMap fun e =>
    match m.emit (read m s) e with
    | .denied _ _ => []
    | .issued ws => ws)

private theorem legal (m : System) (s : String) (hs : s ∈ names m) :
    read m s ∈ m.names := by
  rcases List.mem_cons.mp (((unique _).2 s).mp hs) with rfl | other
  · simpa [read] using m.initial
  · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp other
    rw [recover]
    exact mem

theorem ready (m : System) (es : List String) (nodup : es.Nodup)
    (openable : ∃ e ∈ es, ∃ ws, m.emit m.start e = .issued ws) :
    Closed (names m) es (sinks m es) (table m) := by
  refine ⟨(unique _).1,nodup,(unique _).1,((unique _).2 _).mpr (by simp),?_,?_⟩
  · obtain ⟨e,he,work,eq⟩ := openable
    exact ⟨e,he,live (m.move m.start e),work,by simp [table,read,eq]⟩
  · intro s hs e he
    unfold table
    cases how : m.emit (read m s) e with
    | denied _ written => exact written
    | issued work =>
      refine ⟨?_,distinct _,?_⟩
      · apply ((unique _).2 _).mpr
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨_,m.closed _ (legal m s hs) e,rfl⟩)
      · intro w hw
        apply ((unique _).2 _).mpr
        apply List.mem_flatMap.mpr
        exact ⟨s,hs,List.mem_flatMap.mpr ⟨e,he,by simp [how,hw]⟩⟩

def Agrees (m : System) (f : Demand) (s : String) (h : List String) :=
  ∀ tail e, m.emit (tail.foldl m.move (read m s)) e = f (h ++ tail) e

theorem simulation (m : System) (f : Demand) (stable : RefusalStable f)
    (s : String) (h xs : List String) (matchNow : Agrees m f s h) :
    (reference (table m) s xs).map observe = expected f h xs := by
  induction xs generalizing s h with
  | nil => rfl
  | cons e xs ih =>
    have now : m.emit (read m s) e = f h e := by simpa using matchNow [] e
    rw [reference, List.map_cons, expected]
    rw [List.cons.injEq]
    constructor
    · unfold table
      rw [now]
      cases f h e <;> simp [answer,observe,bare,View.observe,List.map_map,Function.comp_def]
    · apply ih
      unfold table
      rw [now]
      cases reply : f h e with
      | denied why proof =>
        intro tail x
        exact (matchNow tail x).trans (stable h e why proof reply tail x)
      | issued work =>
        intro tail x
        rw [after,recover]
        simpa [List.append_assoc] using matchNow (e::tail) x

theorem build (f : Demand) (finite : Cover f) (stable : RefusalStable f)
    (es : List String) (nodup : es.Nodup)
    (opening : ∃ e ∈ es, ∃ work, f [] e = .issued work) :
    ∃ ss ws g, Closed ss es ws g ∧ Correct (program ss es ws g) ∧
      ∀ xs : List String, (∀ e ∈ xs, e ∈ es) →
        (run (program ss es ws g) (bare "fresh") xs).map (List.map observe) =
          .ok (expected f [] xs) := by
  obtain ⟨m,ok⟩ := (characterization f).mpr finite
  obtain ⟨e,mem,work,how⟩ := opening
  have admissible := ready m es nodup ⟨e,mem,work,(ok [] e).trans how⟩
  refine ⟨_,_,_,admissible,correct admissible,?_⟩
  intro xs hx
  rw [all_traces _ _ _ _ (reachable admissible) _ admissible.fresh xs hx]
  have first : Agrees m f "fresh" [] := by
    intro tail x
    simpa [Control.state,read] using ok tail x
  exact congrArg Except.ok (simulation m f stable _ _ xs first)

#print axioms build
end Realize
