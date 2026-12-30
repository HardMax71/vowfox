import Distributed

/- Two sites first receive an arbitrary number of local X marks, then an
   arbitrary number of local Y marks, and finally Query. An absent mark
   gives no input. The three hidden schedules compare equal coordinates,
   the horizontal neighbour, or the vertical neighbour. No answer other
   than the final tile is under the site's control. -/
namespace Tiling

structure Rules (T : Type) where
  east : T → T → Prop
  north : T → T → Prop

variable {T S : Type}

def grid (r : Rules T) (f : Nat → Nat → T) :=
  ∀ i j, r.east (f i j) (f (i+1) j) ∧ r.north (f i j) (f i (j+1))

def joint (r : Rules T) (f g : Nat → Nat → T) :=
  ∀ i j, f i j = g i j ∧
    r.east (f i j) (g (i+1) j) ∧ r.north (f i j) (g i (j+1))

theorem equalized (r : Rules T) (f g : Nat → Nat → T) :
    joint r f g ↔ f = g ∧ grid r f := by
  constructor
  · intro ok
    have same : f = g := funext fun i => funext fun j => (ok i j).1
    subst g
    exact ⟨rfl,fun i j => (ok i j).2⟩
  · rintro ⟨rfl,good⟩ i j
    exact ⟨rfl,good i j⟩

theorem unrestricted (r : Rules T) :
    (∃ f g, joint r f g) ↔ ∃ f, grid r f :=
  ⟨fun ⟨f,_,h⟩ => ⟨f,((equalized _ _ _).mp h).2⟩,
   fun ⟨f,h⟩ => ⟨f,f,(equalized _ _ _).mpr ⟨rfl,h⟩⟩⟩

def times (step : S → S) (s : S) : Nat → S
  | 0 => s
  | i+1 => step (times step s i)

structure Controller (T : Type) where
  State : Type
  states : List State
  all : ∀ s, s ∈ states
  first : State
  x : State → State
  y : State → State
  ask : State → T

def Controller.reply (c : Controller T) (i j : Nat) :=
  c.ask (times c.y (times c.x c.first i) j)

/-- Positive rectangle with identification of opposite sides. -/
def torus (r : Rules T) :=
  ∃ (p q : Nat) (hp : 0 < p) (hq : 0 < q) (tile : Fin p → Fin q → T),
  ∀ (i : Fin p) (j : Fin q),
    r.east (tile i j) (tile ⟨(i.val+1)%p,Nat.mod_lt _ hp⟩ j) ∧
    r.north (tile i j) (tile i ⟨(j.val+1)%q,Nat.mod_lt _ hq⟩)

/-- The possible vectors of outputs from one map applied to all rows. -/
private def images (xs : List S) : Nat → List (List S)
  | 0 => [[]]
  | k+1 => xs.flatMap fun a => (images xs k).map (a :: ·)

private theorem listed (xs : List S) (all : ∀ s, s ∈ xs) (f : S → S) (ys : List S) :
    ys.map f ∈ images xs ys.length := by
  induction ys with
  | nil => simp [images]
  | cons a ys ih =>
    rw [List.length_cons,images,List.map_cons]
    exact List.mem_flatMap.mpr ⟨f a,all _,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

/-- A common repeated power works from every starting row. -/
theorem period (xs : List S) (all : ∀ s, s ∈ xs) (step : S → S) :
    ∃ a p : Nat, 0 < p ∧ ∀ s, times step s a = times step s (a+p) := by
  obtain ⟨a,b,lt,eq⟩ := Distributed.Ticks.repetition (images xs xs.length)
    (fun n => xs.map (fun s => times step s n))
    (fun _ => listed xs all _ xs)
  refine ⟨a,b-a,by omega,fun s => ?_⟩
  rw [show a+(b-a) = b by omega]
  exact List.map_inj_left.mp eq s (all s)

private theorem wrap (step : S → S) (a p : Nat)
    (eq : ∀ s, times step s a = times step s (a+p)) (s : S) (i : Fin p) :
    times step s (a+((i.val+1)%p)) = times step s (a+i.val+1) := by
  by_cases lt : i.val+1 < p
  · rw [Nat.mod_eq_of_lt lt,Nat.add_assoc]
  · have last : i.val+1 = p := by omega
    rw [Nat.add_assoc,last,Nat.mod_self,Nat.add_zero,eq s]

theorem extract (r : Rules T) (c : Controller T) (ok : grid r c.reply) :
    torus r := by
  obtain ⟨a,p,hp,hx⟩ := period c.states c.all c.x
  obtain ⟨b,q,hq,hy⟩ := period c.states c.all c.y
  refine ⟨p,q,hp,hq,fun i j => c.reply (a+i.val) (b+j.val),fun i j => ?_⟩
  have good := ok (a+i.val) (b+j.val)
  unfold Controller.reply at good ⊢
  dsimp only
  rw [wrap _ _ _ hx _ i,wrap _ _ _ hy _ j]
  exact good

def position {p : Nat} (hp : 0 < p) (n : Nat) : Fin p := ⟨n % p,Nat.mod_lt _ hp⟩

def machine {p q : Nat} (hp : 0 < p) (hq : 0 < q) (tile : Fin p → Fin q → T) :
    Controller T where
  State := Fin p × Fin q
  states := (List.finRange p).flatMap fun i => (List.finRange q).map (i,·)
  all := by
    rintro ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩
  first := (position hp 0,position hq 0)
  x s := (position hp (s.1.val+1),s.2)
  y s := (s.1,position hq (s.2.val+1))
  ask s := tile s.1 s.2

private theorem next {p : Nat} (hp : 0 < p) (i : Nat) :
    position hp ((position hp i).val+1) = position hp (i+1) := by
  apply Fin.ext
  exact Nat.mod_add_mod i p 1

theorem machine_reply {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (tile : Fin p → Fin q → T) (i j : Nat) :
    (machine hp hq tile).reply i j = tile (position hp i) (position hq j) := by
  let c := machine hp hq tile
  have xrow : times c.x c.first i = (position hp i,position hq 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [times,ih]
      exact congrArg (·, position hq 0) (next hp i)
  have yrow : times c.y (times c.x c.first i) j = (position hp i,position hq j) := by
    induction j with
    | zero => exact xrow
    | succ j ih =>
      rw [times,ih]
      exact congrArg (position hp i, ·) (next hq j)
  exact congrArg c.ask yrow

theorem criterion (r : Rules T) :
    (∃ c : Controller T, grid r c.reply) ↔ torus r := by
  constructor
  · rintro ⟨c,ok⟩
    exact extract r c ok
  · rintro ⟨p,q,hp,hq,tile,ok⟩
    refine ⟨machine hp hq tile,fun i j => ?_⟩
    simp only [machine_reply]
    have h := ok (position hp i) (position hq j)
    change r.east _ (tile (position hp ((position hp i).val+1)) _) ∧
      r.north _ (tile _ (position hq ((position hq j).val+1))) at h
    rw [next,next] at h
    exact h

theorem two_desks (r : Rules T) :
    (∃ c d : Controller T, joint r c.reply d.reply) ↔ torus r := by
  rw [← criterion]
  exact ⟨fun ⟨c,d,h⟩ => ⟨c,((equalized _ _ _).mp h).2⟩,
         fun ⟨c,h⟩ => ⟨c,c,(equalized _ _ _).mpr ⟨rfl,h⟩⟩⟩

#print axioms unrestricted
#print axioms criterion
#print axioms two_desks
end Tiling
