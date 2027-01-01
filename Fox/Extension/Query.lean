import Fox.Decision.Normalize
import Fox.Decision.Soundness

/- Extension checks share one compiler for local obligations. Its semantics
   quantify over answers to the original handler, including refusals. -/
namespace Fox.Extension
open Expr

abbrev Predicate := Route → Assignment → Answer → Prop

def Ensures (m : Program) (P : Predicate) :=
  ∀ r ∈ m.routes, ∀ ρ, r.domain.Holds ρ →
    ∀ a, r.handler.Answers ρ a → P r ρ a

private def clause (label : String) (r : Route) (b : Rule) (post : Expr) : List Query :=
  if post = yes then [] else [VC.violation r b label post]

def checks (m : Program) (label : String) (post : Route → Answer → Expr) :=
  m.routes.flatMap fun r => r.rules.flatMap fun b => clause label r b (post r b.result)

theorem all_flatMap {α} {xs : List α} {f : α → List Query} :
    AllSatisfied (xs.flatMap f) ↔ ∀ x ∈ xs, AllSatisfied (f x) := by
  constructor
  · intro h x mem q hq
    exact h q (List.mem_flatMap.mpr ⟨x,mem,hq⟩)
  · intro h q hq
    obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp hq
    exact h x hx q hq

private theorem clause_iff (label r b post) :
    AllSatisfied (clause label r b post) ↔
      ∀ ρ, r.domain.Holds ρ → b.enabled.Holds ρ → post.Holds ρ := by
  unfold clause
  split
  · rename_i eq
    simp [eq,AllSatisfied]
  · simp [AllSatisfied.single,VC.violation,VC.exclude,Query.Valid]

theorem checks_iff {m label post P}
    (exact : ∀ r a ρ, (post r a : Expr).Holds ρ ↔ P r ρ (evaluateAnswer ρ a)) :
    AllSatisfied (checks m label post) ↔ Ensures m P := by
  simp only [checks,all_flatMap,clause_iff,exact]
  constructor
  · intro valid r hr ρ dom a answer
    obtain ⟨_,mem,en,rfl⟩ := (Core.compilation_preserves_semantics ..).mpr answer
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    exact valid r hr b hb ρ dom en
  · intro valid r hr b hb ρ dom en
    apply valid r hr ρ dom
    exact (Core.compilation_preserves_semantics ..).mp
      ⟨Rule.denote ρ b,List.mem_map.mpr ⟨b,hb,rfl⟩,en,rfl⟩

def field (r : Record) (k : String) := (r.fields.lookup k).getD (.num 0)

def same (keys : List String) (a b : String → Expr) :=
  every (keys.map fun f => op "==" (a f) (b f))

def EqualOn (keys : List String) (a b : String → Int) :=
  ∀ f ∈ keys, a f = b f

def read (r : Record) (k : String) := (field r k).val []
def prev (k : String) := var ("state_" ++ k)
def event (k : String) := var ("event_" ++ k)

theorem read_evaluated (r : Record) (ρ k) : read (r.evaluate ρ) k = (field r k).val ρ := by
  simp only [read,field,Record.evaluate,field_lookup]
  cases r.fields.lookup k <;> rfl

theorem same_iff (keys a b ρ) :
    (same keys a b).Holds ρ ↔ EqualOn keys (fun k => (a k).val ρ) (fun k => (b k).val ρ) := by
  simp only [same,every_holds,List.forall_mem_map,EqualOn,Proof.Normalize.holdsEq]

end Fox.Extension
