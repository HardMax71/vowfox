import Fox.ExtensionProof

/- A mathematical version of the transition function in ../clockcase.py.
   The environment presents each eligible day end as exactly one Day. -/
namespace ClockModel
open Fox

set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 4096

inductive Phase | A | B | I | F | G
inductive Request | day | determine | info | fee | infoReply | feeReply

/-- An open case has n.val + 1 eligible day ends remaining. -/
inductive State
  | live (phase : Phase) (n : Fin 20)
  | met
  | miss

def initial : State := .live .A 19

def toll : Request → Phase → Option Phase
  | .info, .A => some .I
  | .fee, .A => some .F
  | .fee, .B => some .G
  | .infoReply, .I => some .B
  | .feeReply, .F => some .A
  | .feeReply, .G => some .B
  | _, _ => none

def counting : Phase → Bool
  | .A | .B => true
  | _ => false

/-- A refusal supplies no work and leaves the monitor where it was. -/
def step : State → Request → Option (String × State)
  | .met, _ => some ("Met", .met)
  | .miss, _ => some ("Miss", .miss)
  | .live p n, .day =>
    if !counting p then some ("Paused", .live p n)
    else if n.val = 0 then some ("Exhausted", .miss)
    else some ("Tick", .live p ⟨n.val - 1, by omega⟩)
  | .live p _, .determine => if counting p then some ("Timely", .met) else none
  | .live p n, e => (toll e p).map (fun q => ("Accepted", .live q n))

def bare (name : String) : Record := ⟨name, []⟩

def port : Request → Record
  | .day => bare "Input.Day"
  | .determine => bare "Input.Determine"
  | .info => bare "Input.Info"
  | .fee => bare "Input.Fee"
  | .infoReply => bare "Input.InfoReply"
  | .feeReply => bare "Input.FeeReply"

def nextState (s : State) (e : Request) : State :=
  match step s e with
  | none => s
  | some (_,t) => t

def run (p : Program) (x : Record) : List Record → Check (List Answer)
  | [] => .ok []
  | e :: es => do
    let a ← decideStep p x e
    let rest ← run p (a.after x) es
    return a :: rest

variable (row : State → Record)

def answer (s : State) (e : Request) : Answer :=
  match step s e with
  | none => .reject "Unavailable"
  | some (w,t) => .commit (row t) [bare ("Work." ++ w)]

/-- The source may keep a newly opened, repeatedly refused case at fresh. -/
def represents (s : State) (x : Record) : Prop :=
  x = row s ∨ (s = initial ∧ x = bare "fresh")

theorem preserves (s : State) (x : Record) (h : represents row s x) (e : Request) :
    represents row (nextState s e) ((answer row s e).after x) := by
  unfold nextState answer
  cases step s e with
  | none => exact h
  | some pair =>
    cases pair
    exact .inl rfl

def expected (s : State) : List Request → List Answer
  | [] => []
  | e :: es => answer row s e :: expected (nextState s e) es

theorem words (typedProgram : Program)
    (decision : ∀ s e, decideStep typedProgram (row s) (port e) = .ok (answer row s e))
    (opening : ∀ e, decideStep typedProgram (bare "fresh") (port e) = .ok (answer row initial e))
    (p : Program) (same : p.routes = typedProgram.routes)
    (s : State) (x : Record) (h : represents row s x) (es : List Request) :
    run p x (es.map port) = .ok (expected row s es) := by
  induction es generalizing s x with
  | nil => rfl
  | cons e es ih =>
    have eq : decideStep p x (port e) = .ok (answer row s e) := by
      unfold decideStep Program.route
      rw [same]
      rcases h with rfl | ⟨rfl,rfl⟩
      · exact decision s e
      · exact opening e
    rw [List.map_cons, run, eq]
    simp only [Except.bind,Bind.bind,ih _ _ (preserves row s x h e),expected,Pure.pure,Except.pure]

def visible : Answer → Except String (List Record)
  | .reject r => .error r
  | .commit _ ws => .ok ws

theorem same (other : State → Record) (s : State) (es : List Request) :
    (expected row s es).map visible = (expected other s es).map visible := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [expected,expected,List.map_cons,List.map_cons,ih]
    unfold answer
    cases step s e with
    | none => rfl
    | some z => cases z; rfl

#print axioms words
#print axioms same
end ClockModel
