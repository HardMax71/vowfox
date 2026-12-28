import Fox.Flow.Batch
import Fox.Flow.Assertion

/- The generated application constructs a model from typed values.
   Declaration order is observable for clocks and input enumeration.
   Neither parsing nor graph search is part of the executable module. -/
namespace Fox.Flow.Build

inductive Declaration where
  | participant (worker : Role) (name : String) (finish : List String)
  | link (source target : Endpoint)
  | capacity (name : String) (limit : Nat) (members : List Endpoint)
  | avoid (members : List Endpoint)
  | accept (ep : Endpoint)
  | offer (ep : Endpoint) (args : Table Expr)
  | edit (name kind : String) (amount : Option Nat)
  | flow (path name : String)
  | inner (part : Declaration)

private def add (m : Model) : Declaration → Model
  | .participant r name tags => {m with roles := m.roles ++ [(name,{r with finish := tags})]}
  | .link (a,port) target => {m with links := m.links ++ [(a ++ "." ++ port,target)]}
  | .capacity name n xs => {m with capacities := m.capacities ++ [(name,n,xs.reverse)]}
  | .avoid xs => {m with avoid := xs.reverse :: m.avoid}
  | .accept ep => {m with accepts := ep :: m.accepts}
  | .offer (a,tag) args =>
    let fields := ((m.roles.lookup a).get!.program.events.lookup tag).get!
    let ordered := fields.map fun (name,_) => (name,(args.lookup name).get!)
    {m with offers := (a,⟨tag,ordered⟩) :: m.offers}
  | .edit a kind amount => {m with edits := ⟨a,kind,amount⟩ :: m.edits}
  | .flow .. => m
  | .inner part => add m part

def model (decls : List Declaration) : Model :=
  let m := decls.foldl add {}
  {m with offers := m.offers.eraseDups, accepts := m.accepts.eraseDups, edits := m.edits.eraseDups}

-- Keep the source spellings that lower to identical values.
def keyArg (key : String) : Expr := .num (keyValue ("\"" ++ key ++ "\""))
def timeArg (ms : Nat) : Expr := .num ms
def singleCase (a : Assertion) := (1,a)
def carried (claim : Nat × Assertion) := claim
def here (a tag : String) : Assertion := .atom (.state 1 a tag)
def grouped (a : Assertion) := a
def possible (a : Assertion) : Assertion := .eventually false a
def eventually (a : Assertion) : Assertion := .eventually true a
def always (a : Assertion) : Assertion := .always true a

end Fox.Flow.Build
