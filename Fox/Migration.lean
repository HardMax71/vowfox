import Fox.Check

/- A live rename has no event to dispatch. Preserve all business values,
   journal receipts, clock origins, delivery IDs and pending work. -/
namespace Fox.Migration

structure Saved where
  book : Journal.Book
  undo : List Record
  enteredAtMs : Nat
  pending : List Record
  deliveries : List String

def relabel (f : String → String) (s : Record) : Record := {s with tag := f s.tag}

def transport (f : String → String) (s : Saved) : Saved :=
  {s with book := {s.book with state := relabel f s.book.state}, undo := s.undo.map (relabel f)}

theorem roundTrip {f g : String → String} (s : Saved)
    (inv : ∀ r ∈ s.book.state :: s.undo, g (f r.tag) = r.tag) :
    transport g (transport f s) = s := by
  have undo : (s.undo.map (relabel f)).map (relabel g) = s.undo := by
    rw [List.map_map]
    exact List.map_congr_left (g := id) (fun r h => by
      simp [relabel,inv r (List.mem_cons_of_mem _ h)]) |>.trans (List.map_id _)
  have current := inv _ (List.mem_cons_self ..)
  simp only [transport, undo]
  simp [relabel,current]

private def rename (table : Table String) (n : Node) : Node :=
  let name := fun (t : Node) => Node.mk ((table.lookup t.kind).getD t.kind) t.line t.parts
  let head := fun (a : Node) => Node.mk a.kind a.line (a.parts.set! 0 (name (a.arg 0)))
  Node.fold (fun k l children =>
    let parts := children.toArray
    let node := Node.mk k l parts
    if parts.isEmpty then node
    else if k == "process" then .mk k l (parts.map fun a => if a.kind == "variant" then head a else a)
    else if k == "pattern" || k == "record" then head node
    else if k == "tags" then .mk k l (parts.map name)
    else if ["outcome","commitment","cancellation","deadline","comparison"].contains k then
      .mk k l (parts.mapIdx fun i a =>
        if i > 0 && ["to","in","into","overdue","timely","late","is"].contains (node.word (i-1))
          && a.parts.isEmpty then name a else a)
    else node) n

private def tokens (n : Node) :=
  Node.fold (α := List String) (fun k _ xs => if xs.isEmpty then [k] else xs.flatten) n

def check (before mapping after : Node) : Check (Table String) := do
  ensure mapping (before.kind == "unit" && after.kind == "unit" && mapping.kind == "migration")
    "expected two processes and a migration"
  let process := before.one "process"
  ensure mapping ((mapping.arg 1).text == (before.arg 1).text && mapping.word 3 == process.word 1)
    "migration does not name this process"
  ensure mapping (!mapping.has "input") "unsupported migration of public messages"
  let states := (process.all "variant").map (·.word 0)
  let mut changes := []
  for a in mapping.all "pattern", b in mapping.all "record" do
    ensure a (!a.has "bindings" && !b.has "arguments") "unsupported migration of state payloads"
    ensure a (states.contains (a.word 0)) s!"unknown state {a.word 0}"
    changes ← insert a changes (a.word 0) (b.word 0)
  let result := states.map fun s => (s,(changes.lookup s).getD s)
  ensure mapping ((result.map Prod.snd).eraseDups.length == states.length) "migration merges states"
  ensure mapping (tokens (rename changes before) == tokens after)
    "unsupported migration beyond a state rename, keep fields, timers, handlers and contracts unchanged"
  return result

def run (oldFile mapFile newFile : System.FilePath) : IO Unit := do
  let load := fun (file : System.FilePath) => do
    let src ← readSource file
    Diagnostic.withSource file.toString src do
      let s ← loadSnapshot (file.parent.getD ".") src
      discard <| analyzeSnapshot s file.toString
      return (← IO.ofExcept s.resolve).1
  let before ← load oldFile
  let after ← load newFile
  let src ← readSource mapFile
  let table ← Diagnostic.withSource mapFile.toString src do
    let mapping ← IO.ofExcept (Parser.parse src)
    IO.ofExcept (check before mapping after)
  IO.println "Compatible state rename. Keep the case key, values, entry time, pending work and journal."
  for (old,new) in table do
    if old != new then IO.println s!"  {old} -> {new} in current and saved states"

end Fox.Migration
