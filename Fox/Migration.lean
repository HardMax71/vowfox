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

structure Layout where
  states : Table String
  fields : Table (Table String)

def Layout.record (layout : Layout) (r : Record) : Record :=
  let names := (layout.fields.lookup r.tag).getD []
  ⟨(layout.states.lookup r.tag).getD r.tag,
   r.fields.map (fun (f,x) => ((names.lookup f).getD f,x))⟩

def Layout.apply (layout : Layout) (s : Saved) : Saved :=
  {s with book := {s.book with state := layout.record s.book.state}, undo := s.undo.map layout.record}

theorem Layout.values (layout : Layout) (r : Record) :
    (layout.record r).fields.map Prod.snd = r.fields.map Prod.snd := by
  simp [Layout.record,List.map_map,Function.comp_def]

theorem Layout.restore (a b : Layout) (s : Saved)
    (inv : ∀ r ∈ s.book.state :: s.undo, b.record (a.record r) = r) :
    b.apply (a.apply s) = s := by
  have undo : (s.undo.map a.record).map b.record = s.undo := by
    rw [List.map_map]
    exact List.map_congr_left (g := id) (fun r h => inv _ (List.mem_cons_of_mem _ h))
      |>.trans (List.map_id _)
  simp [apply,undo,inv _ (List.mem_cons_self ..)]

private def rename (layout : Layout) (n : Node) : Node :=
  let name := fun (t : Node) => Scalar.token t.line ((layout.states.lookup t.kind).getD t.kind)
  let fields := fun (tag : String) => (layout.fields.lookup tag).getD []
  let change := fun (fs : Table String) (n : Node) =>
    let f := n.word 0
    let dest := (fs.lookup f).getD f
    let t := Scalar.token n.line
    if f == dest then n
    else if n.kind == "argument" && n.parts.size == 1 then
      Node.mk "argument" n.line #[t dest,t "=", .mk "expr" n.line #[Scalar.atom n.line f]]
    else if n.kind == "binding" && n.parts.size == 1 then
      Node.mk "binding" n.line #[t dest,t "as",t f]
    else Node.mk n.kind n.line (n.parts.set! 0 (t dest))
  let head := fun (a : Node) =>
    let fs := fields (a.word 0)
    let parts := a.parts.map fun b =>
      if !["fields","arguments","bindings"].contains b.kind then b else
      Node.mk b.kind b.line (b.parts.map fun c => if c.parts.isEmpty then c else change fs c)
    Node.mk a.kind a.line (parts.set! 0 (name (a.arg 0)))
  let all := layout.fields.flatMap Prod.snd
  Node.fold (fun k l children =>
    let parts := children.toArray
    let node := Node.mk k l parts
    if parts.isEmpty then node
    else if k == "process" then .mk k l (parts.map fun a => if a.kind == "variant" then head a else a)
    else if k == "pattern" || k == "record" then head node
    else if k == "atom" && parts.size == 3 && node.word 1 == "." &&
        ["state","next"].contains (node.word 0) then
      .mk k l (parts.set! 2 (Scalar.token l ((all.lookup (node.word 2)).getD (node.word 2))))
    else if ["invariant","premise","progress","exchange","commitment","undo"].contains k then
      .mk k l (parts.mapIdx fun i a =>
        if a.kind == "tags" then .mk a.kind a.line (a.parts.map name)
        else if k == "commitment" && i > 0 && node.word (i-1) == "into" then name a else a)
    else if ["outcome","cancellation","deadline","comparison"].contains k then
      .mk k l (parts.mapIdx fun i a =>
        if i > 0 && ["to","in","into","overdue","timely","late","is"].contains (node.word (i-1))
          && a.parts.isEmpty then name a else a)
    else node) n

private def tokens (n : Node) :=
  Node.fold (α := List String) (fun k _ xs => if xs.isEmpty then [k] else xs.flatten) n

private def copies (source target : Node) (fs : Fields) : Check (Table String) := do
  if !source.has "bindings" && !target.has "arguments" then return []
  let binds := (source.one "bindings").all "binding"
  let args := (target.one "arguments").all "argument"
  ensure source (binds.map (·.word 0) == fs.map Prod.fst && args.length == fs.length)
    "migration must copy every field in declaration order"
  let aliases := binds.map (·.parts.back!.kind)
  ensure source (aliases.eraseDups == aliases) "duplicate migration binding"
  let mut names := []
  for (f,_) in fs, x in aliases, a in args do
    let actual := if a.parts.size == 1 then a.word 0 else (a.one "expr").text
    ensure a (actual == x) s!"migration must copy {x} unchanged"
    names ← insert a names f (a.word 0)
  ensure target ((names.map Prod.snd).eraseDups.length == fs.length) "migration merges fields"
  return names

def plan (before mapping after : Node) : Check Layout := do
  ensure mapping (before.kind == "unit" && after.kind == "unit" && mapping.kind == "migration")
    "expected two processes and a migration"
  ensure mapping (!mapping.has "conversion") "use migrate --review with --map for a live conversion"
  ensure mapping (!mapping.has "entitlement")
    "use migrate --review with --entitlements for a business contract"
  let process := before.one "process"
  ensure mapping ((mapping.arg 1).text == (before.arg 1).text && mapping.word 3 == process.word 1)
    "migration does not name this process"
  let states := (process.all "variant").map fun v => (v.word 0,Scalar.fields v)
  let mut changes := []
  let mut renames := []
  let mut publicPorts := []
  for i in [:mapping.parts.size] do
    let a := mapping.arg i
    if a.kind == "input" then
      let role := mapping.word (i-1)
      let ports := ((before.all "declaration").filter (·.word 0 == role)).flatMap fun d =>
        (d.all "variant").map fun v => (d.word 1 ++ "." ++ v.word 0,Scalar.fields v)
      let port := (a.one "port").text
      publicPorts ← insert a publicPorts port ()
      let b := mapping.arg (i+2)
      let names ← copies a b (← lookup a ports port)
      ensure a ((b.one "port").text == port && names.all (fun (x,y) => x == y))
        "public ports and payloads must stay unchanged"
    if a.kind != "pattern" then continue
    let b := mapping.arg (i+2)
    let fs ← lookup a states (a.word 0)
    changes ← insert a changes (a.word 0) (b.word 0)
    renames ← insert a renames (a.word 0) (← copies a b fs)
  let result := states.map fun (s,_) => (s,(changes.lookup s).getD s)
  ensure mapping ((result.map Prod.snd).eraseDups.length == states.length) "migration merges states"
  -- A shared projection such as state.price needs the same rename on
  -- every state that declares it. Local binders keep their old names.
  for (f,g) in renames.flatMap Prod.snd do
    if f == g then continue
    for (tag,fs) in states do
      if (fs.lookup f).isSome then
        ensure mapping (((renames.lookup tag).getD []).lookup f == some g)
          s!"inconsistent rename of shared field {f}"
    ensure mapping (!(process.all "field").any (·.word 0 == g)) "renamed field shadows fixed data"
    ensure mapping (!states.any (fun (_,fs) => (fs.lookup g).isSome))
      "renamed field reuses an existing state field"
  let layout := Layout.mk result renames
  ensure mapping (tokens (rename layout before) == tokens after)
    "unsupported migration beyond a state rename or field rename, keep types, timers, handlers and contracts unchanged"
  -- Saved records use expanded slots. Copy all of them, including padding.
  let domains := (before.all "declaration").map fun d => (d.word 1,d.one "domain")
  let stored := renames.map fun (tag,pairs) =>
    let fs := (states.lookup tag).getD []
    (tag,pairs.flatMap fun (old,new) =>
      let dom := (domains.lookup ((fs.lookup old).getD "")).getD default
      (Collections.storageNames dom old).zip (Collections.storageNames dom new))
  return {layout with fields := stored}

def check (before mapping after : Node) : Check (Table String) := do
  return (← plan before mapping after).states

def run (oldFile mapFile newFile : System.FilePath) (sink : Diagnostic.Sink := none) : IO String := do
  let load := fun (file : System.FilePath) => do
    let src ← readSource file
    Diagnostic.withSource file.toString src (sink := sink) do
      let s ← loadSnapshot (file.parent.getD ".") src
      discard <| analyzeSnapshot s file.toString (sink := sink)
      return (← IO.ofExcept s.surface,(← IO.ofExcept s.resolve).2)
  let before ← load oldFile
  let after ← load newFile
  let src ← readSource mapFile
  let layout ← Diagnostic.withSource mapFile.toString src (sink := sink) do
    let mapping ← IO.ofExcept (Parser.parse src)
    IO.ofExcept (ensure mapping (before.2 == after.2) "migration changes nominal type origins")
    IO.ofExcept (plan before.1 mapping after.1)
  let mut result := "Compatible state rename. Keep the case key, values, entry time, pending work and journal."
  for (old,new) in layout.states do
    if old != new then result := result ++ s!"\n  {old} -> {new} in current and saved states"
    for (x,y) in (layout.fields.lookup old).getD [] do
      if x != y then result := result ++ s!"\n  {old}.{x} -> {new}.{y} in current and saved states"

  return result

end Fox.Migration
