import Fox.Codegen.Model

namespace Fox.Codegen.Python

def language : Syntax where
  comment := "# "
  and := "and"
  or := "or"
  not := "not "
  truth b := if b then "True" else "False"
  empty := "()"
  scope _ := "t."
  literal i := if i.natAbs < 10^640 then toString i else
    (if i < 0 then "-" else "") ++ "0x" ++ String.ofList (Nat.toDigits 16 i.natAbs)
  choose c a b := s!"{a.grouped} if {c} else {b.grouped}"

-- Escape Python keywords and protect the escape prefix against collisions.
private def field (f : String) : String :=
  let reserved := ["as", "assert", "async", "await", "break", "class", "continue", "def", "del",
    "elif", "except", "finally", "for", "from", "global", "import", "is", "lambda", "nonlocal",
    "pass", "raise", "return", "try", "while", "with", "yield", "and", "else", "if", "in", "not", "or"]
  if reserved.contains f || f.startsWith "fox_" then "fox_" ++ f else f

private def fieldType (m : Program) (fs : Fields) (ty : String) : String :=
  let name := if isKey m ty then "str" else "int"
  if (fs.lookup name).isSome then "_builtins." ++ name else name

private def data (m : Program) (k : Kind) : String := Id.run do
  let mut rows := []
  let mut names := []
  for (tag,fs) in variants m k do
    let name := k.ctor m tag
    names := names ++ [name]
    let fields := fs.map fun (f,ty) =>
      let typ := fieldType m fs ty
      s!"    {field f}: {typ}  # {ty}"
    let stage := if k == .state then [s!"    STAGE: ClassVar[Literal[\"{name}\"]] = \"{name}\""] else []
    let body := stage ++ fields
    rows := rows ++ [lines <| ["@dataclass(frozen=True, slots=True)", s!"class {name}:"] ++
      if body.isEmpty then ["    pass"] else body]
  let union := if names.isEmpty then "NoReturn" else String.intercalate " | " names
  return String.intercalate "\n\n\n" (rows ++ [s!"{k.name}: TypeAlias = {union}"])

private def answers := r#"@dataclass(frozen=True, slots=True)
class Commit:
    state: State
    requests: tuple[Request, ...] = ()
    reversible: bool = False


@dataclass(frozen=True, slots=True)
class Reject:
    reason: str


Answer: TypeAlias = Commit | Reject"#

def types (m : Program) : String :=
  let typing := "ClassVar, Literal, " ++ (if m.sinks.isEmpty then "NoReturn, " else "") ++ "TypeAlias"
  let shadow := (m.states ++ m.events ++ m.sinks).any fun (_,fs) =>
    fs.any fun (_,ty) => (fieldType m fs ty).startsWith "_builtins."
  let imports := (if shadow then "import builtins as _builtins\n" else "") ++
    "from dataclasses import dataclass\nfrom typing import " ++ typing
  String.intercalate "\n\n\n" ([imports] ++ kinds.map (data m) ++ [answers])

end Fox.Codegen.Python
