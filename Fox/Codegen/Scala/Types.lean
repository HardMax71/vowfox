import Fox.Codegen.Model

namespace Fox.Codegen.Scala

def language : Syntax where
  scope k := if k == .request then "Request." else ""
  literal i := s!"BigInt(\"{i}\")"
  choose c a b := s!"if ({c}) {a.grouped} else {b.grouped}"

private def field (f : String) :=
  let conflicts := ["ordinal", "copy", "productArity", "productPrefix", "productIterator", "productElementNames",
    "toString", "getClass", "hashCode", "clone", "notify", "notifyAll", "wait", "finalize"]
  let name := if conflicts.contains f || f.startsWith "fox_" then "fox_" ++ f else f
  let keywords := ["abstract", "case", "catch", "class", "def", "do", "else", "enum", "export", "extends",
    "false", "final", "finally", "for", "forSome", "given", "if", "implicit", "import", "lazy", "match",
    "new", "null", "object", "override", "package", "private", "protected", "return", "sealed", "super",
    "then", "this", "throw", "trait", "true", "try", "type", "val", "var", "while", "with", "yield"]
  if keywords.contains name || name.endsWith "_" then "`" ++ name ++ "`" else name

private def data (m : Program) (k : Kind) : String := Id.run do
  let vs := variants m k
  if vs.isEmpty then return "sealed trait " ++ k.name
  let mut rows := ["enum " ++ k.name ++ " {"]
  for (tag,fs) in vs do
    let params := fs.map fun (f,ty) =>
      let typ := if isKey m ty then "String" else "BigInt"
      s!"{field f}: {typ} /* {ty} */"
    let fields := if fs.isEmpty then "" else "(" ++ comma params ++ ")"
    rows := rows ++ [s!"  case {k.ctor m tag}{fields}"]
  return lines (rows ++ ["}"])

/-- Scala puts each file's code into an object. -/
def object (name : String) (parts : List String) : String :=
  "object " ++ name ++ " {\n" ++ indent 2 (String.intercalate "\n\n" parts) ++ "\n}"

private def answers := r#"sealed trait Answer
final case class Reject(reason: String) extends Answer
final case class Commit(state: State, requests: List[Request] = Nil,
                        reversible: Boolean = false) extends Answer"#

def types (m : Program) : String :=
  object ("types_" ++ Generate.moduleName m) (kinds.map (data m) ++ [answers])

end Fox.Codegen.Scala
