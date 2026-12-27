import Std

/- A native module is a closed artifact. Read only the normalized Fox
   descriptor, never import or evaluate the target. The driver additionally
   regenerates every byte, including the decision and runtime. -/
namespace Fox.Codegen

def descriptor (text : String) : Except String String := do
  let rows := text.splitOn "\n"
  let some marker := ["# ", "// "].find? (fun p => rows.contains (p ++ "BEGIN FOX"))
    | throw "missing Fox descriptor"
  let body := (rows.dropWhile (· != marker ++ "BEGIN FOX")).drop 1
  let entries := body.takeWhile (·.startsWith (marker ++ "| "))
  unless (body.drop entries.length) == [marker ++ "END FOX",""] do
    throw "invalid Fox descriptor or trailing code"
  return String.intercalate "\n" (entries.map fun s => (s.drop (marker.length + 2)).toString) ++ "\n"

end Fox.Codegen
