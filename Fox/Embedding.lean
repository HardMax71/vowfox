import Std

namespace Fox.Embedding

/-- Check the UTF-8 snapshot independently of the parser and the string
    splitting used by the source elaborators. LF separators are implicit
    between chunks. The final empty chunk and CR bytes are significant. -/
def chunks (input : List (List String)) : List (List (List Nat)) :=
  input.map fun file => file.map fun line => line.toUTF8.data.toList.map UInt8.toNat

private def splitBytes (text : String) : List (List Nat) := Id.run do
  let mut lines := []
  let mut line := []
  for b in text.toUTF8.data do
    if b == 10 then
      lines := line.reverse :: lines
      line := []
    else line := b.toNat :: line
  return (line.reverse :: lines).reverse

def witness (texts : List String) : String :=
  let raw := texts.map splitBytes
  "def snapshotBytes : List (List (List Nat)) := " ++ (repr raw).pretty 10000000 ++
    "\ntheorem exactInput : Fox.Embedding.chunks inputLines = snapshotBytes := by decide +kernel\n"

end Fox.Embedding
