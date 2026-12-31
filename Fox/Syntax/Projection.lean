import Fox.Syntax.Parser

namespace Fox.Node

/-- Drop spacing, comments and locations while preserving token boundaries.
    In particular, adjoining two tokens cannot silently fuse them. -/
def spelling (n : Node) : List String :=
  n.fold fun k _ children => if children.isEmpty then [k] else children.flatten

end Fox.Node
