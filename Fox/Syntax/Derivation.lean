import Fox.Syntax.Parser
import Fox.Syntax.Pattern
import Fox.Certificate.Embedding

/- The search parser is free to use memoization and backtracking. Its output
   must independently match the local grammar at every branch and cover the
   entire token stream, in order. The grammar is fixed at library build time. -/
namespace Fox.Parser

-- Validate terminal spans directly on the UTF-8 bytes of each source line.
-- A malformed token or embedded line break uses an impossible line number.
private def bytes (s : String) := s.toUTF8.data.toList.map UInt8.toNat
private def digit (c : Nat) := c >= 48 && c <= 57
private def letter (c : Nat) := (c >= 65 && c <= 90) || (c >= 97 && c <= 122)
private def nameChar (c : Nat) := letter c || digit c
private def keyChar (c : Nat) := nameChar c || [95,64,46,45].contains c

private def digits (cs : List Nat) :=
  if cs.head? == some 48 then [48] else cs.takeWhile digit

private def lexeme (c : Nat) (cs : List Nat) : List Nat :=
  if letter c then c :: cs.takeWhile fun t => nameChar t || (c >= 97 && t == 95)
  else if digit c then
    let ns := digits (c :: cs)
    let rest := cs.drop (ns.length-1)
    let suffix := match rest with
      | 46 :: d :: ds => if digit d then 46 :: d :: ds.takeWhile digit else []
      | 109 :: 115 :: _ => [109,115]
      | 109 :: 105 :: 110 :: _ => [109,105,110]
      | 115 :: _ => [115]
      | 104 :: _ => [104]
      | 100 :: _ => [100]
      | _ => []
    ns ++ suffix
  else if c == 34 then
    let body := cs.takeWhile keyChar
    if !body.isEmpty && cs[body.length]? == some 34 then 34 :: body ++ [34] else []
  else
    let pair := c :: cs.take 1
    if [[46,46],[45,62],[61,61],[33,61],[60,61],[62,61]].contains pair then pair else [c]

private def scan (line : Nat) : Nat → List Nat → List (List Nat × Nat)
  | _, [] => []
  | 0, _ => [([],0)]
  | f+1, 47 :: 47 :: cs => scan line f (cs.dropWhile (· != 13))
  | f+1, c :: cs =>
    if c == 32 || c == 9 || c == 13 then scan line f cs
    else
      let x := lexeme c cs
      (x,line) :: scan line f (cs.drop (x.length-1))

private def scanLines (lines : List (List Nat)) :=
  lines.zipIdx.flatMap fun (cs,i) =>
    if cs.contains 10 then [([],0)] else scan (i+1) cs.length cs

private structure Tree where
  symbol : String
  line : Nat
  leaves : List (List Nat × Nat)
  valid : Bool

private def symbol (s : String) (literal : Bool) : String :=
  if literal then "'" ++ s ++ "'" else
  let cs := bytes s
  let c := cs.head?.getD 0
  if letter c then (if c <= 90 then "NAME" else "ID")
  else if c == 34 then "KEY"
  else if !digit c then ""
  else if cs.contains 46 then "DECIMAL"
  else if digit cs.getLast! then "NAT"
  else if cs.reverse.take 2 == [115,109] then "TIME" else "DURATION"

private def inspect (kind : String) (line : Nat) (parts : List Tree) : Tree :=
  match parts with
  | [] => ⟨symbol kind (isLiteral kind),line,[(bytes kind,line)],!kind.isEmpty && line > 0⟩
  | first :: _ =>
    let ok := (rules.lookup kind).any fun r =>
      (matchSymbols r (parts.map Tree.symbol)).any List.isEmpty
    ⟨kind,line,parts.flatMap Tree.leaves,line == first.line && parts.all Tree.valid && ok⟩

private def acceptsBytes (lines : List (List Nat)) (n : Node) : Bool :=
  let t := Node.fold inspect n
  ["library","unit","flow","migration"].contains t.symbol && t.valid &&
    scanLines lines == t.leaves

def accepts (lines : List String) (n : Node) : Bool :=
  acceptsBytes (lines.map bytes) n

-- The certificate has already proved that the snapshot contains exactly
-- these bytes. Reuse that equality while checking the entire token stream.
def acceptsChunks : List (List (List Nat)) → List Node → Bool
  | [], [] => true
  | ls :: rest, t :: ts => acceptsBytes ls t && acceptsChunks rest ts
  | _, _ => false

def acceptsFiles (ls : List (List String)) (ts : List Node) : Bool :=
  acceptsChunks (Embedding.chunks ls) ts

theorem files_valid {ls ts} (ok : acceptsFiles ls ts) :
    ls.length = ts.length ∧ ∀ x ∈ ls.zip ts, accepts x.1 x.2 = true := by
  induction ls generalizing ts with
  | nil => cases ts <;> simp_all [acceptsFiles, Embedding.chunks, acceptsChunks]
  | cons l ls ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      change (accepts l t && acceptsFiles ls ts) = true at ok
      rw [Bool.and_eq_true] at ok
      obtain ⟨len,tail⟩ := ih ok.2
      simp [len,ok.1]
      exact fun a b => tail (a,b)

-- Declarative derivations use the language of each production. In
-- particular no search fuel or list of unmatched suffixes occurs here.
def category (n : Node) :=
  if n.parts.isEmpty then symbol n.kind (literals.contains n.kind) else n.kind

inductive Derived : Node → Prop where
  | leaf {s line} : s ≠ "" → 0 < line → Derived (.mk s line #[])
  | branch {k line first rest p} : first.line = line →
      rules.lookup k = some p → denotes p ((first :: rest).map category) →
      (∀ n ∈ first :: rest, Derived n) →
      Derived (.mk k line ⟨first :: rest⟩)

def frontier : Node → List (List Nat × Nat) :=
  Node.fold fun s line parts => if parts.isEmpty then [(bytes s,line)] else parts.flatten

def Derivation (lines : List String) (n : Node) :=
  category n ∈ ["library","unit","flow","migration"] ∧
  Derived n ∧ scanLines (lines.map bytes) = frontier n

private theorem folded {α} (f : String → Nat → List α → α) (ns : List Node) :
    Node.foldList f ns = ns.map (Node.fold f) := by
  induction ns <;> simp_all [Node.foldList]

private theorem inspected (n : Node) :
    let t := Node.fold inspect n
    t.symbol = category n ∧ t.line = n.line ∧ t.leaves = frontier n ∧ (t.valid → Derived n) := by
  let Good := fun (n : Node) =>
    let t := Node.fold inspect n
    t.symbol = category n ∧ t.line = n.line ∧ t.leaves = frontier n ∧ (t.valid → Derived n)
  refine Node.rec (motive_1 := Good) (motive_2 := fun a => ∀ n ∈ a.toList, Good n)
    (motive_3 := fun ns => ∀ n ∈ ns, Good n) ?_ (fun _ h => h) (by simp) ?_ n
  · intro k i parts ih
    obtain ⟨ns⟩ := parts
    change ∀ n ∈ ns, Good n at ih
    cases ns with
    | nil =>
      simp [Good,category,frontier,Node.fold,folded,inspect,isLiteral_eq,Node.kind,Node.line,Node.parts]
      exact fun name pos => .leaf (by intro eq; subst k; contradiction) pos
    | cons first rest =>
      have lines := (ih first (by simp)).2.1
      have syms : (first :: rest).map (fun n => (Node.fold inspect n).symbol) =
          (first :: rest).map category := List.map_congr_left fun n hn => (ih n hn).1
      have leaves : (first :: rest).map (fun n => (Node.fold inspect n).leaves) =
          (first :: rest).map frontier := List.map_congr_left fun n hn => (ih n hn).2.2.1
      simp only [Good,Node.fold,folded,category,Node.line,Node.parts,Node.kind]
      rw [List.map_cons,inspect]
      refine ⟨rfl,rfl,?_,?_⟩
      · change ((first :: rest).map (Node.fold inspect)).flatMap Tree.leaves = _
        rw [List.flatMap_def,List.map_map]
        change ((first :: rest).map (fun n => (Node.fold inspect n).leaves)).flatten = _
        rw [leaves]
        simp [frontier,Node.fold,folded]
      · simp only [Bool.and_eq_true,beq_iff_eq,lines,List.all_eq_true,Option.any_eq_true,matches_iff]
        rintro ⟨⟨line,all⟩,p,hp,valid⟩
        refine .branch line.symm hp ?_ (fun n hn => (ih n hn).2.2.2 (all _ ?_))
        · rw [← syms]
          simpa [List.map_map,Function.comp_def] using valid
        · exact List.mem_map.mpr ⟨n,hn,rfl⟩
  · intro x xs hx ht y mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact hx
    · exact ht y h

theorem derives {ls n} (ok : accepts ls n) : Derivation ls n := by
  obtain ⟨sym,_,leaves,valid⟩ := inspected n
  simp only [accepts,acceptsBytes,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,sym,leaves] at ok
  exact ⟨ok.1.1,valid ok.1.2,ok.2⟩

def DerivedFiles (ls : List (List String)) (ts : List Node) :=
  ls.length = ts.length ∧ ∀ x ∈ ls.zip ts, Derivation x.1 x.2

theorem derives_files {ls ts} (ok : acceptsFiles ls ts) : DerivedFiles ls ts :=
  ⟨(files_valid ok).1,fun x hx => derives ((files_valid ok).2 x hx)⟩

end Fox.Parser
