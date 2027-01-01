import Fox.CLI.Decision.Fields

namespace Fox.CLI.Reply
open Recorded

variable {p : DecisionPolicy} {keys : Keys}

-- Ordinary integral fields use JSON numbers. Key fields instead require
-- the original quoted spelling, which can come from any earlier input.
theorem Scalar.whole {tag name ty n d} (dom : p.program.types.lookup ty = some d)
    (bounds : d.Contains (n : Nat)) (plain : p.types.lookup ty = none)
    (notKey : d ≠ .key) (notBool : ty ≠ Boolean.storage) :
    Scalar p keys tag name ty n := by
  refine ⟨d,dom,bounds,?_⟩
  simp [notKey,publicNumber,notBool,codec,plain,Codec.number,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem Scalar.boolean {tag name} (value : Bool)
    (dom : p.program.types.lookup Boolean.storage = some (.number 0 1))
    (plain : p.types.lookup Boolean.storage = none) :
    Scalar p keys tag name Boolean.storage (if value then 1 else 0) := by
  refine ⟨_,dom,by cases value <;> simp [Domain.Contains],?_⟩
  cases value <;> simp [publicNumber,codec,plain] <;> rfl

theorem Scalar.key {tag name ty text q} (dom : p.program.types.lookup ty = some .key)
    (accepted : quotedKey s!"{tag}.{name}" text = .ok q)
    (spelling : keys.lookup (keyValue q) = some q) :
    Scalar p keys tag name ty (keyValue q) := by
  refine ⟨.key,dom,trivial,?_⟩
  simp only [↓reduceIte]
  refine ⟨q,spelling,rfl,?_⟩
  have eq : q = "\"" ++ text ++ "\"" := by
    unfold quotedKey at accepted
    split at accepted
    · exact (Except.ok.inj accepted).symm
    · contradiction
  have plain : ((q.drop 1).dropEnd 1).toString = text := by
    rw [eq]
    apply String.toList_inj.mp
    have quote : "\"".toList = ['"'] := rfl
    simp [String.Slice.toList_copy_dropEnd,String.toList_copy_drop,quote]
  rw [plain]
  exact accepted

theorem Scalar.choice {tag name ty n d fs node}
    (dom : p.program.types.lookup ty = some d) (bounds : d.Contains (n : Nat))
    (notKey : d ≠ .key) (notBool : ty ≠ Boolean.storage)
    (state : p.program.states.lookup tag = some fs) (field : fs.lookup name = some ty)
    (fmt : p.types.lookup ty = some node) (labels : node.has "|")
    (unique : node.names.Nodup) (valid : n < node.names.length) :
    Scalar p keys tag name ty n := by
  have found : node.names.idxOf? node.names[n] = some n := by
    refine List.idxOf?_eq_some_iff.mpr ⟨valid,rfl,fun j lt => ?_⟩
    exact List.pairwise_iff_getElem.mp unique j n (Nat.lt_trans lt valid) valid lt
  have showLabel : publicNumber p.types p.program.states tag name ty n = .str node.names[n] := by
    simp [publicNumber,notBool,fmt,Diagnostic.displayFields,state,field,labels,
      List.getElem?_eq_getElem valid,Id.run,show ¬ (n : Int) < 0 by omega]
    rfl
  refine ⟨_,dom,bounds,?_⟩
  simp [notKey,showLabel,codec,fmt,literal,labels,Codec.number,Lean.Json.getStr?,
    found,Bind.bind,Except.bind,Pure.pure,Except.pure]

-- Padding with zeroes preserves the numeral, even below one whole unit.
private theorem digits (n pad : Nat) :
    numeral (String.ofList (List.replicate pad '0' ++ n.repr.toList)) = some n := by
  have every : (Nat.toDigits 10 n).all Char.isDigit := List.all_eq_true.mpr fun _ h =>
    Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  have fold : (fun x : Nat => fun c : Char => x * 10 + (c.toNat - 48)) =
      (fun x c => 10 * x + (c.toNat - '0'.toNat)) := by
    funext x c; rw [Nat.mul_comm]; rfl
  simp [numeral,Nat.toList_repr,List.all_replicate,every,Nat.toDigits_ne_nil]
  rw [fold,← Nat.ofDigitChars_eq_foldl,← Nat.ofDigitChars_eq_foldl]
  simp [Nat.ofDigitChars_ten_toDigits]

private theorem split_point {s : String} {a b : List Char} {n : Nat}
    (shape : s.toList = a ++ '.' :: b) (whole : 0 < a.length) (fraction : 0 < b.length)
    (value : numeral (String.ofList (a ++ b)) = some n) :
    Decimal.literal s = some ⟨n,b.length⟩ := by
  have good : ∀ c ∈ a, Char.isDigit c := by
    dsimp only [numeral] at value
    split at value
    · contradiction
    · rename_i all
      simp at all
      exact all.2.1
  have part : (a ++ '.' :: b).takeWhile Char.isDigit = a := by
    rw [List.takeWhile_append_of_pos good]
    change a ++ [] = _
    simp
  have h : a.isEmpty = false := by cases a <;> simp_all
  have k : b.isEmpty = false := by cases b <;> simp_all
  simp only [String.ofList_append] at value
  simp [Decimal.literal,shape,part,h,k,value,guard]

-- The formatter inserts the point before exactly the last places digits.
theorem fixed_decimal (n places : Nat) (positive : 0 < places) :
    Decimal.literal (Diagnostic.fixedDecimal n places) = some ⟨n,places⟩ := by
  let pad := places + 1 - n.repr.length
  let xs := List.replicate pad '0' ++ n.repr.toList
  have size : places < xs.length := by
    simp only [xs,List.length_append,List.length_replicate,String.length_toList,pad]
    omega
  let k := xs.length - places
  have scale : (xs.drop k).length = places := by rw [List.length_drop]; unfold k; omega
  have shape : (Diagnostic.fixedDecimal n places).toList = xs.take k ++ '.' :: xs.drop k := by
    have dot : (toString ".").toList = ['.'] := rfl
    simp [Diagnostic.fixedDecimal, Nat.ne_of_gt positive, show ¬ (n : Int) < 0 by omega,
      String.toList_copy_dropEnd,String.toList_copy_takeEnd,dot,xs,k,pad]
  have first : 0 < (xs.take k).length := by rw [List.length_take]; unfold k; omega
  have v : numeral (String.ofList (xs.take k ++ xs.drop k)) = some n := by
    rw [List.take_append_drop]
    exact digits n pad
  exact (split_point shape first (scale.symm ▸ positive) v).trans (by rw [scale])

theorem Scalar.decimal {tag name ty n d fs node lo}
    (dom : p.program.types.lookup ty = some d) (bounds : d.Contains (n : Nat))
    (notKey : d ≠ .key) (notBool : ty ≠ Boolean.storage)
    (state : p.program.states.lookup tag = some fs) (field : fs.lookup name = some ty)
    (fmt : p.types.lookup ty = some node) (numeric : node.has "|" = false)
    (low : Decimal.literal (node.word 2) = some lo) (positive : 0 < lo.exponent) :
    Scalar p keys tag name ty n := by
  have display : publicNumber p.types p.program.states tag name ty n =
      .str (Diagnostic.fixedDecimal n lo.exponent) := by
    simp [publicNumber,notBool,fmt,Diagnostic.displayFields,state,field,numeric,low,Id.run]
    rfl
  refine ⟨_,dom,bounds,?_⟩
  simp [notKey,display,codec,fmt,literal,numeric,low,Codec.number,fixed_decimal n _ positive,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

end Fox.CLI.Reply
