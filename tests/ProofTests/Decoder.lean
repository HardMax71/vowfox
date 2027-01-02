import Fox.CLI.LiveLayout.Public

open Fox Fox.Recorded Fox.CLI
open Lean (Json)

#print axioms Codec.read_iff
#print axioms Codec.Reads.order
#print axioms Codec.reordered
#print axioms Codec.AtField.key
#print axioms Codec.key_identity
#print axioms Codec.Faithful.lookup
#print axioms Codec.read_key
#print axioms DecisionPolicy.decoder_eq
#print axioms Decoded.faithful
#print axioms FrameData.resume
#print axioms LiveLayout.Inputs.decoded
#print axioms LiveLayout.packed_conforms
#print axioms LiveLayout.eligible_calls

private def fields : Fields :=
  [("who","Person"),("amt","Money"),("ok",Boolean.storage),("lane","Service"),("to","Person")]

private def reader : Codec :=
  ⟨[("Person",.key),("Money",.number 0 999),("Service",.number 0 1),(Boolean.storage,.number 0 1)],
    fun ty => match ty with
    | "Money" => some (.decimal "0.00" "9.99")
    | "Service" => some (.choice ["Regular","Express"])
    | _ => none⟩

private def key (s : String) := keyValue ("\"" ++ s ++ "\"")
private def read (raw : Json) (path : Option String := some "$.event.fields") :=
  reader.read [(key "A","\"A\"")] [("Pay",fields)] "Pay" raw path

-- Declaration order differs from both object order and sorted name order.
private def valid (raw : Json) := Id.run do
  let .ok (r,ks) := read raw | return false
  return r.fields == [("who",.num (key "A")),("amt",.num 120),("ok",.num 1),
    ("lane",.num 0),("to",.num (key "a"))] &&
    ks == [(key "a","\"a\""),(key "A","\"A\""),(key "A","\"A\"")]

private def payment := json% {who: "A", "to": "a", amt: "1.20", lane: "Regular", ok: true}

#guard valid payment
#guard valid (json% {lane: "Regular", amt: "1.20", "to": "a", ok: 1, who: "A"})
#guard (read payment none).toOption.isNone
#guard (read (payment.setObjVal! "amt" (.num ⟨120,2⟩)) none).isOk
#guard (read (payment.setObjVal! "amt" (.str "1.2"))).toOption.isNone
#guard (read (payment.setObjVal! "lane" (.num ⟨0,0⟩))).toOption.isNone
#guard (read (payment.setObjVal! "who" (.str "A B"))).toOption.isNone
#guard (read (payment.setObjVal! "ok" (.num ⟨2,0⟩))).toOption.isNone
#guard (read (payment.setObjVal! "extra" .null)).toOption.isNone
#guard (read (json% {who: "A", "to": "a", amt: "1.20", line: "Regular", ok: true})).toOption.isNone

private def load (src : String) : IO DecisionPolicy := do
  let .ordinary p ← IO.ofExcept (Portable.prepare src [])
    | throw <| IO.userError "expected an ordinary policy"
  return p

def main : IO Unit := do
  let text ← IO.FS.readFile "docs/examples/rates/before.fox"
  let p ← load text
  let shifted ← load ("\n\n" ++ text)
  let swapped ← load (text.replace "Regular | Express" "Express | Regular")
  let extra ← load (text.replace "Regular | Express" "Regular | Express | Urgent")
  let rescaled ← load ((text.replace "0.01..999.99" "0.010..999.990").replace "100.00" "100.000")
  for other in [extra,rescaled] do
    if ({p with types := other.types}).ordinary.isOk then
      throw <| IO.userError "public format accepted the wrong lowered domain"
  unless decide (p.signature = shifted.signature) do
    throw <| IO.userError "source lines changed the public decoder"
  unless p.program.types == swapped.program.types && !decide (p.signature = swapped.signature) do
    throw <| IO.userError "a changed wire choice evaded the signature"
  let raw := json% {port: "Cart.Submit", fields: {tier: "Regular", price: "1.20"}}
  let l ← IO.ofExcept (p.decoder.read [] raw)
  let r ← IO.ofExcept (swapped.decoder.read [] raw)
  unless l.event.fields == [("price",.num 120),("tier",.num 0)] &&
         r.event.fields == [("price",.num 120),("tier",.num 1)] do
    throw <| IO.userError "expected equal bounds with different choice ordinals"
  IO.println "Checked public field order, scalar formats, repeated keys and reordered choice labels."
