import KBCheck
import KBCheck.Parse
open KBCheck

/-! `ordercheck table schreier.cert R22_from_z171.txt R22_gives_z171.txt words.txt exps.txt order.cert`
runs `KBCheck.fullCheck` and `KBCheck.orderCheck`.  By `order_86184` and `card_PG4`, success
means: the group  < a, b | a^3, a b a b⁻³ a⁻¹ b⁻¹ >  has exactly 86184 elements
(every word equals one of 86184 normal forms, and there is a group satisfying
the relators in which the normal forms are different). -/

def parseTable (text : String) : Option CosetData := do
  let lines := (text.splitOn "\n").filter (· ≠ "")
  let rows ← lines.mapM fun ln =>
    match ln.splitOn " " with
    | _ :: r :: nx => do
      let r ← parseWord r
      let nx ← nx.mapM (·.toNat?)
      pure (r, nx.toArray)
    | _ => none
  pure { reps := (rows.map (·.1)).toArray, nxt := (rows.map (·.2)).toArray }

/-- Lines `k c k' e f`: r_k c = z^e g^f r_k'. -/
def parseExps (text : String) : Option (Array (Array (Nat × Nat))) := do
  let lines := (text.splitOn "\n").filter (· ≠ "")
  let mut ex : Array (Array (Nat × Nat)) := Array.replicate 28 (Array.replicate 4 (0, 0))
  for ln in lines do
    let [k, c, _, e, f] ← (ln.splitOn " ").mapM (·.toNat?) | none
    if k ≥ 28 || c ≥ 4 then none
    ex := ex.modify k fun row => row.set! c (e, f)
  pure ex

def main (args : List String) : IO UInt32 := do
  let [ftab, fg, f1, f2, fcomb, fex, fo] := args
    | do IO.eprintln "usage: ordercheck table schreier.cert R22_from_z171.txt R22_gives_z171.txt words.txt exps.txt order.cert"; return 2
  let some D := parseTable (← IO.FS.readFile ftab) | do IO.eprintln "bad table"; return 2
  let some comb := (((← IO.FS.readFile fcomb).splitOn "\n").filter (· ≠ "")).mapM parseWord
    | do IO.eprintln "bad word list"; return 2
  let some ex := parseExps (← IO.FS.readFile fex) | do IO.eprintln "bad exponent table"; return 2
  let .ok (r0, ms0, _) ← readCert fg | do IO.eprintln "bad certificate"; return 2
  let .ok (r1, ms1) ← readRel f1 | do IO.eprintln "bad relator list 1"; return 2
  let .ok (r2, ms2) ← readRel f2 | do IO.eprintln "bad relator list 2"; return 2
  let .ok (r3, ms3, n3) ← readCert fo | do IO.eprintln "bad order certificate"; return 2
  if r0 != [relA', relB'] || r1 != [relA, relB, tW] || r2 != [relA, relB, R22]
      || r3 != [relA, relB, R22] then
    IO.eprintln "the given relators in the files are not the expected ones"; return 2
  let O : OData := { D := D, ex := ex }
  IO.println s!"order certificate: {ms3.size} lemmas, {n3} steps"
  let ok1 := fullCheck D ms0.toList ms1.toList ms2.toList comb
  IO.println s!"fullCheck (R22 = 1 from the two relators): {ok1}"
  let ok2 := orderCheck O ms3.toList
  IO.println s!"orderCheck (normal form z^i g^j r_k; action on 86184 triples): {ok2}"
  if ok1 && ok2 then
    IO.println "VERIFIED: the group < a, b | a^3, a b a b^-3 a^-1 b^-1 > has exactly 86184 elements"
    return 0
  else
    match process (initTable [relA, relB, R22]) ms3.toList with
    | none => IO.println "FAILED: the order certificate has a wrong chain"
    | some tbl =>
      IO.println s!"table conditions: {oTableOK O tbl}; action: {permOK O}; normal forms: {nfOK O}"
    return 1
