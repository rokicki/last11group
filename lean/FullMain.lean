import KBCheck
import KBCheck.Parse
open KBCheck

/-! `fullcheck table schreier.cert R22_from_z171.txt R22_gives_z171.txt words31.txt`
runs `KBCheck.fullCheck`.  By `fullCheck_sound`, success means:  R22 = 1 in
every group with elements a, b such that a^3 = 1 and a b a b⁻³ a⁻¹ b⁻¹ = 1. -/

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

def main (args : List String) : IO UInt32 := do
  let [ftab, fg, f1, f2, fcomb] := args
    | do IO.eprintln "usage: fullcheck table schreier.cert R22_from_z171.txt R22_gives_z171.txt words31.txt"; return 2
  let some D := parseTable (← IO.FS.readFile ftab) | do IO.eprintln "bad table"; return 2
  let some comb := (((← IO.FS.readFile fcomb).splitOn "\n").filter (· ≠ "")).mapM parseWord
    | do IO.eprintln "bad word list"; return 2
  let .ok (r0, ms0, n0) ← readCert fg | do IO.eprintln "bad certificate"; return 2
  let .ok (r1, ms1) ← readRel f1 | do IO.eprintln "bad relator list 1"; return 2
  let .ok (r2, ms2) ← readRel f2 | do IO.eprintln "bad relator list 2"; return 2
  -- the relators are fixed inside fullCheck; the files must agree with them
  if r0 != [relA', relB'] || r1 != [relA, relB, tW] || r2 != [relA, relB, R22] then
    IO.eprintln "the given relators in the files are not the expected ones"; return 2
  IO.println s!"table: {D.n} rows; {comb.length} words"
  IO.println s!"certificate for the table: {ms0.size} lemmas, {n0} steps"
  IO.println s!"relator list 1 (a^3, a b a b^-3 a^-1 b^-1, z^171 => R22): {ms1.size} derived lines"
  IO.println s!"relator list 2 (a^3, a b a b^-3 a^-1 b^-1, R22 => z^171): {ms2.size} derived lines"
  if fullCheck D ms0.toList ms1.toList ms2.toList comb then
    IO.println "VERIFIED: R22 = a B a B a B B A b b a B a b A B a B A B A B is 1 in every group"
    IO.println "          with elements a, b such that a^3 = 1 and a b a b^-3 a^-1 b^-1 = 1"
    return 0
  else
    -- diagnosis only
    match process (initTable [relA', relB']) ms0.toList with
    | none => IO.println "FAILED: the certificate for the table has a wrong chain"
    | some tbl0 =>
      if !tableOK D tbl0 then
        IO.println "FAILED: the table conditions do not hold"
      else
        match processR D [(relA, []), (relB, []), (tW, [0])].toArray ms1.toList with
        | none => IO.println "FAILED: relator list 1 has a wrong line"
        | some tbl1 =>
          match lastVec3 tbl1 R22 with
          | none => IO.println "FAILED: relator list 1 does not end with R22"
          | some rho =>
            IO.println s!"rho = {rho}"
            match processR D [(relA, []), (relB, []), (R22, rho)].toArray ms2.toList with
            | none => IO.println "FAILED: relator list 2 has a wrong line"
            | some tbl2 =>
              match lastVec3 tbl2 tW with
              | none => IO.println "FAILED: relator list 2 does not end with z^171"
              | some nu =>
                IO.println s!"nu = {nu}"
                IO.println s!"FAILED: the combination gives {norm (comb.flatMap fun u => (0 :: (nu ++ nu)).map (D.mv u))}, not [0]"
    return 1
