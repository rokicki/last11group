import KBCheck
import KBCheck.Parse
open KBCheck

/-! `fullcheck table certG cert1 cert2 comb` runs `KBCheck.fullCheck`.
By `fullCheck_sound`, success means:  R22 = 1 in every group with elements a, b
such that a^3 = 1 and a b a⁻¹ b^3 a b⁻¹ = 1. -/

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
    | do IO.eprintln "usage: fullcheck table certG cert1 cert2 comb"; return 2
  let some D := parseTable (← IO.FS.readFile ftab) | do IO.eprintln "bad table"; return 2
  let some comb := (((← IO.FS.readFile fcomb).splitOn "\n").filter (· ≠ "")).mapM parseWord
    | do IO.eprintln "bad comb file"; return 2
  let .ok (r0, ms0, n0) ← readCert fg | do IO.eprintln "bad certificate G"; return 2
  let .ok (r1, ms1, n1) ← readCert f1 | do IO.eprintln "bad certificate 1"; return 2
  let .ok (r2, ms2, n2) ← readCert f2 | do IO.eprintln "bad certificate 2"; return 2
  -- the relators are fixed inside fullCheck; the files must agree with them
  if r0 != [relA, relB] || r1 != [relA, relB, tW] || r2 != [relA, relB, R22] then
    IO.eprintln "the relators in the certificate files are not the expected ones"; return 2
  IO.println s!"coset table: {D.n} cosets; combination: {comb.length} words"
  IO.println s!"certificate G: {ms0.size} lemmas, {n0} steps"
  IO.println s!"certificate 1: {ms1.size} lemmas, {n1} steps"
  IO.println s!"certificate 2: {ms2.size} lemmas, {n2} steps"
  if fullCheck D ms0.toList ms1.toList ms2.toList comb then
    IO.println "VERIFIED: R22 = A B A B A B B a b b A B A b a B A B a B a B is 1 in every group"
    IO.println "          with elements a, b such that a^3 = 1 and a b a^-1 b^3 a b^-1 = 1"
    return 0
  else
    -- diagnosis only
    match process (initTable [relA, relB]) ms0.toList with
    | none => IO.println "FAILED: certificate G has a wrong chain"
    | some tbl0 =>
      if !tableOK D tbl0 then
        IO.println "FAILED: the coset table conditions do not hold"
        for i in [0:D.n] do
          for c in [0:4] do
            if !(hasGoal tbl0 (commW (schreier D i c))) then
              IO.println s!"  no proof that the Schreier word ({i},{c}) commutes with t"
        if !(hasGoal tbl0 (tW ++ (tW ++ tW))) then IO.println "  no proof of z^513 = 1"
      else
        match process2 D (init2 [(relA, []), (relB, []), (tW, [0])]) ms1.toList with
        | none => IO.println "FAILED: certificate 1 has a wrong chain"
        | some tbl1 =>
          match lastVec tbl1 R22 with
          | none => IO.println "FAILED: certificate 1 does not end with R22 = 1"
          | some rho =>
            IO.println s!"rho = {rho}"
            match process2 D (init2 [(relA, []), (relB, []), (R22, rho)]) ms2.toList with
            | none => IO.println "FAILED: certificate 2 has a wrong chain"
            | some tbl2 =>
              match lastVec tbl2 tW with
              | none => IO.println "FAILED: certificate 2 does not end with z^171 = 1"
              | some nu =>
                IO.println s!"nu = {nu}"
                IO.println s!"FAILED: the combination gives {norm (comb.flatMap fun u => (0 :: (nu ++ nu)).map (D.mv u))}, not [0]"
    return 1
