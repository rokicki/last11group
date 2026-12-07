/-
Reading certificates (not verified; the executables print what they checked).
-/
import KBCheck.Full
namespace KBCheck

def parseWord (s : String) : Option Word :=
  if s == "-" then some [] else
    s.toList.mapM fun c =>
      if c == 'a' then some 0 else if c == 'A' then some 1
      else if c == 'b' then some 2 else if c == 'B' then some 3 else none

def parseStep (s : String) : Option Step :=
  match s.splitOn ":" with
  | [x, y, z] => do
    let p ← z.toNat?
    let v ← y.toNat?
    if x == "d" then pure (Step.del p v)
    else if x == "i" then pure (Step.ins p v)
    else do
      let i ← x.toNat?
      pure (Step.rw i (v != 0) p)
  | _ => none

def parseLemma (line : String) : Option Lemma :=
  match line.splitOn " " with
  | "L" :: l :: r :: _ :: steps => do
    let l ← parseWord l
    let r ← parseWord r
    let ss ← steps.mapM parseStep
    pure { lhs := l, rhs := r, steps := ss }
  | _ => none

def showWord (w : Word) : String :=
  if w.isEmpty then "(empty)" else
    String.ofList (w.map fun c => if c == 0 then 'a' else if c == 1 then 'A' else if c == 2 then 'b' else 'B')


/-- Read a certificate file: relators and lemmas. -/
def readCert (file : String) : IO (Except String (List Word × Array Lemma × Nat)) := do
  let text ← IO.FS.readFile file
  let lines := (text.splitOn "\n").filter (· ≠ "")
  let hd :: rest := lines | return .error "empty certificate"
  let ["rels", k] := hd.splitOn " " | return .error "bad header"
  let some k := k.toNat? | return .error "bad header"
  let some rels := (rest.take k).mapM parseWord | return .error "bad relator"
  let mut ms : Array Lemma := #[]
  let mut nsteps := 0
  for ln in rest.drop k do
    match parseLemma ln with
    | some m => ms := ms.push m; nsteps := nsteps + m.steps.length
    | none => return .error s!"bad lemma line: {ln.take 80}"
  return .ok (rels, ms, nsteps)

end KBCheck
