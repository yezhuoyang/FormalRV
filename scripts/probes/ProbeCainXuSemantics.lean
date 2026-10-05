/-
  scripts/probes/ProbeCainXuSemantics.lean — SCRATCH PROBE.

  ★★★ **EXHAUSTIVE CLASSICAL SIMULATION OF THE REAL PARSE.**

  Every gate in the QCLA family is `X` / `CX` / `CCX`, so the circuit is a classical reversible
  permutation of the computational basis and can be checked EXACTLY by enumeration.  The subject is
  `elabAt cxGadgets [] 200 [] (Circ.call "<gadget>" [...] idM)` — the elaboration of the real parse
  of `CainXu2026.prog`, not a re-implementation.

  ⚠ The walk below REFUSES anything it does not understand (`none`), so a circuit that fails to
  elaborate, or that contains an `H`/`Rz`/`measure`/surviving `.call`, is reported rather than
  silently simulated as an identity.
-/
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)

/-- Classical reversible simulation.  `none` = the walk met something it will not model. -/
partial def runC (env : VarEnv) (aenv : ArrEnv) (st : Array Bool) : Circ → Option (Array Bool)
  | .skip => some st
  | .X q =>
      let i := GExpr.eval env aenv q
      if h : i < st.size then some (st.set i (!st[i])) else none
  | .CX a b =>
      let ia := GExpr.eval env aenv a
      let ib := GExpr.eval env aenv b
      if ia = ib then none
      else if h : ia < st.size ∧ ib < st.size then
        some (if st[ia]'h.1 then st.set ib (!st[ib]'h.2) else st)
      else none
  | .CCX a b c =>
      let ia := GExpr.eval env aenv a
      let ib := GExpr.eval env aenv b
      let ic := GExpr.eval env aenv c
      if ia = ib ∨ ia = ic ∨ ib = ic then none
      else if h : ia < st.size ∧ ib < st.size ∧ ic < st.size then
        some (if st[ia]'h.1 && st[ib]'h.2.1 then st.set ic (!st[ic]'h.2.2) else st)
      else none
  | .seq a b => (runC env aenv st a).bind (fun s => runC env aenv s b)
  | .embed off body =>
      -- shift every index up by `off`: model by shifting the STATE window is fragile, so refuse.
      let _ := off; let _ := body; none
  | .ite cond t e => if GPred.eval env aenv cond then runC env aenv st t else runC env aenv st e
  | .forRange v lo hi body =>
      let l := GExpr.eval env aenv lo
      let h := GExpr.eval env aenv hi
      (List.range (h - l)).foldl
        (fun acc k => acc.bind (fun s => runC ((v, l + k) :: env) aenv s body)) (some st)
  | .forRangeH v lo hi body =>
      let l := GExpr.eval env aenv lo
      let h := GExpr.eval env aenv hi
      (List.range (h - l)).foldl
        (fun acc k => acc.bind (fun s => runC ((v, l + k) :: env) aenv s body)) (some st)
  | .forRangeDown v hi body =>
      let h := GExpr.eval env aenv hi
      (List.range h).foldl
        (fun acc k => acc.bind (fun s => runC ((v, h - 1 - k) :: env) aenv s body)) (some st)
  | _ => none

def bitsOf (x n : Nat) : List Bool := (List.range n).map (fun i => (x >>> i) % 2 == 1)

def readReg (s : Array Bool) (base stride n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => if s[base + stride*i]! then acc + 2^i else acc) 0

def writeReg (s : Array Bool) (base stride n x : Nat) : Array Bool :=
  (List.range n).foldl (fun a i => a.set! (base + stride*i) ((x >>> i) % 2 == 1)) s

/-- ⚠ layout: st = 1, A at 0, B at n, Z at 2n (n+1 wires), X at 3n+1 (n wires); dim = 4n+1. -/
structure Lay where
  n : Nat
  qa : Nat
  qb : Nat
  qz : Nat
  qx : Nat
  dim : Nat

def mkLay (n : Nat) : Lay := ⟨n, 0, n, 2*n, 3*n+1, 4*n+1⟩

/-- Exhaustive test of `qclaInPlace`: B ← (u+v) mod 2^n, A/Z/X restored. -/
def testInPlace (n : Nat) : IO (Nat × Nat × Nat) := do
  let L := mkLay n
  let lg := Nat.log 2 n
  let c := elabAt cxGadgets [] 400 []
    (Circ.call "qclaInPlace"
      [.lit n, .lit lg, .lit L.qa, .lit L.qb, .lit 1, .lit L.qz, .lit L.qx] MapExpr.idM)
  let mut ok := 0
  let mut bad := 0
  let mut refused := 0
  for u in List.range (2^n) do
    for v in List.range (2^n) do
      let s0 : Array Bool := Array.replicate L.dim false
      let s1 := writeReg s0 L.qa 1 n u
      let s2 := writeReg s1 L.qb 1 n v
      match runC [] [] s2 c with
      | none => refused := refused + 1
      | some s =>
        let a' := readReg s L.qa 1 n
        let b' := readReg s L.qb 1 n
        let z' := readReg s L.qz 1 (n+1)
        let x' := readReg s L.qx 1 n
        if a' = u ∧ b' = (u + v) % 2^n ∧ z' = 0 ∧ x' = 0 then ok := ok + 1
        else
          bad := bad + 1
          if bad ≤ 4 then
            IO.println s!"    MISMATCH n={n} u={u} v={v}: A={a'} B={b'} (want {(u+v)%2^n}) Z={z'} X={x'}"
  return (ok, bad, refused)

/-- Exhaustive test of `qclaOutOfPlace`: Z ← u+v (n+1 bits), A/B/X restored. -/
def testOutOfPlace (n : Nat) : IO (Nat × Nat × Nat) := do
  let L := mkLay n
  let lg := Nat.log 2 n
  let c := elabAt cxGadgets [] 400 []
    (Circ.call "qclaOutOfPlace"
      [.lit n, .lit lg, .lit L.qa, .lit L.qb, .lit 1, .lit L.qz, .lit L.qx] MapExpr.idM)
  let mut ok := 0
  let mut bad := 0
  let mut refused := 0
  for u in List.range (2^n) do
    for v in List.range (2^n) do
      let s0 : Array Bool := Array.replicate L.dim false
      let s1 := writeReg s0 L.qa 1 n u
      let s2 := writeReg s1 L.qb 1 n v
      match runC [] [] s2 c with
      | none => refused := refused + 1
      | some s =>
        let a' := readReg s L.qa 1 n
        let b' := readReg s L.qb 1 n
        let z' := readReg s L.qz 1 (n+1)
        let x' := readReg s L.qx 1 n
        if a' = u ∧ b' = v ∧ z' = u + v ∧ x' = 0 then ok := ok + 1
        else
          bad := bad + 1
          if bad ≤ 4 then
            IO.println s!"    MISMATCH n={n} u={u} v={v}: A={a'} B={b'} Z={z'} (want {u+v}) X={x'}"
  return (ok, bad, refused)


/-- ⚠ STRIDE 2 — the `qclaPieceAdd` operand layout.  The fix introduced `qb + st` and `qz + 1`
    offsets, and a stride-1 test cannot tell `qb + st` from `qb + 1`. -/
def testInPlaceStrided (n : Nat) : IO (Nat × Nat × Nat) := do
  -- A at 1,3,5,… (stride 2); B at 2,4,6,… (stride 2); Z contiguous at 2n+2; X at 3n+3
  let qa := 1; let qb := 2; let st := 2; let qz := 2*n + 2; let qx := 3*n + 3
  let dim := 4*n + 4
  let lgv := Nat.log 2 n
  let c := elabAt cxGadgets [] 400 []
    (Circ.call "qclaInPlace"
      [.lit n, .lit lgv, .lit qa, .lit qb, .lit st, .lit qz, .lit qx] MapExpr.idM)
  let mut ok := 0; let mut bad := 0; let mut refused := 0
  for u in List.range (2^n) do
    for v in List.range (2^n) do
      let s0 : Array Bool := Array.replicate dim false
      let s2 := writeReg (writeReg s0 qa st n u) qb st n v
      match runC [] [] s2 c with
      | none => refused := refused + 1
      | some s =>
        if readReg s qa st n = u ∧ readReg s qb st n = (u + v) % 2^n
           ∧ readReg s qz 1 (n+1) = 0 ∧ readReg s qx 1 n = 0 then ok := ok + 1
        else
          bad := bad + 1
          if bad ≤ 3 then
            IO.println s!"    STRIDED MISMATCH n={n} u={u} v={v}: A={readReg s qa st n} B={readReg s qb st n} Z={readReg s qz 1 (n+1)} X={readReg s qx 1 n}"
  return (ok, bad, refused)

/-- `qclaCtrlInPlace`: B ← (v + d·u) mod 2^n, everything else restored. -/
def testCtrlInPlace (n : Nat) : IO (Nat × Nat × Nat) := do
  let qc := 0; let qa := 1; let qb := n+1; let st := 1
  let qz := 2*n+1; let qx := 3*n+2; let qm := 4*n+2; let qcat := 5*n+2
  let dim := 6*n + 2
  let lgv := Nat.log 2 n
  let c := elabAt cxGadgets [] 400 []
    (Circ.call "qclaCtrlInPlace"
      [.lit n, .lit lgv, .lit qc, .lit qa, .lit qb, .lit st, .lit qz, .lit qx, .lit qm,
       .lit qcat] MapExpr.idM)
  let mut ok := 0; let mut bad := 0; let mut refused := 0
  for d in List.range 2 do
   for u in List.range (2^n) do
    for v in List.range (2^n) do
      let s0 : Array Bool := Array.replicate dim false
      let s2 := writeReg (writeReg (writeReg s0 qc 1 1 d) qa st n u) qb st n v
      match runC [] [] s2 c with
      | none => refused := refused + 1
      | some s =>
        if readReg s qc 1 1 = d ∧ readReg s qa st n = u
           ∧ readReg s qb st n = (v + d*u) % 2^n
           ∧ readReg s qz 1 (n+1) = 0 ∧ readReg s qx 1 n = 0
           ∧ readReg s qm st n = 0 ∧ readReg s qcat 1 n = 0 then ok := ok + 1
        else
          bad := bad + 1
          if bad ≤ 3 then
            IO.println s!"    CTRL MISMATCH n={n} d={d} u={u} v={v}: B={readReg s qb st n} want {(v + d*u) % 2^n}"
  return (ok, bad, refused)

/-- ⚠ NEGATIVE CONTROL — the harness must FIRE on a deliberately wrong claim. -/
def negControl (n : Nat) : IO Unit := do
  let L := mkLay n
  let lg := Nat.log 2 n
  let c := elabAt cxGadgets [] 400 []
    (Circ.call "qclaInPlace"
      [.lit n, .lit lg, .lit L.qa, .lit L.qb, .lit 1, .lit L.qz, .lit L.qx] MapExpr.idM)
  let mut fired := 0
  let mut held := 0
  for u in List.range (2^n) do
    for v in List.range (2^n) do
      let s0 : Array Bool := Array.replicate L.dim false
      let s1 := writeReg s0 L.qa 1 n u
      let s2 := writeReg s1 L.qb 1 n v
      match runC [] [] s2 c with
      | none => pure ()
      | some s =>
        -- the FALSE claim: B should hold (u+v+1) mod 2^n
        if readReg s L.qb 1 n = (u + v + 1) % 2^n then held := held + 1 else fired := fired + 1
  IO.println s!"  NEG-CONTROL n={n}: fired(refuted)={fired}  held(wrongly-agreed)={held}"

def costOf (nm : String) (args : List GExpr) : String :=
  match Circ.cost? [] [] (elabAt cxGadgets [] 400 [] (Circ.call nm args MapExpr.idM)) with
  | none => "NONE"
  | some c => s!"toff={c.toff} cliff={c.cliff} t={c.t}"

def main : IO Unit := do
  IO.println "=== qclaInPlace : B <- (u+v) mod 2^n, A/Z/X restored ==="
  for n in [1,2,3,4,5,6,7] do
    let (ok, bad, refused) ← testInPlace n
    let L := mkLay n
    IO.println s!"  n={n}: ok={ok} bad={bad} refused={refused}   cost {costOf "qclaInPlace" [.lit n, .lit (Nat.log 2 n), .lit L.qa, .lit L.qb, .lit 1, .lit L.qz, .lit L.qx]}"
  IO.println "=== qclaOutOfPlace : Z <- u+v, A/B/X restored ==="
  for n in [1,2,3,4,5,6,7] do
    let (ok, bad, refused) ← testOutOfPlace n
    let L := mkLay n
    IO.println s!"  n={n}: ok={ok} bad={bad} refused={refused}   cost {costOf "qclaOutOfPlace" [.lit n, .lit (Nat.log 2 n), .lit L.qa, .lit L.qb, .lit 1, .lit L.qz, .lit L.qx]}"
  IO.println "=== qclaInPlace @ STRIDE 2 (the qclaPieceAdd operand layout) ==="
  for n in [3,4,5,6,7] do
    let (ok, bad, refused) <- testInPlaceStrided n
    IO.println s!"  n={n}: ok={ok} bad={bad} refused={refused}"
  IO.println "=== qclaCtrlInPlace : B <- (v + d*u) mod 2^n ==="
  for n in [3,4,5,6] do
    let (ok, bad, refused) <- testCtrlInPlace n
    IO.println s!"  n={n}: ok={ok} bad={bad} refused={refused}"
  IO.println "=== negative controls ==="
  negControl 3
  negControl 4
