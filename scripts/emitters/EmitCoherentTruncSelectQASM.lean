/-
  Emit a CERTIFIED CONCRETE INSTANCE of the coherent TRUNCATED SELECT modexp oracle
  (`selectTruncModexp`, from `FormalRV.Shor.CFS.CoherentTruncSelectModexp`) as OpenQASM, and print
  the Lean-computed gate counts.  Run: `lake env lean --run scripts/emitters/EmitCoherentTruncSelectQASM.lean`.

  LIMITATION (explicit): the theorem object `selectTruncModexp P ainvss …` is NONCOMPUTABLE — its
  branch bodies use the symbolic CRT truncated step list `truncSteps` (`∏ P`, `crtBasisNat`, …), which
  Lean cannot `#eval`.  So this script CERTIFIES a concrete instance instead: the IDENTICAL structure
  — the real `selectGate` (guardOn/controlGate lowering) over the real `gidney25ApproxModexp` branch
  bodies (real `residueFold` + `loop4Routed`) — with ONLY the noncomputable CRT `truncSteps` list
  replaced by an explicit literal step list `[(0,0,1)]`.  Everything the coherent-select machinery
  contributes (the guard, the fold, the m-fold control lowering, the T-count) is exercised exactly.

  A Qiskit script then loads the emitted `.qasm`, INDEPENDENTLY counts `ccx`, and confirms
  `7 * #ccx == tcount` (`tcount_eq_seven_numCCX`) on this actual concrete circuit.
-/
import FormalRV.Shor.CFS.CoherentTruncSelectModexp
import FormalRV.Core.GateQASM

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.CFS

/-- One truncated modexp branch body: the REAL `gidney25ApproxModexp` (residueFold + loop4Routed),
    accumulator width `accBits = 2`, modulus `Q = 15`, with an explicit literal step list standing in
    for the noncomputable CRT `truncSteps`. -/
def truncBodyC (e : Nat) : FormalRV.Framework.Gate :=
  gidney25ApproxModexp (fun _ => 3) (fun _ _ => 1) 1 1 1 1 2 15 e 1 2 15 [(0, 0, 1)]

/-- The FAITHFUL concrete `selectTruncModexp` instance: the REAL `selectGate` (`m = 1`, 2 exponent
    branches) over the real branch bodies — exponent register at `gidney25Dim`, scratch above it. -/
def selTruncC : FormalRV.Framework.Gate :=
  selectGate (gidney25Dim 2 1 1 1 1) (gidney25Dim 2 1 1 1 1 + 1) 1 truncBodyC

def emit (name : String) (g : FormalRV.Framework.Gate) : IO Unit := do
  IO.FS.writeFile s!"PyCircuits/qasm/{name}.qasm" (toQASM g)
  IO.println s!"{name}: qubits={maxQubit g + 1} numX={numX g} numCX={numCX g} numCCX={numCCX g} gcount={gcount g} tcount={tcount g} (7*numCCX={7 * numCCX g})"

def main : IO Unit := do
  -- one real truncated modexp branch body (residueFold + loop4Routed, explicit steps).
  emit "coh_trunc_body_e0" (truncBodyC 0)
  -- the CERTIFIED CONCRETE selectTruncModexp instance (real selectGate over real bodies).
  emit "coh_selectTrunc_m1" selTruncC
