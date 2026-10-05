/-
  Emit CONCRETE instances of the coherent-select combinators (`controlGate` / `guardOn` /
  `selectGate`, from `FormalRV.Shor.CFS.CoherentSelect`) as OpenQASM, and print the Lean-computed
  gate counts.  Run: `lake env lean --run scripts/emitters/EmitCoherentSelectQASM.lean`.

  `selectModexp` itself is noncomputable (symbolic `∏ P`) and exponentially large, so we exercise the
  IDENTICAL machinery on a small computable body.  A Qiskit script then loads each `.qasm`, counts
  `ccx`, and confirms `7 * #ccx == tcount` — the exact same-object `7·#Toffoli` invariant
  (`tcount_eq_seven_numCCX`) checked by a third-party tool.
-/
import FormalRV.Core.GateQASM
import FormalRV.Shor.CFS.CoherentSelect

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.CFS

def emit (name : String) (g : FormalRV.Framework.Gate) : IO Unit := do
  IO.FS.writeFile s!"PyCircuits/qasm/{name}.qasm" (toQASM g)
  IO.println s!"{name}: qubits={maxQubit g + 1} numX={numX g} numCX={numCX g} numCCX={numCCX g} gcount={gcount g} tcount={tcount g} (7*numCCX={7 * numCCX g})"

/-- A small data-register payload: one Toffoli on qubits 0,1,2 (below the exponent register). -/
def demoBody : Nat → FormalRV.Framework.Gate := fun _ => Gate.CCX 0 1 2

def main : IO Unit := do
  -- (1) the bare control-lowering primitive: control a Toffoli by flag 3 (ancilla 4) → C3X = 3·CCX.
  emit "coh_controlGate_ccx" (controlGate 3 4 (Gate.CCX 0 1 2))
  -- (2) a single 2-bit equality guard `guardOn` (exponent register [3,5), scratch [5,7)) on the body.
  emit "coh_guardOn_e2" (guardOn 3 2 5 2 (Gate.CCX 0 1 2))
  -- (3) the full 2-bit coherent SELECT multiplexer: 2^2 = 4 guarded branches over the same body.
  emit "coh_selectGate_m2" (selectGate 3 5 2 demoBody)
  -- (4) a 3-bit multiplexer (8 branches) to stress the exponential branch fan-out.
  emit "coh_selectGate_m3" (selectGate 4 7 3 demoBody)
