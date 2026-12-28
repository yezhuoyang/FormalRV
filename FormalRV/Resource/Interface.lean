import FormalRV.Resource.GateCount
import FormalRV.Resource.UComCount

/-!
# IR-agnostic resource-counting interface

This module defines the typeclass `HasResourceCount`, through which every circuit IR exposes a CNOT count
and a total gate count. Counters with no cross-IR meaning stay in their IR's own module. The interface
depends only on the IRs, never on circuit builders or correctness proofs.
-/

namespace FormalRV.Resource

open FormalRV.Framework

/-- An IR whose syntactic objects carry honest resource counters, split into the
two physical resources: time (gate counts) and space (qubit count). -/
class HasResourceCount (α : Type _) where
  /-- Time — CNOT (entangling 2-qubit) gate count. -/
  cnot   : α → Nat
  /-- Time — total primitive-gate count. -/
  gates  : α → Nat
  /-- Space — qubit count (register width). -/
  qubits : α → Nat

/-- The reversible `Gate` IR. -/
instance : HasResourceCount Gate where
  cnot   := countCNOT
  gates  := gateCount
  qubits := width

/-- The unitary `BaseUCom` IR. -/
instance {dim : Nat} : HasResourceCount (BaseUCom dim) where
  cnot   := cnotCountU
  gates  := gateCountU
  qubits := widthU

/-! ## Smoke: the uniform interface resolves to each IR's honest walker. -/

example : HasResourceCount.gates  (Gate.CCX 0 1 2) = 1 := by decide   -- Time
example : HasResourceCount.qubits (Gate.CCX 0 1 2) = 3 := by decide   -- Space
example : HasResourceCount.cnot (Gate.seq (Gate.CX 0 1) (Gate.CX 1 2)) = 2 := by decide
example {dim} (c t : Nat) :
    HasResourceCount.cnot (BaseUCom.CNOT c t : BaseUCom dim) = 1 := rfl

end FormalRV.Resource
