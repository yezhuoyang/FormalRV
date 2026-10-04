import FormalRV.Examples.GuardedInstrument.Controls
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentQuantum
import FormalRV.QParamPPM.MeasureResetCore
import FormalRV.QParamPPM.QuarterRotEncapsulation

/-! The parsed branching fixture has a successful, trace-preserving physical instrument on
three data wires and one untouched reference. This is ideal quantum execution; the machine
resource specification is still unproved because guard-read admission is pending. -/

namespace FormalRV.Examples.GuardedInstrument.Quantum

open FormalRV.Framework FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentConservation
open SystemInstrumentQuantum FormalRV.QParamPPM.QuarterRotEncapsulation
open scoped ComplexOrder

noncomputable def wire (index : Nat) (matrix : Matrix (Fin 2) (Fin 2) ℂ) :=
  pad_u 4 (3 - index) matrix

theorem wire_hermitian (index : Nat) (matrix : Matrix (Fin 2) (Fin 2) ℂ)
    (hermitian : matrix.conjTranspose = matrix) :
    (wire index matrix).conjTranspose = wire index matrix := by
  simp only [wire, pad_u_conjTranspose, hermitian]

theorem wire_involution (index : Nat) (matrix : Matrix (Fin 2) (Fin 2) ℂ)
    (involution : matrix * matrix = σi) : wire index matrix * wire index matrix = 1 := by
  rw [wire, pad_u_mul_pad_u, involution, pad_u_id (by omega : 3 - index < 4)]

noncomputable def leaf : Leaf (Matrix (Fin 16) (Fin 16) ℂ) := fun scope _ op ↦
  if op.qubits.all (fun site ↦ site.reg == .data && decide (site.idx.eval scope < 4)) then
  match op.kind, op.qubits with
  | .gate1q 0, [site] => unitary (wire (site.idx.eval scope) hMatrix)
  | .gate1q 2, [site] => unitary (wire (site.idx.eval scope) σx)
  | .measure 1, [site] =>
    match Protocol.recordKeys scope op.writes with
    | [(reg, index)] => measure (wire (site.idx.eval scope) σz)
        (RecordChannelSchedule.register reg) index
    | _ => fun _ ↦ .error .unsupportedLeaf
  | .decodeSyndrome _, [] => pureStep
  | _, _ => fun _ ↦ .error .unsupportedLeaf
  else fun _ ↦ .error .unsupportedLeaf

/-- These three local matrix laws are the reusable contracts for the fixture's physical leaves. -/
theorem physical_contracts (index : Nat) (reg : FormalRV.QParamPPM.CReg) (record : Nat) :
    Conserves Positive weight (unitary (wire index hMatrix)) ∧
    Conserves Positive weight (unitary (wire index σx)) ∧
    Conserves Positive weight (measure (wire index σz) reg record) := by
  refine ⟨unitary_conserves _ ?_, unitary_conserves _ ?_,
    measurement_conserves _ (wire_hermitian _ _ σz_conjTranspose)
      (wire_involution _ _ σz_mul_σz) _ _⟩
  · rw [wire_hermitian _ _ hMatrix_conjTranspose]
    exact wire_involution _ _ hMatrix_mul_hMatrix
  · rw [wire_hermitian _ _ FormalRV.QParamPPM.MeasureResetCore.σx_conjTranspose]
    exact wire_involution _ _ σx_mul_σx

theorem branching_requirements :
    Requirements Positive weight leaf (dispatch leaf [] [] 0) env 0 branching.body := by
  simp only [branching, Requirements, leaf, Protocol.recordKeys, Protocol.bandKeys,
    RecordBand.lenOf, nexpr_eval, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.range_succ,
    List.range_zero, List.nil_append, RecordChannelSchedule.register,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, beq_self_eq_true,
    decide_true, if_true]
  exact ⟨(physical_contracts 0 .c 0).2.2, pure_conserves _ _,
    (physical_contracts 1 .c 1).2.2, pure_conserves _ _,
    (physical_contracts 2 .c 0).2.1, (physical_contracts 2 .c 0).1⟩

/-- Successful execution, positive physical branches and conserved total trace, on the file. -/
theorem branching_conserves :
    Conserves Positive weight (execute leaf [] [] 0 env 0 branching.body) :=
  execute_conserves_scoped Positive weight leaf [] [] 0 env 0 branching.body
    branching_requirements

def pulseGadget : SysGadget := calling.gadgets[0]
def wrapperGadget : SysGadget := calling.gadgets[1]

/-- The pulse family is proved once, uniformly in its argument and absolute call start. -/
theorem pulse_conserves (q start : Nat) (bound : q < 2) :
    Conserves Positive weight (execute leaf calling.gadgets [("g", 2)] 0
      (Materialize.envOf [("q", q), ("g", 2), ("g", 2)]) start pulseGadget.body) := by
  have inRange : q + 2 < 4 := by omega
  simpa [execute, run, pulseGadget, calling, leaf, Materialize.envOf,
    nexpr_eval, inRange] using
    (physical_contracts (q + 2) .c 0).1

/-- The wrapper consumes one exported pulse contract; its proof does not unfold that body. -/
theorem wrapper_conserves (q start : Nat) (bound : q < 2) :
    Conserves Positive weight (execute leaf calling.gadgets [("g", 2)] 1
      (Materialize.envOf [("q", q), ("g", 2)]) start wrapperGadget.body) := by
  apply execute_conserves_scoped
  change Conserves Positive weight
    (dispatch leaf calling.gadgets [("g", 2)] 1 "pulse" [q, 2] (start + 50))
  apply dispatch_conserves Positive weight leaf calling.gadgets [("g", 2)] 0
    "pulse" [q, 2] (start + 50) pulseGadget (by decide +kernel) (by rfl)
  exact pulse_conserves q (start + 50) bound

/-- The caller uses the wrapper family contract for every index, without unfolding either
gadget's body. The caller's intentionally different local `g` cannot change the callee globals. -/
theorem calling_conserves :
    Conserves Positive weight (execute leaf calling.gadgets [("g", 2)] 2 env 0 calling.body) := by
  apply execute_conserves_scoped
  change Conserves Positive weight (measure (wire 0 σz) .c 0) ∧
    Conserves Positive weight pureStep ∧
    ∀ j ∈ List.range 2, Conserves Positive weight
      (dispatch leaf calling.gadgets [("g", 2)] 2 "wrapper" [2 + j - 2] (j * 500 + 300))
  refine ⟨(physical_contracts 0 .c 0).2.2, pure_conserves _ _, ?_⟩
  intro j member
  have bound : j < 2 := List.mem_range.mp member
  have index : 2 + j - 2 = j := by omega
  rw [index]
  apply dispatch_conserves Positive weight leaf calling.gadgets [("g", 2)] 1
    "wrapper" [j] (j * 500 + 300) wrapperGadget (by decide +kernel) (by rfl)
  exact wrapper_conserves j (j * 500 + 300) bound

#verify_clean wire_hermitian
#verify_clean wire_involution
#verify_clean physical_contracts
#verify_clean branching_requirements
#verify_clean branching_conserves
#verify_clean pulse_conserves
#verify_clean wrapper_conserves
#verify_clean calling_conserves

end FormalRV.Examples.GuardedInstrument.Quantum
