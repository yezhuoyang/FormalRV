import FormalRV.Examples.GE2021Readout.SurgeryLeaf
import FormalRV.QParamSpecSys.CallContracts.SourceEnvironmentLayout

/-! Expand the actual surgery loop structurally, retaining arbitrary caller bindings.
Its normalized first-frame specialization is linked to the saved local execution family. -/
namespace FormalRV.Examples.GE2021Readout.SurgeryExpansion
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open SurgerySource
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000
set_option Elab.async false

def roundOps (globals locals : Bindings) (epoch round : Nat) :=
  SurgerySource.operations (("rv_s", round) :: locals) globals (epoch + round * 9800)

def operations (globals locals : Bindings) (epoch : Nat) :=
  (List.range 27).flatMap (roundOps globals locals epoch)

theorem round_source (globals locals : Bindings) (epoch round : Nat) (active : List String)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    Expands Input.program.gadgets globals (("rv_s", round) :: locals) active
      (epoch + round * 9800) body (roundOps globals locals epoch round) := by
  apply SurgerySource.source
  intro name known
  have prior := supplied name known
  by_cases same : ("rv_s" == name) = true
  · simp [bound, List.find?_cons, same]
  · simpa [bound, List.find?_cons, same] using prior

theorem trips (globals locals : Bindings) (epoch : Nat) (active : List String)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) (indices : List Nat) :
    Trips Input.program.gadgets globals locals active epoch "rv_s" 0 9800 body indices
      (indices.flatMap (roundOps globals locals epoch)) := by
  induction indices with
  | nil => exact .nil
  | cons i rest ih =>
      apply Trips.cons _ ih
      simpa only [Nat.zero_add] using round_source globals locals epoch i active supplied

theorem source (globals locals : Bindings) (epoch : Nat) (active : List String)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    Expands Input.program.gadgets globals locals active epoch loop
      (operations globals locals epoch) := by
  rw [loop_structure]
  exact Expands.loop (by rfl) (trips globals locals epoch active supplied (List.range 27))

theorem closed (globals locals : Bindings) (epoch : Nat) (active : List String)
    (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    (operations globals locals epoch).all (opClosed []) = true :=
  SourceEnvironmentLayout.expanded_closed (source globals locals epoch active supplied)

theorem round_normalized (epoch round : Nat) :
    NormalizedExecution.operations env (roundOps (bindings 0) [] epoch round) =
      (SurgeryLeaf.operations round).map
        (ClockTranslation.operation env (epoch + round * 9800 + 3240)) := by
  simp [roundOps, SurgerySource.operations, bindings, scope, templates,
    NormalizedExecution.operations, OperandNormalization.operation,
    RegisterOffset.operation, RegisterOffset.site, RegisterOffset.band,
    PayloadNormalization.operation, PayloadNormalization.kind,
    instantiateOp, literalBindings, substOp, substIdx, nexpr_eval, Time.toNs,
    SurgeryLeaf.operations, SurgeryLeaf.op, SurgeryLeaf.anc, SurgeryLeaf.data,
    SurgeryLeaf.dataRange, SurgeryLeaf.measure, ClockTranslation.operation,
    List.range_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  omega

#verify_clean round_source
#verify_clean trips
#verify_clean source
#verify_clean closed
#verify_clean round_normalized
end FormalRV.Examples.GE2021Readout.SurgeryExpansion
