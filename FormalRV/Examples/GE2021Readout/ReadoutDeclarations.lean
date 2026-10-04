import FormalRV.Examples.GE2021Readout.ReadoutResources
import FormalRV.QParamSpecSys.Normalization.RegisterBoundsComposition
import FormalRV.QParamSpecSys.SourceAssembly.ClosedOperationEnvironment

/-! All virtual register identities in the source-linked root fit the printed declarations.
One leaf bound is reused structurally; virtual widths are not physical-qubit peaks. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutDeclarations
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource RegisterBoundsComposition
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option Elab.async false

def writtenTotals := (Input.program.totals).get (by rfl)
def totals := widths 2187 236037 590817 531687

theorem evaluated : writtenTotals.data.eval Input.program.env = 2187 ∧
    writtenTotals.ancilla.eval Input.program.env = 236037 ∧
    writtenTotals.c.eval Input.program.env = 590817 ∧
    writtenTotals.syndrome.eval Input.program.env = 531687 := by decide +kernel

theorem leaf : Valid program.env (widths 729 728 0 728) LeafInput.leafOps := by
  unfold Valid
  decide +kernel

theorem repeated (n : Nat) : Valid program.env (widths 729 (728*n) (728*n) (728*n))
    (Repetition.operations n) := by
  apply iterations
  intro i legal
  apply shift
  apply relocate leaf
  all_goals simp only [widths, nexpr_eval,
    Repetition.quantum, Repetition.classical, beq_self_eq_true,
    show (Reg.data == Reg.anc) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  all_goals omega

theorem surgery (round : Nat) (legal : round < 27) :
    Valid program.env (widths 729 19711 19656 19656) (SurgeryLeaf.operations round) := by
  simp [Valid, VerifiedResources.withinDeclarations, widths, SurgeryLeaf.operations,
    SurgeryLeaf.op, SurgeryLeaf.measure, SurgeryLeaf.anc, SurgeryLeaf.data,
    SurgeryLeaf.dataRange, Lifetimes.allocationKeys, Lifetimes.workspaceKeys,
    Lifetimes.usedKeys, Lifetimes.releasedKeys, Lifetimes.keysOf, Lifetimes.siteKeys,
    siteKeysAt, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
    nexpr_eval, List.range_succ]
  omega

theorem base_prefix : Valid program.env (widths 729 19711 19656 19656)
    CallerPrefixNormalization.physical := by
  apply append
  · unfold Valid
    decide +kernel
  · apply append
    · apply shift
      apply iterations
      intro i legal
      exact shift (surgery i legal) _
    · apply shift
      apply relocate (repeated 27)
      all_goals decide +kernel

theorem caller_prefix (i : Nat) (legal : i < 3) : Valid program.env totals
    (CallerPrefixNormalization.operations Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i)) := by
  apply normalized (CallerPrefixNormalization.normalized _ _ _
    (ReadoutLower.root_iteration_scope i))
  apply shift
  apply relocate base_prefix
  all_goals interval_cases i <;> decide +kernel

theorem batch : Valid program.env (widths 729 2184 2184 2184)
    (MaintenanceBatch.operations 3) := by
  apply append (repeated 3)
  unfold Valid
  decide +kernel

theorem maintenance (n data ancilla syndrome epoch : Nat)
    (dataFits : 729+data ≤ totals.data.eval program.env)
    (ancillaFits : 2184*n+ancilla ≤ totals.ancilla.eval program.env)
    (recordFits : 2184*n+syndrome ≤ totals.c.eval program.env)
    (syndromeFits : 2184*n+syndrome ≤ totals.syndrome.eval program.env) :
    Valid program.env totals (MaintenanceIterations.operations n data ancilla syndrome epoch) := by
  apply iterations
  intro i legal
  apply shift
  apply relocate batch
  all_goals simp only [widths, nexpr_eval, MaintenanceIterations.quantum,
    MaintenanceIterations.classical, LeafTemplate.qDelta, LeafTemplate.cDelta]
  all_goals omega

theorem caller_maintenance (i : Nat) (legal : i < 3) : Valid program.env totals
    (CallerSource.maintenanceOps Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i)) := by
  rw [CallerMaintenanceGeometry.source_pair i legal]
  apply append <;> apply normalized (CallerMaintenanceGeometry.normalized _ _ _)
  all_goals apply maintenance
  all_goals interval_cases i <;> decide +kernel

theorem finalization (i : Nat) (legal : i < 3) : Valid program.env totals
    (CallerFinalization.operations Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i)) := by
  apply normalized (CallerFinalizationGeometry.normalized i legal)
  unfold Valid
  interval_cases i <;> decide +kernel

theorem root : Valid program.env totals ReadoutAssembly.rootOps := by
  rw [ReadoutExecution.root_operations]
  apply iterations
  intro i legal
  change Valid _ _ (ReadoutAssembly.iterationOps _ _ _)
  rw [CallerClosedIteration.source_pair i]
  exact append (append (caller_prefix i legal) (caller_maintenance i legal))
    (finalization i legal)

/-- The literal leaf bounds are transferred to the actual file's global witness. -/
theorem written : Valid Input.program.env writtenTotals ReadoutAssembly.rootOps := by
  apply List.all_eq_true.mpr
  intro op member
  apply RegisterBoundsTransport.image
    (ClosedOperationEnvironment.image program.env Input.program.env op
      (List.all_eq_true.mp ReadoutAssembly.root_closed op member)) totals writtenTotals
    ?_ ?_ (List.all_eq_true.mp root op member)
  · rintro ⟨reg, index⟩ good
    cases reg <;> simpa only [RegisterBoundsTransport.quantum, totals, widths,
      OperandNormalization.qubit, nexpr_eval, evaluated.1,
      evaluated.2.1] using good
  · rintro ⟨reg, index⟩ good
    cases reg <;> simpa only [RegisterBoundsTransport.classical, totals, widths,
      OperandNormalization.classical, nexpr_eval, evaluated.2.2.1,
      evaluated.2.2.2] using good

#verify_clean evaluated
#verify_clean leaf
#verify_clean repeated
#verify_clean surgery
#verify_clean base_prefix
#verify_clean caller_prefix
#verify_clean batch
#verify_clean maintenance
#verify_clean caller_maintenance
#verify_clean finalization
#verify_clean root
#verify_clean written
end FormalRV.Examples.GE2021Readout.ReadoutDeclarations
