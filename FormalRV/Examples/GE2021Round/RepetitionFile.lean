import FormalRV.Examples.GE2021Round.RepetitionParsedResources
import FormalRV.QParamSpecSys.Normalization.RegisterBoundsTransport

/-! Declared address bounds and the canonical structured-file resource certificate for
every positive round count. Virtual SSA widths grow; the physical peak remains bounded. -/
namespace FormalRV.Examples.GE2021Round.RepetitionFile
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Resource
open RepetitionSource (file ops)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def totals : Totals :=
  ⟨.lit 729, .mul (.lit 728) (.var "n"), .mul (.lit 728) (.var "n"),
    .mul (.lit 728) (.var "n")⟩
def evaluated (n : Nat) : Totals := ⟨.lit 729, .lit (728 * n), .lit (728 * n), .lit (728 * n)⟩

theorem original_bounds : LeafInput.leafOps.all
    (VerifiedResources.withinDeclarations program.env (evaluated 1)) = true := by decide +kernel

theorem body_bounds (n i : Nat) (inside : i < n) :
    ((Repetition.body i).map (ClockTranslation.operation program.env (353800 * i))).all
      (VerifiedResources.withinDeclarations program.env (evaluated n)) = true := by
  have last : 728 * i + 728 ≤ 728 * n := by omega
  simp only [Repetition.body, List.all_map, Function.comp_def, List.all_eq_true]
  intro op member
  rw [RegisterBoundsTransport.clock]
  apply RegisterBoundsTransport.image
    (RegisterOffset.image program.env (Repetition.quantum i) (Repetition.classical i) op)
      (evaluated 1) (evaluated n)
  · intro key good
    rcases key with ⟨reg, index⟩
    cases reg <;>
      simp [RegisterBoundsTransport.quantum, evaluated, nexpr_eval,
        RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices,
        Repetition.quantum, beq_self_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_one,
        decide_eq_true_eq] at good ⊢ <;> omega
  · intro key good
    rcases key with ⟨reg, index⟩
    cases reg <;>
      change decide (index < 728) = true at good <;>
      change decide (index + 728 * i < 728 * n) = true <;>
      simp only [decide_eq_true_eq] at good ⊢ <;> omega
  · exact List.all_eq_true.mp original_bounds op member

theorem decoder_bounds (n : Nat) (positive : 0 < n) :
    VerifiedResources.withinDeclarations program.env (evaluated n)
      (RepetitionDecode.decoder n (RepetitionServices.inputNs n)) = true := by
  simp only [VerifiedResources.withinDeclarations, RepetitionDecode.decoder,
    Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.usedKeys,
    Lifetimes.releasedKeys, List.nil_append, List.all_nil, Bool.true_and,
    Protocol.recordKeys, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply List.all_eq_true.mpr
  intro key member
  change key ∈ (List.range (728 * n - 1 + 1)).map (fun j ↦ (CReg.syndrome, 0 + j)) at member
  obtain ⟨j, bound, rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp bound
  change decide (0 + j < 728 * n) = true
  apply decide_eq_true
  omega

theorem physical_bounds (n : Nat) (positive : 0 < n) :
    (RepetitionServices.operations n).all
      (VerifiedResources.withinDeclarations program.env (evaluated n)) = true := by
  rw [RepetitionServices.operations, RepetitionClosed.operations, List.all_append]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, by simpa only [List.all_cons, List.all_nil, Bool.and_true]
    using decoder_bounds n positive⟩
  apply IterationResources.all_trips
  intro i inside
  exact body_bounds n i inside

theorem payload_bounds (env : String → Nat) (widths : Totals) (op : SysOp) :
    VerifiedResources.withinDeclarations env widths (PayloadNormalization.operation env op) =
      VerifiedResources.withinDeclarations env widths op := by
  cases op with
  | mk tag qs stamp ad wr re co ws => cases tag <;> rfl

theorem all_bounds (n : Nat) (positive : 0 < n) :
    (ops n).all (VerifiedResources.withinDeclarations (file n).env totals) = true := by
  apply List.all_eq_true.mpr
  intro op member
  have physical : VerifiedResources.withinDeclarations program.env (evaluated n)
      (PayloadNormalization.operation program.env
        (OperandNormalization.operation program.env op)) = true := by
    apply List.all_eq_true.mp (physical_bounds n positive)
    rw [← RepetitionSource.normalized]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨op, member, rfl⟩, rfl⟩
  rw [payload_bounds] at physical
  have old := RegisterBoundsTransport.normalized program.env (evaluated n) op physical
  apply RegisterBoundsTransport.image
    (ClosedOperationEnvironment.image program.env (file n).env op
      (List.all_eq_true.mp (RepetitionSource.closed n) op member)) (evaluated n) totals
  · intro key good
    cases key with
    | mk reg index => cases reg <;> exact good
  · intro key good
    cases key with
    | mk reg index => cases reg <;> exact good
  · exact old

noncomputable def certificate (n : Nat) (positive : 0 < n) :
    StructuredResources.FileCertificate timing supply [] (file n) where
  totals := totals
  declared := by rfl
  parameterPoint := by rfl
  widthsClosed := by rfl
  timingDeclared := by
    change VerifiedResources.timingMatchesHeader timing RepetitionInput.caller.header = true
    decide +kernel
  fuel := Classical.choose (RepetitionSource.executable n)
  ops := ops n
  materialized := Classical.choose_spec (RepetitionSource.executable n)
  region := Classical.choose (RepetitionParsedResources.certified n positive)
  bounds := all_bounds n positive

theorem budget (n : Nat) (positive : 0 < n) :
    AuthoredResourceSpec.Budget.check ⟨1358, RepetitionServices.finish n⟩
      (certificate n positive).region = true :=
  (Classical.choose_spec (RepetitionParsedResources.certified n positive)).2.2

#verify_clean original_bounds
#verify_clean body_bounds
#verify_clean decoder_bounds
#verify_clean physical_bounds
#verify_clean payload_bounds
#verify_clean all_bounds
#verify_clean certificate
#verify_clean budget
end FormalRV.Examples.GE2021Round.RepetitionFile
