import FormalRV.Compile.System.Protocol.SystemCheckAddressing
import FormalRV.Compile.System.Protocol.SystemAddressedSurgery
import FormalRV.Examples.CompilerExport.InjectionJointReadback

/-!
The exact joint data/T check words of the emitted injection fixture implement its source
projective measurement, on the joint addressed code space. Complete source-bound blocks fix
the coordinate map. Every actual primitive is read through that map and the existing primitive
dictionary; the existing retained-carrier run composes the checks in their emitted order.

This scoped ideal-instrument theorem assumes the virtual primitive, preparation, readout,
decoder and routing contracts. It does not prove an encoded T factory output or admission of
the chronological resource schedule. The later singleton extraction and Guard remain outside
this boundary. The observable branch bit is the final connection/bare XOR.
-/

namespace FormalRV.Examples.CompilerExport.InjectionJointCertificate

open Matrix FormalRV.PauliRotation FormalRV.Framework.PauliSem
open FormalRV.Compile FormalRV.Compile.SystemSurgery FormalRV.Compile.SystemSurgeryRun
open FormalRV.Compile.SystemSurgeryQuantum FormalRV.Compile.SignedPauliMatrix
open FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

abbrev rawView := InjectionJointReadback.view
abbrev checkedLayout := InjectionJointReadback.checkedLayout
abbrev keyLayout := InjectionJointReadback.keyLayout
abbrev interpretation := InjectionJointReadback.interpretation
abbrev logical := InjectionJointReadback.logical
abbrev layout := SystemKeyCoordinates.canonical keyLayout

def normalizedView : View :=
  (SystemCheckAddressing.normalizeView checkedLayout rawView).getD rawView

def normalizedPlan : Plan := (Plan.read normalizedView).getD InjectionJointReadback.plan

/-- Repeat each source block's declared rows before proceeding to the next block. -/
def parentWords : List PauliString :=
  (List.replicate 3 (interpretation.parents.take 6)).flatten ++
    (List.replicate 3 (interpretation.parents.drop 6)).flatten

def checks : List Check := rawView.mergeChecks ++ rawView.parentChecks

def normalizedCheck (check : Check) : Check :=
  (SystemCheckAddressing.normalizeCheck checkedLayout check).getD check

def atoms (check : Check) : List SystemCheckPhase.Resolved :=
  (SystemCheckAddressing.resolveWord checkedLayout true check).getD []

def word (check : Check) : List PauliString :=
  ((normalizedCheck check).word 14 layout true).getD []

macro "joint_certificate_decide" : tactic => `(tactic|
  (simp only [normalizedView, normalizedPlan, checks]
   joint_decide))

theorem exact_normalization :
    SystemCheckAddressing.normalizeView checkedLayout rawView = some normalizedView := by
  joint_certificate_decide

theorem exact_normalized_plan : Plan.read normalizedView = some normalizedPlan := by
  joint_certificate_decide

theorem all_checks_retained :
    List.Forall₂ (fun a b ↦ SystemCheckAddressing.normalizeCheck checkedLayout a = some b)
        rawView.mergeChecks normalizedView.mergeChecks ∧
      List.Forall₂ (fun a b ↦ SystemCheckAddressing.normalizeCheck checkedLayout a = some b)
        rawView.parentChecks normalizedView.parentChecks :=
  SystemCheckAddressing.normalize_view_checks _ _ _ exact_normalization

theorem actual_dimensions : keyLayout.targets.length = 14 ∧ checks.length = 42 ∧
    normalizedPlan.preceding.length = 2 ∧ normalizedPlan.parents.length = 36 := by
  joint_certificate_decide

/-- Every primitive and recognized word is obtained successfully, with no default fallback. -/
theorem all_primitive_reads : ∀ check ∈ checks,
    SystemCheckAddressing.normalizeCheck checkedLayout check = some (normalizedCheck check) ∧
      SystemCheckAddressing.resolveWord checkedLayout true check = some (atoms check) ∧
      (normalizedCheck check).word 14 layout true = some (word check) := by
  joint_certificate_decide

/-- The same resolved atoms are read at the independently checked ambient width fourteen. -/
theorem all_fixed_width_reads : ∀ check ∈ checks,
    SystemCheckPhase.resolveWord 14 layout true (normalizedCheck check) =
      some (atoms check) := by joint_certificate_decide

theorem logical_real_width : AddressedPauliMatrix.realAtWidth 14 logical := by decide +kernel

theorem source_quantum_checked : AddressedPauliMatrix.quantumCheck 14 interpretation = true := by
  decide +kernel

theorem logical_product_word : logical =
    interpretation.factors.foldl PauliString.mul (PauliString.identity 14) := by decide +kernel

theorem logical_matrix : signedMatrix 14 logical =
    AddressedPauliMatrix.observable 14 interpretation := by
  rw [logical_product_word]
  exact PauliWordMatrix.signedMatrix_product 14 interpretation.factors (by decide +kernel)

theorem pair_observables : ∀ pair ∈ normalizedPlan.preceding ++ [normalizedPlan.finalPair],
    pair.1.observable 14 layout true = some (connection logical) ∧
      pair.2.observable 14 layout true = some (bare 14) := by joint_certificate_decide

/-- Actual parent order and multiplicity are compared with full source words. -/
theorem parent_observables : List.Forall₂ (fun check p ↦
    AddressedPauliMatrix.realAtWidth 14 p ∧ check.observable 14 layout false = some p)
      normalizedPlan.parents parentWords := by joint_certificate_decide

theorem parents_from_source : ∀ p ∈ parentWords, p ∈ interpretation.parents := by decide +kernel

theorem complete_parent_rounds : ∀ p ∈ interpretation.parents, parentWords.count p = 3 := by
  decide +kernel

theorem actual_final_records : normalizedPlan.finalPair.1.result = (.c, 4) ∧
    normalizedPlan.finalPair.2.result = (.c, 5) ∧
    normalizedView.outcomeDecodeRecords = recordRange .c 0 6 := by joint_certificate_decide

theorem actual_word_matrix (check : Check) (member : check ∈ checks) :
    SystemCheckPhase.wordMatrix 15 (atoms check) = wordUnitary 15 check.basis (word check) := by
  have sameBasis := (SystemCheckAddressing.normalize_check_exact checkedLayout check
    (normalizedCheck check) (all_primitive_reads check member).1).2.2.1
  rw [← sameBasis]
  exact SystemCheckPhase.word_matrix 14 layout true (normalizedCheck check) (atoms check)
    (word check) (all_fixed_width_reads check member) (all_primitive_reads check member).2.2

theorem actual_word_branch (check : Check) (member : check ∈ checks)
    (ρ : Density 15) (b : Bool) :
    some (discardAncilla ((1 ⊗ₖ readout check.basis b) *
      (SystemCheckPhase.wordMatrix 15 (atoms check) * (ρ ⊗ₖ preparation check.basis) *
        (SystemCheckPhase.wordMatrix 15 (atoms check)).conjTranspose) *
      (1 ⊗ₖ readout check.basis b))) =
        checkBranch (normalizedCheck check) 14 layout true ρ b := by
  have sameBasis := (SystemCheckAddressing.normalize_check_exact checkedLayout check
    (normalizedCheck check) (all_primitive_reads check member).1).2.2.1
  rw [← sameBasis]
  exact SystemCheckPhase.word_branch 14 layout true (normalizedCheck check) (atoms check)
    (word check) (all_fixed_width_reads check member) (all_primitive_reads check member).2.2 ρ b

private theorem normalization_preimage {raw normalized : List Check}
    (aligned : List.Forall₂ (fun a b ↦
      SystemCheckAddressing.normalizeCheck checkedLayout a = some b) raw normalized)
    (check : Check) (member : check ∈ normalized) :
    ∃ original ∈ raw, SystemCheckAddressing.normalizeCheck checkedLayout original = some check := by
  induction aligned with
  | nil => simp at member
  | @cons a b as bs head tail ih =>
      rcases List.mem_cons.mp member with same | rest
      · subst check
        exact ⟨a, List.mem_cons_self, head⟩
      · obtain ⟨original, hm, he⟩ := ih rest
        exact ⟨original, List.mem_cons_of_mem _ hm, he⟩

/-- Every check used by the composed run comes from the same actual decoded primitive list. -/
theorem plan_checks_from_actual (check : Check)
    (member : check ∈ normalizedPlan.mergeChecks ++ normalizedPlan.parents) :
    ∃ original ∈ checks,
      SystemCheckAddressing.normalizeCheck checkedLayout original = some check := by
  have exactPlan := Plan.read_sound exact_normalized_plan
  rw [exactPlan.1, exactPlan.2] at member
  rcases List.mem_append.mp member with merge | parent
  · obtain ⟨original, hm, he⟩ := normalization_preimage all_checks_retained.1 check merge
    exact ⟨original, List.mem_append_left _ hm, he⟩
  · obtain ⟨original, hm, he⟩ := normalization_preimage all_checks_retained.2 check parent
    exact ⟨original, List.mem_append_right _ hm, he⟩

/-- The primitive branch and composed check branch use this very same normalized check. -/
theorem plan_check_primitive_branch (check : Check)
    (member : check ∈ normalizedPlan.mergeChecks ++ normalizedPlan.parents) :
    ∃ original ∈ checks, normalizedCheck original = check ∧
      ∀ (ρ : Density 15) (b : Bool),
        some (discardAncilla ((1 ⊗ₖ readout original.basis b) *
          (SystemCheckPhase.wordMatrix 15 (atoms original) * (ρ ⊗ₖ preparation original.basis) *
            (SystemCheckPhase.wordMatrix 15 (atoms original)).conjTranspose) *
          (1 ⊗ₖ readout original.basis b))) = checkBranch check 14 layout true ρ b := by
  obtain ⟨original, hm, hn⟩ := plan_checks_from_actual check member
  have same : normalizedCheck original = check :=
    Option.some.inj ((all_primitive_reads original hm).1.symm.trans hn)
  refine ⟨original, hm, same, fun ρ b ↦ ?_⟩
  rw [← same]
  exact actual_word_branch original hm ρ b

theorem actual_source_target : TranslationValidation.sourceTarget InjectionJointReadback.code
    InjectionJointReadback.sourceEnv InjectionJointReadback.sourceFactors =
      some InjectionJointReadback.groundFactors := by decide +kernel

/-- The actual source interpreter succeeds; correctness cannot be equality of failed readers. -/
theorem source_instrument_defined (ρ : Density 14) (b : Bool) :
    AddressedPauliMatrix.sourceInstrument InjectionJointReadback.code 14
      InjectionJointReadback.place InjectionJointReadback.sourceEnv
      InjectionJointReadback.sourceFactors ρ b =
        some (projHalf (AddressedPauliMatrix.observable 14 interpretation) b * ρ *
          projHalf (AddressedPauliMatrix.observable 14 interpretation) b) := by
  have interpreted : AddressedPauliMatrix.interpret InjectionJointReadback.code 14
      InjectionJointReadback.place InjectionJointReadback.groundFactors = some interpretation := by
    simpa only [actual_dimensions.1] using InjectionJointReadback.actual_interpretation.1
  simp [AddressedPauliMatrix.sourceInstrument, actual_source_target, interpreted]

/-- The retained primitive/check plan has the exact source branch on both addressed code spaces. -/
theorem run_measures_source (ρ : Density 14) (b : Bool)
    (hstate : ∀ p ∈ interpretation.parents, signedMatrix 14 p * ρ = ρ ∧
      ρ * signedMatrix 14 p = ρ) :
    run 14 layout normalizedPlan ρ b =
      AddressedPauliMatrix.sourceInstrument InjectionJointReadback.code 14
        InjectionJointReadback.place InjectionJointReadback.sourceEnv
        InjectionJointReadback.sourceFactors ρ b := by
  rw [source_instrument_defined]
  exact SystemAddressedSurgery.run_eq_source 14 layout normalizedPlan interpretation logical
    parentWords source_quantum_checked logical_real_width logical_matrix pair_observables
    parent_observables parents_from_source ρ b hstate

#verify_clean exact_normalization
#verify_clean exact_normalized_plan
#verify_clean all_checks_retained
#verify_clean actual_dimensions
#verify_clean all_primitive_reads
#verify_clean all_fixed_width_reads
#verify_clean logical_real_width
#verify_clean source_quantum_checked
#verify_clean logical_product_word
#verify_clean logical_matrix
#verify_clean pair_observables
#verify_clean parent_observables
#verify_clean parents_from_source
#verify_clean complete_parent_rounds
#verify_clean actual_final_records
#verify_clean actual_word_matrix
#verify_clean actual_word_branch
#verify_clean plan_checks_from_actual
#verify_clean plan_check_primitive_branch
#verify_clean actual_source_target
#verify_clean source_instrument_defined
#verify_clean run_measures_source

end FormalRV.Examples.CompilerExport.InjectionJointCertificate
