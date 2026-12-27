import FormalRV.Compile.Code.AddressedPauliMatrix
import FormalRV.Compile.Execution.TargetExecution
import FormalRV.Compile.Validation.ValidatedSequence

/-!
# Addressed signed-Pauli operator model for target execution

The concrete addressed signed-Pauli interpreter supplies the operator model (`model`) used by target
execution. A total lookup has a zero fallback, but acceptance proves that every used factor has a
successful signed interpretation (`checked_factors_defined`). A finite inventory fixes the global parent
code spaces (`globalize`, `GlobalSpace`). Each action is checked against that inventory (`checkAction`,
`checkExecutionAction`); different actions need not commute. The checked laws include
`checked_projective_preserves`, `checked_frame_preserves`, `checked_measurement_leaf`,
`checked_rotation_preserves` and `checked_densityLeaf_preserves`, and examples accept independent and
mixed-Y actions and refuse missing global blocks, aliases and anticommuting single actions. The results
concern ideal quantum instruments and leave preparation services explicit.
-/

namespace FormalRV.Compile.AddressedExecution

open FormalRV.Framework.PauliSem
open FormalRV.Compile.CodeInterpretation
open FormalRV.Compile.SignedPauliMatrix
open FormalRV.Compile.TranslationValidation
open FormalRV.Compile.AddressedPauliMatrix
open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM.Instrument
open FormalRV.PauliRotation

noncomputable def model (width : Nat) (place : Placement) : OperatorModel (Fin (2 ^ width)) :=
  { factor := fun code f ↦
      ((addressedFactor code width place f).map (signedMatrix width)).getD 0
    parentChecks := fun code a ↦ code.stabs.map fun g ↦
      signedMatrix width (ambient width code.n (place a) (denseOper code.n g)) }

theorem model_factor_exact (code : CodeBlock) (width : Nat) (place : Placement)
    (f : GroundFactor) (p : PauliString)
    (h : selectedLogical code f.2.2.2 f.2.2.1 = some p) :
    (model width place).factor code f =
      signedMatrix width (ambient width code.n (place (address f)) p) := by
  simp [model, addressedFactor_exact code width place f p h]

private theorem mapped_factors (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List GroundFactor) (ps : List PauliString)
    (h : fs.mapM (addressedFactor code width place) = some ps) :
    fs.map ((model width place).factor code) = ps.map (signedMatrix width) := by
  induction fs generalizing ps with
  | nil => simpa using! congrArg (List.map (signedMatrix width)) (Option.some.inj h)
  | cons f fs ih =>
      simp only [List.mapM_cons] at h
      cases hh : addressedFactor code width place f with
      | none => simp [hh] at h
      | some p =>
          cases ht : fs.mapM (addressedFactor code width place) with
          | none => simp [hh, ht] at h
          | some rest =>
              have heq : p :: rest = ps := by simpa [hh, ht] using! h
              rw [← heq, List.map_cons, List.map_cons, ih rest ht]
              simp [model, hh]

theorem interpreted_product (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List GroundFactor) (d : Interpretation)
    (h : interpret code width place fs = some d) :
    (model width place).product code fs = observable width d := by
  simp only [interpret, Option.map_eq_some_iff] at h
  obtain ⟨ps, hp, rfl⟩ := h
  simp only [OperatorModel.product, observable, mapped_factors code width place fs ps hp,
    List.prod_eq_foldl]

theorem parent_model_exact (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List GroundFactor) :
    (addresses fs).flatMap ((model width place).parentChecks code) =
      (parentPaulis code width place fs).map (signedMatrix width) := by
  simp [parentPaulis, model, List.map_flatMap, List.map_map, Function.comp_def]

theorem addresses_groundTarget (e : Environment) (target : LTarget) :
    addresses (groundTarget e target) = parents e target := by
  simp [addresses, groundTarget, groundFactor, address, parents, List.map_map, Function.comp_def]

theorem interpreted_plan (code : CodeBlock) (width : Nat) (place : Placement)
    (e : Environment) (p : Protocol) (d : Interpretation)
    (h : interpret code width place (groundTarget e p.target) = some d) :
    p.plan (model width place) code e =
      plan width d (e.eval p.rounds) (e.eval p.rounds - 1) := by
  have hp := interpreted_product code width place _ d h
  have hs := parent_model_exact code width place (groundTarget e p.target)
  rw [addresses_groundTarget, ← interpreted_parents code width place _ d h] at hs
  simp only [Protocol.plan, plan, hp, hs, AddressedPauliMatrix.parentMatrices]

/-- Inventory factors supply block addresses only. The actual action factors are separately
interpreted, so an inventory cannot substitute a different logical representative. -/
noncomputable def checks (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) : List (Density width) :=
  (parentPaulis code width place inventory).map (signedMatrix width)

def globalize (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) (d : Interpretation) : Interpretation :=
  { d with parents := parentPaulis code width place inventory }

def checkAction (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory fs : List GroundFactor) : Bool :=
  checkCode code && layoutValid width code.n place (inventory ++ fs) &&
    decide (∀ a ∈ addresses fs, a ∈ addresses inventory) &&
    match interpret code width place fs with
    | none => false
    | some d => quantumCheck width (globalize code width place inventory d)

theorem checked_layout (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory fs : List GroundFactor)
    (h : checkAction code width place inventory fs = true) :
    checkCode code = true ∧ layoutValid width code.n place (inventory ++ fs) = true := by
  simp only [checkAction, Bool.and_eq_true] at h
  exact h.1.1

theorem checkAction_interpret (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory fs : List GroundFactor)
    (h : checkAction code width place inventory fs = true) :
    ∃ d, interpret code width place fs = some d ∧
      quantumCheck width (globalize code width place inventory d) = true ∧
      (∀ a ∈ addresses fs, a ∈ addresses inventory) := by
  simp only [checkAction, Bool.and_eq_true, decide_eq_true_eq] at h
  cases hd : interpret code width place fs with
  | none => simp [hd] at h
  | some d => exact ⟨d, rfl, by simpa [hd] using! h.2, h.1.2⟩

/-- Accepted actions cannot use the model's failed-lookup fallback. -/
theorem checked_factors_defined (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory fs : List GroundFactor)
    (h : checkAction code width place inventory fs = true) :
    ∃ ps, fs.mapM (addressedFactor code width place) = some ps ∧
      fs.map ((model width place).factor code) = ps.map (signedMatrix width) := by
  obtain ⟨d, hd, _, _⟩ := checkAction_interpret code width place inventory fs h
  simp only [interpret, Option.map_eq_some_iff] at hd
  obtain ⟨ps, hp, _⟩ := hd
  exact ⟨ps, hp, mapped_factors code width place fs ps hp⟩

/-- Static laws are derived from finite signed supports, not assumed about matrices. -/
theorem checked_action_laws (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory fs : List GroundFactor)
    (h : checkAction code width place inventory fs = true) :
    let P := (model width place).product code fs
    P.conjTranspose = P ∧ P * P = 1 ∧
      (∀ S ∈ (addresses fs).flatMap ((model width place).parentChecks code),
        S ∈ checks code width place inventory) ∧
      ∀ S ∈ checks code width place inventory,
        S.conjTranspose = S ∧ S * P = P * S := by
  obtain ⟨d, hd, hq, ha⟩ := checkAction_interpret code width place inventory fs h
  have hv := quantumCheck_plan_valid width (globalize code width place inventory d) 0 0 0 hq
    (by intro g hg; simp)
  have heq := interpreted_product code width place fs d hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [heq, plan, observable, globalize] using! hv.1
  · simpa only [heq, plan, observable, globalize] using! hv.2.1
  · intro S hS
    obtain ⟨a, ham, hSa⟩ := List.mem_flatMap.mp hS
    rw [checks, ← parent_model_exact]
    exact List.mem_flatMap.mpr ⟨a, ha a ham, hSa⟩
  · intro S hS
    have hs := hv.2.2 S hS
    exact ⟨hs.1, by simpa only [heq, plan, observable, globalize] using! hs.2.2.2⟩

def GlobalSpace (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) (ρ : Density width) : Prop :=
  ∀ S ∈ checks code width place inventory, S * ρ = ρ ∧ ρ * S = ρ

theorem checked_plan_valid (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) (e : Environment) (p : Protocol) (ρ : Density width)
    (h : checkAction code width place inventory (groundTarget e p.target) = true)
    (hs : GlobalSpace code width place inventory ρ) :
    (p.plan (model width place) code e).ValidFor ρ := by
  obtain ⟨hh, hi, hp, hc⟩ := checked_action_laws code width place inventory _ h
  refine ⟨hh, hi, ?_⟩
  intro S hS
  have hm := hp S (by simpa only [addresses_groundTarget] using! hS)
  exact ⟨(hc S hm).1, (hs S hm).1, (hs S hm).2, (hc S hm).2⟩

theorem checked_projective_preserves (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory fs : List GroundFactor) (ρ : Density width) (b : Bool)
    (h : checkAction code width place inventory fs = true)
    (hs : GlobalSpace code width place inventory ρ) :
    GlobalSpace code width place inventory
      (projHalf ((model width place).product code fs) b * ρ *
        projHalf ((model width place).product code fs) b) := by
  have hc := (checked_action_laws code width place inventory fs h).2.2.2
  intro S hS
  exact FormalRV.QEC.Semantics.CanonicalSurgery.source_branch_stabilized
    _ S ρ b (hs S hS).1 (hs S hS).2 (hc S hS).2

theorem checked_frame_preserves (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory fs : List GroundFactor) (ρ : Density width) (b : Bool)
    (h : checkAction code width place inventory fs = true)
    (hs : GlobalSpace code width place inventory ρ) :
    GlobalSpace code width place inventory
      (if b then (model width place).product code fs * ρ *
        ((model width place).product code fs).conjTranspose else ρ) := by
  have hc := (checked_action_laws code width place inventory fs h).2.2.2
  exact ValidatedSequence.frame_preserves_codespace
    (checks code width place inventory) ((model width place).product code fs)
    ⟨ρ, fun _ _ ↦ false⟩ b hs hc

open TargetExecution (Action)

/-- Preparation has a separate typed service contract. This certificate covers measurement,
unconditional frames, and runtime conditional frames in the executable target action list. -/
def checkExecutionAction (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) : Action → Bool
  | .measurement e p => checkAction code width place inventory (groundTarget e p.target)
  | .frame fs => checkAction code width place inventory fs
  | .conditional _ fs => checkAction code width place inventory fs
  | .rotation request => checkAction code width place inventory request.factors
  | .preparation _ _ _ => false

theorem checked_measurement_leaf (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) (e : Environment) (p : Protocol)
    (delivery : FormalRV.QParamPPM.MagicSpecies → String → TargetExecution.Pair →
      TargetExecution.Step (Density width)) (state : TargetExecution.State (Density width))
    (h : checkAction code width place inventory (groundTarget e p.target) = true)
    (hs : GlobalSpace code width place inventory state.quantum) :
    TargetExecution.densityLeaf (model width place) code delivery (.measurement e p) state =
      [false, true].map fun b ↦
        { state.write ((p.merged.mout.at e).2 - 2, (p.merged.mout.at e).2) b with
          quantum := projHalf (p.plan (model width place) code e).observable b * state.quantum *
            projHalf (p.plan (model width place) code e).observable b } := by
  have hv := checked_plan_valid code width place inventory e p state.quantum h hs
  simp only [TargetExecution.densityLeaf]
  apply List.map_congr_left
  intro b hb
  rw [FormalRV.QEC.Semantics.CanonicalSurgery.runRepeatedThenParentRounds_eq_source
    _ _ _ _ state.quantum hv.1 hv.2.1 b hv.2.2]

theorem checked_rotation_preserves (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory fs : List GroundFactor) (ρ : Density width) (θ : ℝ)
    (h : checkAction code width place inventory fs = true)
    (hs : GlobalSpace code width place inventory ρ) :
    GlobalSpace code width place inventory
      (rotOf θ ((model width place).product code fs) * ρ *
        (rotOf θ ((model width place).product code fs)).conjTranspose) := by
  obtain ⟨hh, hi, hp, hc⟩ := checked_action_laws code width place inventory fs h
  intro S hS
  exact RotationPrimitive.preserves _ S ρ (hc S hS).2 hh (hs S hS).1 (hs S hS).2 θ

/-- Every resulting branch preserves the global code space, including the branch records
written by actual target execution and either outcome of a runtime conditional frame. -/
theorem checked_densityLeaf_preserves (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor)
    (delivery : FormalRV.QParamPPM.MagicSpecies → String → TargetExecution.Pair →
      TargetExecution.Step (Density width)) (action : Action)
    (state : TargetExecution.State (Density width))
    (h : checkExecutionAction code width place inventory action = true)
    (hs : GlobalSpace code width place inventory state.quantum) :
    ∀ next ∈ TargetExecution.densityLeaf (model width place) code delivery action state,
      GlobalSpace code width place inventory next.quantum := by
  cases action with
  | measurement e p =>
      rw [checked_measurement_leaf code width place inventory e p delivery state h hs]
      intro next hn
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hn
      exact checked_projective_preserves code width place inventory _ state.quantum b h hs
  | frame fs =>
      intro next hn
      simp only [TargetExecution.densityLeaf, List.mem_singleton] at hn
      subst next
      exact checked_frame_preserves code width place inventory fs state.quantum true h hs
  | conditional pair fs =>
      intro next hn
      simp only [TargetExecution.densityLeaf, List.mem_singleton] at hn
      subst next
      exact checked_frame_preserves code width place inventory fs state.quantum
        (state.outcomes pair) h hs
  | rotation request =>
      intro next hn
      simp only [TargetExecution.densityLeaf, List.mem_singleton] at hn
      subst next
      exact checked_rotation_preserves code width place inventory request.factors state.quantum
        _ h hs
  | preparation species family band => cases h

private def consecutive (n : Nat) : Placement := fun a i ↦ a.2 * n + i
private def twoBlocks : List GroundFactor := [("data", 0, 0, .x), ("data", 1, 0, .x)]

/-- Two successive operations may anticommute with each other while both preserve the code. -/
theorem independent_actions_checked :
    checkAction steane 14 (consecutive 7) twoBlocks [("data", 0, 0, .x)] = true ∧
    checkAction steane 14 (consecutive 7) twoBlocks [("data", 0, 0, .z)] = true := by decide

theorem global_mixed_y_checked :
    checkAction steane 14 (consecutive 7) twoBlocks
      [("data", 0, 0, .y), ("data", 1, 0, .z)] = true := by decide

theorem missing_global_block_refused :
    checkAction steane 14 (consecutive 7) [("data", 0, 0, .x)]
      [("data", 1, 0, .z)] = false := by decide

theorem global_alias_refused :
    checkAction steane 14 (fun _ i ↦ i) twoBlocks [("data", 0, 0, .x)] = false := by decide

theorem anticommuting_single_action_refused :
    checkAction steane 14 (consecutive 7) twoBlocks
      [("data", 0, 0, .x), ("data", 0, 0, .z)] = false := by decide

#verify_clean model_factor_exact
#verify_clean interpreted_product
#verify_clean parent_model_exact
#verify_clean addresses_groundTarget
#verify_clean interpreted_plan
#verify_clean checked_layout
#verify_clean checkAction_interpret
#verify_clean checked_factors_defined
#verify_clean checked_action_laws
#verify_clean checked_plan_valid
#verify_clean checked_projective_preserves
#verify_clean checked_frame_preserves
#verify_clean checked_measurement_leaf
#verify_clean checked_rotation_preserves
#verify_clean checked_densityLeaf_preserves
#verify_clean independent_actions_checked
#verify_clean global_mixed_y_checked
#verify_clean missing_global_block_refused
#verify_clean global_alias_refused
#verify_clean anticommuting_single_action_refused

end FormalRV.Compile.AddressedExecution
