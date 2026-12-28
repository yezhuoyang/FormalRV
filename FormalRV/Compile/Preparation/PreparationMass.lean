import FormalRV.Compile.Preparation.PhysicalPreparation

/-!
# Total physical branch trace of preparation executions

This module proves total physical branch trace for accepted preparation executions, with `mass` the
summed trace of a list of branches. Checked ordinary observables give complete projective
measurements and unitary frames (`projective_trace`, `frame_trace`), and isometric named-state
delivery gives trace-preserving resets. The actual global code-space invariant justifies every
surgery step (`checked_leaf_mass`, `checked_leaf_preserves`), and list execution preserves total
trace through all branches, calls, loops and frame guards (`run_mass`).
`PhysicalPreparation.Evidence.mass_preserved` and `PhysicalPreparation.Evidence.output_mass` apply
this to the accepted target execution. The result concerns arbitrary complex input operators;
normalized inputs have total mass one.
-/

namespace FormalRV.Compile.PreparationMass

open FormalRV.QParamQEC.Syntax (CodeBlock)
open TranslationValidation (GroundFactor)
open AddressedPauliMatrix (Placement Density)
open PreparationExecution (DeliveryModel delivery)
open FormalRV.PauliRotation (projHalf)
open FormalRV.QEC.Semantics.Instr (projHalf_idem projHalf_add)

variable {d : Type*} [Fintype d] [DecidableEq d]

noncomputable def mass (states : List (TargetExecution.State (Matrix d d ℂ))) : ℂ :=
  (states.map fun state ↦ Matrix.trace state.quantum).sum

omit [DecidableEq d] in
theorem mass_append (first second : List (TargetExecution.State (Matrix d d ℂ))) :
    mass (first ++ second) = mass first + mass second := by
  simp only [mass, List.map_append, List.sum_append]

omit [DecidableEq d] in
theorem mass_flatMap (step : TargetExecution.Step (Matrix d d ℂ))
    (states : List (TargetExecution.State (Matrix d d ℂ)))
    (h : ∀ state ∈ states, mass (step state) = Matrix.trace state.quantum) :
    mass (states.flatMap step) = mass states := by
  induction states with
  | nil => rfl
  | cons state rest ih =>
      rw [List.flatMap_cons, mass_append, h state List.mem_cons_self,
        ih (fun next hn ↦ h next (List.mem_cons_of_mem state hn))]
      rfl

theorem projective_trace (P ρ : Matrix d d ℂ) (hP : P * P = 1) :
    Matrix.trace (projHalf P false * ρ * projHalf P false) +
      Matrix.trace (projHalf P true * ρ * projHalf P true) = Matrix.trace ρ := by
  have h (b : Bool) : Matrix.trace (projHalf P b * ρ * projHalf P b) =
      Matrix.trace (projHalf P b * ρ) := by
    rw [Matrix.trace_mul_comm (projHalf P b * ρ) (projHalf P b),
      ← Matrix.mul_assoc, projHalf_idem hP b]
  rw [h false, h true, ← Matrix.trace_add, ← Matrix.add_mul, projHalf_add, Matrix.one_mul]

theorem frame_trace (F ρ : Matrix d d ℂ) (hF : F.conjTranspose = F) (hI : F * F = 1) :
    Matrix.trace (F * ρ * F.conjTranspose) = Matrix.trace ρ := by
  rw [Matrix.trace_mul_comm (F * ρ) F.conjTranspose, ← Matrix.mul_assoc, hF, hI,
    Matrix.one_mul]

theorem checked_leaf_mass (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) (services : DeliveryModel (Fin (2 ^ width)))
    (action : TargetExecution.Action)
    (hq : PreparationMatch.quantumCheck code width place inventory action = true)
    (hn : PreparationTrace.DeliveryNormalized services action)
    (state : TargetExecution.State (Density width))
    (hs : AddressedExecution.GlobalSpace code width place inventory state.quantum) :
    mass (TargetExecution.densityLeaf (AddressedExecution.model width place) code
      (delivery services) action state) = Matrix.trace state.quantum := by
  cases action with
  | measurement environment protocol =>
      rw [AddressedExecution.checked_measurement_leaf code width place inventory
        environment protocol (delivery services) state hq hs]
      change Matrix.trace (projHalf _ false * state.quantum * projHalf _ false) +
        (Matrix.trace (projHalf _ true * state.quantum * projHalf _ true) + 0) = _
      rw [add_zero]
      exact projective_trace _ _
        (AddressedExecution.checked_action_laws code width place inventory _ hq).2.1
  | frame factors =>
      obtain ⟨hh, hi, _⟩ := AddressedExecution.checked_action_laws code width place inventory
        factors hq
      simpa only [TargetExecution.densityLeaf, mass, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] using frame_trace _ state.quantum hh hi
  | conditional pair factors =>
      obtain ⟨hh, hi, _⟩ := AddressedExecution.checked_action_laws code width place inventory
        factors hq
      simp only [TargetExecution.densityLeaf, mass, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      split
      · exact frame_trace _ state.quantum hh hi
      · rfl
  | rotation request =>
      obtain ⟨hh, hi, _⟩ := AddressedExecution.checked_action_laws code width place inventory
        request.factors hq
      simpa only [TargetExecution.densityLeaf, mass, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] using
          RotationPrimitive.trace _ state.quantum hh hi
            (RotationPrimitive.angle request.negative request.exponent)
  | preparation species family band =>
      simpa only [TargetExecution.densityLeaf, delivery, mass, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] using
          PreparationTrace.carrier_trace (services species family band) hn state.quantum

theorem checked_leaf_preserves (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) (services : DeliveryModel (Fin (2 ^ width)))
    (action : TargetExecution.Action)
    (hq : PreparationMatch.quantumCheck code width place inventory action = true)
    (hl : PreparationMatch.DeliveryLaws code width place inventory services action)
    (state : TargetExecution.State (Density width))
    (hs : AddressedExecution.GlobalSpace code width place inventory state.quantum) :
    ∀ next ∈ TargetExecution.densityLeaf (AddressedExecution.model width place) code
      (delivery services) action state,
      AddressedExecution.GlobalSpace code width place inventory next.quantum := by
  cases action with
  | measurement environment protocol =>
      exact AddressedExecution.checked_densityLeaf_preserves code width place inventory
        (delivery services) _ state hq hs
  | rotation request | frame factors =>
      exact AddressedExecution.checked_densityLeaf_preserves code width place inventory
        (delivery services) _ state hq hs
  | conditional pair factors =>
      exact AddressedExecution.checked_densityLeaf_preserves code width place inventory
        (delivery services) _ state hq hs
  | preparation species family band =>
      intro next hn
      simp only [TargetExecution.densityLeaf, delivery, List.mem_singleton] at hn
      subst next
      exact (services species family band).preserves
        (AddressedExecution.checks code width place inventory) hl state.quantum hs

theorem run_mass (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) (services : DeliveryModel (Fin (2 ^ width)))
    (instructions : List TargetExecution.Action)
    (hq : ∀ action ∈ instructions, PreparationMatch.quantumCheck code width place inventory action =
    true)
    (hl : ∀ action ∈ instructions, PreparationMatch.DeliveryLaws code width place inventory
    services action)
    (hn : ∀ action ∈ instructions, PreparationTrace.DeliveryNormalized services action)
    (state : TargetExecution.State (Density width))
    (hs : AddressedExecution.GlobalSpace code width place inventory state.quantum) :
    mass (TargetExecution.run
      (TargetExecution.densityLeaf (AddressedExecution.model width place) code (delivery services))
      instructions state) = Matrix.trace state.quantum := by
  induction instructions generalizing state with
  | nil => simp [TargetExecution.run, mass]
  | cons action rest ih =>
      have hp := checked_leaf_preserves code width place inventory services action
        (hq action List.mem_cons_self) (hl action List.mem_cons_self) state hs
      change mass ((TargetExecution.densityLeaf (AddressedExecution.model width place) code
        (delivery services) action state).flatMap _) = _
      rw [mass_flatMap _ _ (fun next hnext ↦ ih
        (fun a ha ↦ hq a (List.mem_cons_of_mem action ha))
        (fun a ha ↦ hl a (List.mem_cons_of_mem action ha))
        (fun a ha ↦ hn a (List.mem_cons_of_mem action ha)) next (hp next hnext))]
      exact checked_leaf_mass code width place inventory services action
        (hq action List.mem_cons_self) (hn action List.mem_cons_self) state hs

#verify_clean mass_append
#verify_clean mass_flatMap
#verify_clean projective_trace
#verify_clean frame_trace
#verify_clean checked_leaf_mass
#verify_clean checked_leaf_preserves
#verify_clean run_mass

end FormalRV.Compile.PreparationMass

namespace FormalRV.Compile.PhysicalPreparation

open FormalRV.QParamQEC.Syntax (SourceFile File)
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement Density)
open PreparationExecution (Ports DeliveryModel delivery)
open ObservedPreparationExecution (LogicalModel Kraus)
open EncodingIsometry (encodeDensity trace_encode)

variable {source : SourceFile} {target : File} {environment : Environment}
  {width logicalWidth : Nat} {place : Placement} {inventory : List GroundFactor}
  {loopBudget callFuel syntaxBudget : Nat}

/-- Total trace is preserved by the actual accepted target execution. There is no observation
in this conclusion, so a decoding map cannot hide lost or amplified physical mass. -/
theorem Evidence.mass_preserved
    (c : CheckedPreparationExecution.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (logical : LogicalModel (Fin (2 ^ logicalWidth)))
    (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (e : Evidence c logical services observations)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density logicalWidth) :
    (TargetExecution.denote
      (TargetExecution.densityLeaf (AddressedExecution.model width place) c.code
      (delivery services))
      target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
      target.body { quantum := encodeDensity e.encoding.matrix ρ, outcomes := outcomes }).map
        PreparationMass.mass = .ok (Matrix.trace ρ) := by
  simp only [TargetExecution.denote, c.expanded, Except.map]
  congr 1
  rw [PreparationMass.run_mass c.code width place inventory services c.instructions
    (List.all_eq_true.mp c.operators) e.servicesValid e.servicesNormalized
    { quantum := encodeDensity e.encoding.matrix ρ, outcomes := outcomes }
    (e.encoding.codespace ρ)]
  exact trace_encode e.encoding.matrix e.encoding.isometry ρ

theorem Evidence.output_mass
    (c : CheckedPreparationExecution.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (logical : LogicalModel (Fin (2 ^ logicalWidth)))
    (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (e : Evidence c logical services observations)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density logicalWidth)
    (outputs : List (TargetExecution.State (Density width)))
    (h : TargetExecution.denote
      (TargetExecution.densityLeaf (AddressedExecution.model width place) c.code
      (delivery services))
      target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
      target.body { quantum := encodeDensity e.encoding.matrix ρ, outcomes := outcomes } =
      .ok outputs) :
    PreparationMass.mass outputs = Matrix.trace ρ := by
  have hm := e.mass_preserved c logical services observations outcomes ρ
  simpa only [h, Except.map, Except.ok.injEq] using hm

#verify_clean Evidence.mass_preserved
#verify_clean Evidence.output_mass

end FormalRV.Compile.PhysicalPreparation
