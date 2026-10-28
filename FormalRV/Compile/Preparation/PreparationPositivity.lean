import FormalRV.Compile.Preparation.PreparationMass
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic

/-!
# Positivity of physical preparation branches

Positive input operators produce positive physical branches. Preparation positivity follows from its actual
Kraus family (`kraus_positive`, `carrier_positive`), and surgery uses its checked projector law
(`projector_hermitian`, `checked_leaf_positive`, `run_positive`). Combined with total trace, every event on
the source-visible records has a real probability between zero and one (`event_interval`,
`PhysicalPreparation.Evidence.output_positive`, `PhysicalPreparation.Evidence.event_probability`).
-/

namespace FormalRV.Compile.PreparationPositivity

open FormalRV.QParamQEC.Syntax (CodeBlock)
open TranslationValidation (GroundFactor)
open AddressedPauliMatrix (Placement Density)
open PreparationExecution (DeliveryModel delivery)
open ObservedPreparationExecution (Kraus carrierKraus carrierKraus_run)
open FormalRV.PauliRotation (projHalf)
open scoped ComplexOrder BigOperators

variable {P L : Type*} [Fintype P] [Fintype L]

theorem kraus_positive (a : Kraus P L) (ρ : Matrix P P ℂ) (hρ : ρ.PosSemidef) :
    (a.run ρ).PosSemidef := by
  simpa only [Kraus.run] using Matrix.posSemidef_sum Finset.univ
    (fun i _ ↦ hρ.mul_mul_conjTranspose_same (a.operator i))

theorem carrier_positive [DecidableEq P] (carrier : PreparationExecution.Carrier P species)
    (ρ : Matrix P P ℂ) (hρ : ρ.PosSemidef) : (carrier.targetChannel ρ).PosSemidef := by
  rw [← carrierKraus_run]
  exact kraus_positive _ ρ hρ

theorem projector_hermitian [DecidableEq P] (A : Matrix P P ℂ)
    (hA : A.conjTranspose = A) (outcome : Bool) :
    (projHalf A outcome).conjTranspose = projHalf A outcome := by
  cases outcome <;> simp [projHalf, hA]

theorem checked_leaf_positive (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) (services : DeliveryModel (Fin (2 ^ width)))
    (action : TargetExecution.Action)
    (hq : PreparationMatch.quantumCheck code width place inventory action = true)
    (state : TargetExecution.State (Density width))
    (hs : AddressedExecution.GlobalSpace code width place inventory state.quantum)
    (hρ : state.quantum.PosSemidef) :
    ∀ next ∈ TargetExecution.densityLeaf (AddressedExecution.model width place) code
      (delivery services) action state, next.quantum.PosSemidef := by
  cases action with
  | measurement environment protocol =>
      rw [AddressedExecution.checked_measurement_leaf code width place inventory
        environment protocol (delivery services) state hq hs]
      intro next hn
      obtain ⟨outcome, _, rfl⟩ := List.mem_map.mp hn
      have hh : (protocol.plan (AddressedExecution.model width place) code environment).observable.conjTranspose =
          (protocol.plan (AddressedExecution.model width place) code environment).observable :=
        (AddressedExecution.checked_action_laws code width place inventory _ hq).1
      have hp := hρ.mul_mul_conjTranspose_same
        (projHalf (protocol.plan (AddressedExecution.model width place) code environment).observable outcome)
      rwa [projector_hermitian _ hh outcome] at hp
  | rotation request | frame factors =>
      intro next hn
      simp only [TargetExecution.densityLeaf, List.mem_singleton] at hn
      subst next
      exact hρ.mul_mul_conjTranspose_same _
  | conditional pair factors =>
      intro next hn
      simp only [TargetExecution.densityLeaf, List.mem_singleton] at hn
      subst next
      change (if state.outcomes pair then _ else state.quantum).PosSemidef
      split
      · exact hρ.mul_mul_conjTranspose_same _
      · exact hρ
  | preparation species family band =>
      intro next hn
      simp only [TargetExecution.densityLeaf, delivery, List.mem_singleton] at hn
      subst next
      exact carrier_positive _ state.quantum hρ

theorem run_positive (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) (services : DeliveryModel (Fin (2 ^ width)))
    (instructions : List TargetExecution.Action)
    (hq : ∀ action ∈ instructions, PreparationMatch.quantumCheck code width place inventory action = true)
    (hl : ∀ action ∈ instructions, PreparationMatch.DeliveryLaws code width place inventory services action)
    (state : TargetExecution.State (Density width))
    (hs : AddressedExecution.GlobalSpace code width place inventory state.quantum)
    (hρ : state.quantum.PosSemidef) :
    ∀ next ∈ TargetExecution.run
      (TargetExecution.densityLeaf (AddressedExecution.model width place) code (delivery services))
      instructions state, next.quantum.PosSemidef := by
  induction instructions generalizing state with
  | nil => simpa only [TargetExecution.run, List.mem_singleton, forall_eq] using hρ
  | cons action rest ih =>
      intro next hn
      obtain ⟨middle, hm, hn⟩ := List.mem_flatMap.mp hn
      exact ih (fun a ha ↦ hq a (List.mem_cons_of_mem action ha))
        (fun a ha ↦ hl a (List.mem_cons_of_mem action ha)) middle
        (PreparationMass.checked_leaf_preserves code width place inventory services action
          (hq action List.mem_cons_self) (hl action List.mem_cons_self) state hs middle hm)
        (checked_leaf_positive code width place inventory services action
          (hq action List.mem_cons_self) state hs hρ middle hm) next hn

theorem event_interval (states : List (FormalRV.QParamPPM.Instrument.State (Matrix P P ℂ)))
    (h : ∀ state ∈ states, state.quantum.PosSemidef)
    (event : (FormalRV.QParamPPM.CReg → Nat → Bool) → Bool) :
    0 ≤ ExecutionObservation.eventWeight event states ∧
      ExecutionObservation.eventWeight event states ≤
        (states.map fun state ↦ Matrix.trace state.quantum).sum := by
  induction states with
  | nil => simp [ExecutionObservation.eventWeight]
  | cons state rest ih =>
      have hs := (h state List.mem_cons_self).trace_nonneg
      have ht := ih (fun next hn ↦ h next (List.mem_cons_of_mem state hn))
      have he : 0 ≤ (if event state.records then Matrix.trace state.quantum else 0) ∧
          (if event state.records then Matrix.trace state.quantum else 0) ≤ Matrix.trace state.quantum := by
        split <;> simp_all
      simpa only [ExecutionObservation.eventWeight, List.map_cons, List.sum_cons] using
        And.intro (add_nonneg he.1 ht.1) (add_le_add he.2 ht.2)

#verify_clean kraus_positive
#verify_clean carrier_positive
#verify_clean projector_hermitian
#verify_clean checked_leaf_positive
#verify_clean run_positive
#verify_clean event_interval

end FormalRV.Compile.PreparationPositivity

namespace FormalRV.Compile.PhysicalPreparation

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File)
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement Density)
open PreparationExecution (Ports DeliveryModel delivery)
open ObservedPreparationExecution (LogicalModel Kraus)
open EncodingIsometry (encodeDensity)
open scoped ComplexOrder

variable {source : SourceFile} {target : File} {environment : Environment}
  {width logicalWidth : Nat} {place : Placement} {inventory : List GroundFactor}
  {loopBudget callFuel syntaxBudget : Nat}

theorem Evidence.output_positive
    (c : CheckedPreparationExecution.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (logical : LogicalModel (Fin (2 ^ logicalWidth)))
    (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (e : Evidence c logical services observations)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density logicalWidth) (hρ : ρ.PosSemidef)
    (outputs : List (TargetExecution.State (Density width)))
    (h : TargetExecution.denote
      (TargetExecution.densityLeaf (AddressedExecution.model width place) c.code (delivery services))
      target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
      target.body { quantum := encodeDensity e.encoding.matrix ρ, outcomes := outcomes } = .ok outputs) :
    ∀ state ∈ outputs, state.quantum.PosSemidef := by
  have hp := PreparationPositivity.run_positive c.code width place inventory services c.instructions
    (List.all_eq_true.mp c.operators) e.servicesValid
    { quantum := encodeDensity e.encoding.matrix ρ, outcomes := outcomes } (e.encoding.codespace ρ)
    (hρ.mul_mul_conjTranspose_same e.encoding.matrix)
  simp only [TargetExecution.denote, c.expanded, Except.map, Except.ok.injEq] at h
  rwa [h] at hp

/-- Every event on the source-visible records has an ordinary probability for a normalized
positive input. The complex order also states that its imaginary component is zero. -/
theorem Evidence.event_probability
    (c : CheckedPreparationExecution.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (logical : LogicalModel (Fin (2 ^ logicalWidth)))
    (services : DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (e : Evidence c logical services observations)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density logicalWidth) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (outputs : List (TargetExecution.State (Density width)))
    (h : TargetExecution.denote
      (TargetExecution.densityLeaf (AddressedExecution.model width place) c.code (delivery services))
      target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
      target.body { quantum := encodeDensity e.encoding.matrix ρ, outcomes := outcomes } = .ok outputs)
    (event : (CReg → Nat → Bool) → Bool) :
    0 ≤ ExecutionObservation.eventWeight event
      (outputs.map (ExecutionSimulation.observe c.after.records initial)) ∧
      ExecutionObservation.eventWeight event
        (outputs.map (ExecutionSimulation.observe c.after.records initial)) ≤ 1 := by
  have hp := e.output_positive c logical services observations outcomes ρ hρ outputs h
  have hi := PreparationPositivity.event_interval
    (outputs.map (ExecutionSimulation.observe c.after.records initial)) (by
      intro state hs
      obtain ⟨actual, ha, rfl⟩ := List.mem_map.mp hs
      exact hp actual ha) event
  have hm := e.output_mass c logical services observations outcomes ρ outputs h
  rw [ht] at hm
  have hmass : ((outputs.map (ExecutionSimulation.observe c.after.records initial)).map
      fun state ↦ Matrix.trace state.quantum).sum = 1 := by
    simpa only [PreparationMass.mass, List.map_map, Function.comp_def,
      ExecutionSimulation.observe] using hm
  exact ⟨hi.1, hmass ▸ hi.2⟩

#verify_clean Evidence.output_positive
#verify_clean Evidence.event_probability

end FormalRV.Compile.PhysicalPreparation
