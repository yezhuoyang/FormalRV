import FormalRV.Compile.SystemSurgeryRun
import FormalRV.Examples.CompilerExport.SurgerySystemCertificate

/-!
The whole retained-word ideal instrument of the actual Steane logical-Y fixture agrees with
its source signed logical measurement. The plan is read from the existing view of exactly
the resource-certified materialized instructions. Its three connection/bare pairs and all
eighteen parent checks are aligned with the exported code declaration in source order.

This theorem uses SystemSurgeryQuantum's primitive matrix interpretation contract, fresh
ancilla preparation, ideal record-preserving decoders and virtual routing. It is not an
unconditional physical SysProg or noisy fault-tolerance theorem. The public result here is
the final pair's XOR; this fixture has no emitted consumer binding the original source bit.
-/

namespace FormalRV.Examples.CompilerExport.SurgeryRunCertificate

open Matrix FormalRV.PauliRotation
open FormalRV.Framework.PauliSem
open FormalRV.Compile
open FormalRV.Compile.SystemSurgery FormalRV.Compile.SystemSurgeryRun
open FormalRV.Compile.SignedPauliMatrix

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

abbrev code := SurgerySystemCertificate.code
abbrev layout := SurgerySystemCertificate.layout
abbrev logical := SurgerySystemCertificate.logical

def plan : Plan := (Plan.read SurgerySystemCertificate.view).get (by decide +kernel)

def interpretedCode : FormalRV.QEC.StabilizerCode :=
  (CodeInterpretation.interpretCode code).get (by decide +kernel)

/-- The parent schedule is exactly three complete rounds in declaration order. -/
def parentWords : List PauliString := (List.replicate code.d interpretedCode.checks).flatten

theorem actual_plan_read : Plan.read SurgerySystemCertificate.view = some plan := by
  decide +kernel

theorem exact_retained_plan :
    plan.mergeChecks = SurgerySystemCertificate.view.mergeChecks ∧
      plan.parents = SurgerySystemCertificate.view.parentChecks :=
  Plan.read_sound actual_plan_read

theorem actual_plan_dimensions : plan.preceding.length = 2 ∧ plan.parents.length = 18 := by
  decide +kernel

theorem interpreted_actual_code : CodeInterpretation.interpretCode code = some interpretedCode := by
  decide +kernel

theorem selected_actual_logical :
    CodeInterpretation.selectedLogical code .y 0 = some logical := by decide +kernel

theorem logical_width : logical.ops.length = code.n := by decide +kernel

theorem logical_real : logical.phase = .plus ∨ logical.phase = .minus :=
  Or.inr SurgerySystemCertificate.logical_y_sign.1

/-- The finite agreement check retains the signed connection, bare check and each pair's order. -/
theorem pair_observables : ∀ pair ∈ plan.preceding ++ [plan.finalPair],
    pair.1.observable code.n layout true = some (connection logical) ∧
      pair.2.observable code.n layout true = some (bare code.n) := by decide +kernel

/-- These are Pauli-string comparisons, not exponential matrix evaluation. -/
theorem parent_observables : List.Forall₂ (fun check p =>
    p.ops.length = code.n ∧ (p.phase = .plus ∨ p.phase = .minus) ∧
      check.observable code.n layout false = some p) plan.parents parentWords := by
  decide +kernel

theorem preceding_pairs_agree : ∀ pair ∈ plan.preceding,
    PairAgrees code.n layout (signedMatrix code.n logical) pair := by
  intro pair member
  have h := pair_observables pair (List.mem_append_left _ member)
  exact pair_agrees_observable code.n layout pair logical logical_width logical_real h.1 h.2

theorem final_pair_agrees :
    PairAgrees code.n layout (signedMatrix code.n logical) plan.finalPair := by
  have h := pair_observables plan.finalPair (by simp)
  exact pair_agrees_observable code.n layout plan.finalPair logical logical_width logical_real
    h.1 h.2

private theorem parent_alignment {checks : List Check} {words : List PauliString}
    (accepted : List.Forall₂ (fun check p =>
      p.ops.length = code.n ∧ (p.phase = .plus ∨ p.phase = .minus) ∧
        check.observable code.n layout false = some p) checks words) :
    List.Forall₂ (ParentAgrees code.n layout) checks (words.map (signedMatrix code.n)) := by
  induction accepted with
  | nil => exact .nil
  | @cons check p checks words head tail ih =>
      exact .cons (parent_agrees_observable code.n layout check p head.1 head.2.1 head.2.2) ih

theorem parents_agree : List.Forall₂ (ParentAgrees code.n layout) plan.parents
    (List.replicate code.d (interpretedCode.checks.map (signedMatrix code.n))).flatten := by
  simpa only [parentWords, List.map_flatten, List.map_replicate] using
    parent_alignment parent_observables

/-- The actual ordered words compose into the already-proved canonical surgery instrument. -/
theorem actual_run_eq_canonical (ρ : SystemSurgeryQuantum.Density code.n) (b : Bool) :
    run code.n layout plan ρ b =
      some (FormalRV.QEC.Semantics.CanonicalSurgery.runRepeatedThenParents
        (List.replicate code.d (interpretedCode.checks.map (signedMatrix code.n))).flatten
        plan.preceding.length (signedMatrix code.n logical) ρ b) :=
  run_eq_canonical code.n layout plan (signedMatrix code.n logical) ρ _ b
    preceding_pairs_agree final_pair_agrees parents_agree

/-- On a state stabilized by the actual code checks, the entire retained-word program has
exactly the signed logical-Y projector branch, including state disturbance and branch weight. -/
theorem run_measures_actual_logical (ρ : SystemSurgeryQuantum.Density code.n) (b : Bool)
    (hstate : ∀ g ∈ interpretedCode.checks,
      signedMatrix code.n g * ρ = ρ ∧ ρ * signedMatrix code.n g = ρ) :
    run code.n layout plan ρ b =
      some (projHalf (signedMatrix code.n logical) b * ρ *
        projHalf (signedMatrix code.n logical) b) := by
  rw [actual_run_eq_canonical]
  rw [checked_code_measurement code SurgerySystemCertificate.source_code_valid
    interpretedCode interpreted_actual_code .y 0 (by decide +kernel)
    logical selected_actual_logical ρ b plan.preceding.length hstate]

#verify_clean actual_plan_read
#verify_clean exact_retained_plan
#verify_clean actual_plan_dimensions
#verify_clean interpreted_actual_code
#verify_clean selected_actual_logical
#verify_clean logical_width
#verify_clean logical_real
#verify_clean pair_observables
#verify_clean parent_observables
#verify_clean preceding_pairs_agree
#verify_clean final_pair_agrees
#verify_clean parents_agree
#verify_clean actual_run_eq_canonical
#verify_clean run_measures_actual_logical

end FormalRV.Examples.CompilerExport.SurgeryRunCertificate
