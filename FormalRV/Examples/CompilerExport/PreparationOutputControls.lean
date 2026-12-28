import FormalRV.Compile.Preparation.PreparationOutput
import FormalRV.Examples.CompilerExport.PreparationRebindControls

/-!
The actual repeat-preparation fixture binds ancilla zero to a new block. The final output
receipt observes that newest block; retaining the earlier block is refused by an exact Z
equation. The check covers all modeled outputs without relying on a later measurement.
-/

namespace FormalRV.Examples.CompilerExport.PreparationOutputControls

open FormalRV.Compile
open FormalRV.CompilerArtifactTests.PreparationRebindControls
open PreparationOutput ObservedPreparationExecution
open FormalRV.PPM.Prog (PKind)
open scoped Matrix

local notation "GI" => GaussianInt

def latest : Port := ("LogicalAncilla", 1, 0)

def lowSelector (old : Fin 2) : Matrix (Fin 2) (Fin 4) GI :=
  fun i j ↦ if j = finProdFinEquiv (old, i) then 1 else 0

def highSelector (old : Fin 2) : Matrix (Fin 2) (Fin 4) GI :=
  fun i j ↦ if j = finProdFinEquiv (i, old) then 1 else 0

theorem lowSelector_correct (old : Fin 2) :
    (lowSelector old).map GaussianInt.toComplex = obsSecond.operator old := by
  ext i j
  simp only [lowSelector, Matrix.map_apply]
  split <;> simp

theorem highSelector_correct (old : Fin 2) :
    (highSelector old).map GaussianInt.toComplex = obsFirst.operator old := by
  ext i j
  simp only [highSelector, Matrix.map_apply]
  split <;> simp

theorem newest_port : resolve code 0 afterY.ports 0 = some latest := by decide +kernel

theorem addresses_checked : check code 2 1 0 place inventory afterY.ports = true := by
  decide +kernel

theorem missing_newest_block_refused :
    check code 2 1 0 place [("LogicalAncilla", 0, 0, .z)] afterY.ports = false := by decide +kernel

theorem unbound_output_refused : check code 2 1 0 place inventory before.ports = false := by
  decide +kernel

theorem too_many_outputs_refused : check code 2 2 0 place inventory afterY.ports = false := by
  decide +kernel

theorem exact_latest_action (kind : PKind) (hk : kind = .x ∨ kind = .z) (old : Fin 2) :
    lowSelector old * ExecutionEncoding.exactFactor code 2 place (factor latest kind) =
        ExactCodeEncoder.exactSigned 1 (ExactCodeEncoder.logicalWord 1 kind 0) * lowSelector old ∧
      ExecutionEncoding.exactFactor code 2 place (factor latest kind) *
      (lowSelector old).conjTranspose = (lowSelector old).conjTranspose *
          ExactCodeEncoder.exactSigned 1 (ExactCodeEncoder.logicalWord 1 kind 0) := by
  rcases hk with rfl | rfl <;> fin_cases old <;> decide +kernel

theorem latest_action (kind : PKind) (hk : kind = .x ∨ kind = .z) (old : Fin 2) :
    obsSecond.operator old * physical code 2 place latest kind =
        canonical 1 0 kind * obsSecond.operator old ∧
      physical code 2 place latest kind * (obsSecond.operator old).conjTranspose =
        (obsSecond.operator old).conjTranspose * canonical 1 0 kind := by
  obtain ⟨hl, hr⟩ := exact_latest_action kind hk old
  have hp : (ExecutionEncoding.exactFactor code 2 place (factor latest kind)).map
      GaussianInt.toComplex = physical code 2 place latest kind :=
    ExecutionEncoding.exactFactor_correct code 2 place (factor latest kind)
  have hc : (ExactCodeEncoder.exactSigned 1 (ExactCodeEncoder.logicalWord 1 kind 0)).map
      GaussianInt.toComplex = canonical 1 0 kind :=
    ExactCodeEncoder.exactSigned_correct 1 (ExactCodeEncoder.logicalWord 1 kind 0)
  constructor
  · have h := congrArg (Matrix.map · GaussianInt.toComplex) hl
    beta_reduce at h
    rw [Matrix.map_mul, Matrix.map_mul] at h
    rw [lowSelector_correct old, hp, hc] at h
    exact h
  · have h := congrArg (Matrix.map · GaussianInt.toComplex) hr
    beta_reduce at h
    rw [Matrix.map_mul, Matrix.map_mul, ExecutionEncoding.map_adjoint] at h
    rw [lowSelector_correct old, hp, hc] at h
    exact h

noncomputable def outputReceipt :
    Certificate code 2 1 0 place inventory afterY.ports obsSecond where
  accepted := addresses_checked
  action wire port hp kind hk old := by
    fin_cases wire
    have he : port = latest := Option.some.inj (hp.symm.trans newest_port)
    subst port
    exact latest_action kind hk old

/-- One nonzero entry detects observing the stale block instead of the newest binding. -/
theorem stale_z_disagrees :
    obsFirst.operator 0 * physical code 2 place latest .z ≠
      canonical 1 0 .z * obsFirst.operator 0 := by
  have hl : (highSelector 0 * ExecutionEncoding.exactFactor code 2 place (factor latest .z)) 1 2 =
    1 :=
    by decide +kernel
  have hr : (ExactCodeEncoder.exactSigned 1 (ExactCodeEncoder.logicalWord 1 .z 0) * highSelector 0)
    1 2 = -1 :=
    by decide +kernel
  intro h
  have he := congrFun (congrFun h (1 : Fin 2)) (2 : Fin 4)
  have hmapL := congrArg GaussianInt.toComplex hl
  have hmapR := congrArg GaussianInt.toComplex hr
  have hleft : (obsFirst.operator 0 * physical code 2 place latest .z) 1 2 = 1 := by
    change ((highSelector 0 * ExecutionEncoding.exactFactor code 2 place (factor latest .z)).map
      GaussianInt.toComplex) 1 2 = GaussianInt.toComplex 1 at hmapL
    rw [Matrix.map_mul, highSelector_correct,
      ExecutionEncoding.exactFactor_correct, map_one] at hmapL
    exact hmapL
  have hright : (canonical 1 0 .z * obsFirst.operator 0) 1 2 = -1 := by
    change ((ExactCodeEncoder.exactSigned 1 (ExactCodeEncoder.logicalWord 1 .z 0) *
      highSelector 0).map GaussianInt.toComplex) 1 2 = GaussianInt.toComplex (-1) at hmapR
    rw [Matrix.map_mul, highSelector_correct,
      ExactCodeEncoder.exactSigned_correct, map_neg, map_one] at hmapR
    exact hmapR
  rw [hleft, hright] at he
  norm_num at he

theorem stale_observation_refused :
    ¬ Nonempty (Certificate code 2 1 0 place inventory afterY.ports obsFirst) := by
  rintro ⟨c⟩
  exact stale_z_disagrees (c.action 0 latest newest_port .z (Or.inr rfl) 0).1

theorem final_z_measurement (ρ : AddressedPauliMatrix.Density 2) (outcome : Bool) :
    obsSecond.run (FormalRV.PauliRotation.projHalf (physical code 2 place latest .z) outcome * ρ *
      FormalRV.PauliRotation.projHalf (physical code 2 place latest .z) outcome) =
      FormalRV.PauliRotation.projHalf (canonical 1 0 .z) outcome * obsSecond.run ρ *
        FormalRV.PauliRotation.projHalf (canonical 1 0 .z) outcome :=
  outputReceipt.measurement 0 latest newest_port .z (Or.inr rfl) ρ outcome

#verify_clean lowSelector_correct
#verify_clean highSelector_correct
#verify_clean newest_port
#verify_clean addresses_checked
#verify_clean missing_newest_block_refused
#verify_clean unbound_output_refused
#verify_clean too_many_outputs_refused
#verify_clean exact_latest_action
#verify_clean latest_action
#verify_clean outputReceipt
#verify_clean stale_z_disagrees
#verify_clean stale_observation_refused
#verify_clean final_z_measurement

end FormalRV.Examples.CompilerExport.PreparationOutputControls
