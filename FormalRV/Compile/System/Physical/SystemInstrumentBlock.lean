import FormalRV.Compile.System.Physical.SystemPhysicalKraus
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentJoint

/-! Coherent spectator blocks commute with actual unitary, Kraus and measurement steps.
Public measurements retain both ordered outcomes and unchanged unrelated records. -/
namespace FormalRV.Compile.SystemInstrumentBlock

set_option autoImplicit false

open Matrix FormalRV.PauliRotation FormalRV.QParamPPM.Instrument FormalRV.QParamSpecSys
open SystemInstrumentTransport SystemInstrumentQuantum SystemChannelFrame
open FormalRV.QEC.Semantics.Instr ObservedPreparationExecution
open scoped Kronecker

variable {S P : Type*} [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P]

theorem blocks_joint (ρ σ : Matrix (S × P) (S × P) ℂ)
    (same : ∀ p : S × S, block ρ p.1 p.2 = block σ p.1 p.2) : ρ = σ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  exact congrFun (congrFun (same (a, b)) i) j

theorem block_tensor (A : Matrix S S ℂ) (B : Matrix P P ℂ) (a b : S) :
    block (A ⊗ₖ B) a b = A a b • B := rfl

theorem block_zero (a b : S) : block (0 : Matrix (S × P) (S × P) ℂ) a b = 0 := rfl

theorem trace_block (ρ : Matrix (S × P) (S × P) ℂ) (a b : S) :
    trace (block ρ a b) = PreparationExecution.partialTrace ρ a b := rfl

theorem sandwich (A B : Matrix P P ℂ) (ρ : Matrix (S × P) (S × P) ℂ) :
    (1 ⊗ₖ A) * ρ * (1 ⊗ₖ B) = lift (fun σ ↦ A * σ * B) ρ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [lift, block, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem projector (P : Matrix P P ℂ) (bit : Bool) :
    projHalf ((1 : Matrix S S ℂ) ⊗ₖ P) bit = 1 ⊗ₖ projHalf P bit := by
  simp only [projHalf_norm, Matrix.kronecker_add, Matrix.kronecker_smul,
    Matrix.one_kronecker_one]

theorem unitary_block (U : Matrix P P ℂ) (a b : S) :
    Transports (fun ρ ↦ block ρ a b) (unitary ((1 : Matrix S S ℂ) ⊗ₖ U)) (unitary U) := by
  exact channel_map (fun ρ ↦ block ρ a b)
    (fun ρ ↦ ((1 : Matrix S S ℂ) ⊗ₖ U) * ρ * (1 ⊗ₖ U)ᴴ)
    (fun ρ ↦ U * ρ * Uᴴ) (by
      intro ρ
      dsimp only
      rw [SystemChannelFrame.conjugation]
      rfl)

theorem kraus_block (K : Kraus P P) (a b : S) :
    Transports (fun ρ ↦ block ρ a b) (channel (frame K).run) (channel K.run) := by
  apply channel_map
  intro ρ
  rw [frame_run]
  rfl

theorem measurement_block (observable : Matrix P P ℂ) (a b : S)
    (reg : FormalRV.QParamPPM.CReg) (index : Nat) :
    Transports (fun ρ ↦ block ρ a b)
      (measure ((1 : Matrix S S ℂ) ⊗ₖ observable) reg index) (measure observable reg index) := by
  intro state
  simp only [SystemInstrumentQuantum.measure, resultMap, List.map_map]
  congr 1
  apply List.map_congr_left
  intro bit _
  dsimp only [Function.comp_apply, stateMap, measuredState, State.write]
  congr 1
  rw [projector, sandwich]
  rfl

theorem results_joint [Nonempty S]
    (x y : Result (Matrix (S × P) (S × P) ℂ))
    (same : ∀ a b, resultMap (fun ρ ↦ block ρ a b) x =
      resultMap (fun ρ ↦ block ρ a b) y) : x = y :=
  SystemInstrumentJoint.result_ext (fun p : S × S ↦ fun ρ ↦ block ρ p.1 p.2)
    blocks_joint x y (fun p ↦ same p.1 p.2)

#verify_clean blocks_joint
#verify_clean block_tensor
#verify_clean block_zero
#verify_clean trace_block
#verify_clean sandwich
#verify_clean projector
#verify_clean unitary_block
#verify_clean kraus_block
#verify_clean measurement_block
#verify_clean results_joint

end FormalRV.Compile.SystemInstrumentBlock
