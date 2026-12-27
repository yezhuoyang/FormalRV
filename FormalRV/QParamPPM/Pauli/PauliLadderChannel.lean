import FormalRV.QParamPPM.Pauli.PauliLadderConjugation
import FormalRV.QParamPPM.MeasureResetCore

/-!
# Recorded parity measurement for an arbitrary-length ladder

The command models below contain only the existing `BaseCom` constructors. The channel theorem
is derived from their `c_eval`, the actual forward/reverse ladder matrices, and the existing
measurement-into-record semantics. It is valid on arbitrary full-register input matrices.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.PauliLadderChannel

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.LadderConjugation
open FormalRV.QParamPPM.PauliLadderConjugation
open FormalRV.QParamPPM.MeasureResetCore
open Matrix

local notation "conjBy" => (fun {dim : Nat} (P : Square dim) (ρ : DensityMat dim) ↦ P * ρ * Pᴴ)

/-- The exact CNOT sequence emitted by a traversal of the factor list. -/
noncomputable def ladderCom (dim M : Nat) (qs : List Nat) : BaseCom dim :=
  qs.foldl (fun acc q ↦ Com.useq acc (Com.embedU (BaseUCom.CNOT q M))) Com.cskip

/-- The measurement-and-uncompute part of `measPCircAtWire`, with data-basis changes external. -/
noncomputable def recordedParityCom (dim M r : Nat) (qs : List Nat) : BaseCom dim :=
  Com.useq (ladderCom dim M qs)
    (Com.useq (Com.meas M (Com.embedU (BaseUCom.X r)) Com.cskip)
      (ladderCom dim M qs.reverse))

private theorem conj_mul (dim : Nat) (A B ρ : DensityMat dim) :
    A * (B * ρ * Bᴴ) * Aᴴ = (A * B) * ρ * (A * B)ᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem conj_add (dim : Nat) (A σ τ : DensityMat dim) :
    A * (σ + τ) * Aᴴ = A * σ * Aᴴ + A * τ * Aᴴ := by
  simp only [Matrix.mul_add, Matrix.add_mul]

private theorem ladder_eval_aux (dim M : Nat) (qs : List Nat) :
    ∀ (acc : BaseCom dim) (A : DensityMat dim),
      (∀ ρ, c_eval acc ρ = conjBy A ρ) → ∀ ρ,
      c_eval (qs.foldl (fun acc q ↦ Com.useq acc (Com.embedU (BaseUCom.CNOT q M))) acc) ρ =
        conjBy (ladder dim M qs * A) ρ := by
  induction qs with
  | nil => intro acc A h ρ; simpa using! h ρ
  | cons q qs ih =>
    intro acc A h ρ
    simp only [List.foldl_cons]
    rw [ih _ (ueval_cnot dim q M * A) (fun σ ↦ by
      rw [c_eval_useq, h]
      change conjBy (ueval_cnot dim q M) (conjBy A σ) = _
      exact conj_mul dim _ _ σ)]
    simp only [ladder_cons, Matrix.mul_assoc]

/-- The command's `c_eval` is conjugation by the same forward ladder proved above. -/
theorem ladder_eval (dim M : Nat) (qs : List Nat) (ρ : DensityMat dim) :
    c_eval (ladderCom dim M qs) ρ = conjBy (ladder dim M qs) ρ := by
  have h := ladder_eval_aux dim M qs Com.cskip 1
    (fun σ ↦ by simp [c_eval]) ρ
  simpa [ladderCom] using! h

/-- Reverse traversal denotes the already-proved unladder, including the empty-list case. -/
theorem ladder_reverse (dim M : Nat) (qs : List Nat) :
    ladder dim M qs.reverse = unladder dim M qs := by
  simp [ladder, unladder]

/-- Fresh record operations commute through every rung of the uncomputation. -/
theorem unladder_comm_record (dim M r : Nat) (qs : List Nat)
    (hr : r ∉ qs) (hrM : r ≠ M) :
    unladder dim M qs * pad_u dim r σx = pad_u dim r σx * unladder dim M qs := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hrest : r ≠ q ∧ r ∉ qs := by simpa only [List.mem_cons, not_or] using! hr
    have hrq := hrest.1
    have hrt := hrest.2
    have hc : pad_u dim r σx * ueval_cnot dim q M =
        ueval_cnot dim q M * pad_u dim r σx :=
      pad_u_pad_ctrl_disjoint_comm dim r q M σx σx hrq hrM
    rw [unladder_cons, Matrix.mul_assoc, ih hrt, ← Matrix.mul_assoc, ← hc,
      Matrix.mul_assoc]

/-- Both measurement outcomes are recorded correctly for an arbitrary-length parity ladder.
Freshness of the record is spatial here; its initially-zero value is a separate SSA premise. -/
theorem recorded_parity_channel (dim M r : Nat) (qs : List Nat) (hM : M < dim)
    (hqs : qs.Nodup) (hq : ∀ q ∈ qs, q < dim ∧ q ≠ M)
    (hr : r ∉ qs) (hrM : r ≠ M) (ρ : DensityMat dim) :
    c_eval (recordedParityCom dim M r qs) ρ =
      conjBy (pad_u dim r σx)
        (conjBy ((2 : ℂ)⁻¹ •
          (1 + signOf true • (parity dim qs * pad_u dim M σz))) ρ) +
      conjBy ((2 : ℂ)⁻¹ •
        (1 + signOf false • (parity dim qs * pad_u dim M σz))) ρ := by
  simp only [recordedParityCom, c_eval_useq, ladder_eval, ladder_reverse]
  have hrec : ∀ σ : DensityMat dim,
      c_eval (Com.meas M (Com.embedU (BaseUCom.X r)) Com.cskip) σ =
        conjBy (pad_u dim r σx) (conjBy (BaseUCom.proj M dim true) σ) +
          conjBy (BaseUCom.proj M dim false) σ := by
    intro σ
    rw [c_eval_meas_X]
    simp only [padX_conjTranspose, BaseUCom.proj_conjTranspose]
  rw [hrec]
  dsimp
  rw [conj_add]
  simp only [conj_mul]
  have hmove : ∀ T : Square dim,
      unladder dim M qs * (pad_u dim r σx * T) =
        pad_u dim r σx * (unladder dim M qs * T) := by
    intro T
    rw [← Matrix.mul_assoc, unladder_comm_record dim M r qs hr hrM, Matrix.mul_assoc]
  have hp := fun b ↦ ladder_conj_proj dim M qs hM hqs hq b
  simp only [Matrix.mul_assoc] at hp
  simp only [hmove, hp, Matrix.mul_assoc]

#verify_clean FormalRV.QParamPPM.PauliLadderChannel.ladder_eval
#verify_clean FormalRV.QParamPPM.PauliLadderChannel.unladder_comm_record
#verify_clean FormalRV.QParamPPM.PauliLadderChannel.recorded_parity_channel

end FormalRV.QParamPPM.PauliLadderChannel
