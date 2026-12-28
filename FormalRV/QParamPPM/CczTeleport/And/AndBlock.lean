import FormalRV.QParamPPM.CczTeleport.And.AndBody
import FormalRV.QParamPPM.CczTeleport.Block2
import FormalRV.QParamPPM.CczTeleport.HConj

/-!
# The AND cell's fix-up: a `CNOT` block as a capsule

A command related by `H` on the target to the joint-first `CZ` block of three quarter gadgets
(`czBlock2`; the allocated `CNOT` block is, `Descent.Passes.hrel_cnot`) is, on a state clean on
the gadgets' records and the parity wire, `CNOT` from the control into the target followed by
the three gadgets' junk (`cnot_block_channel`).  This is the capsule `AndBlocks` asks of each
fix-up of the AND cell.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamPPM.PauliBasisConjugation

variable {dim : Nat}

/-- **A `CNOT` block is `CNOT`, then junk.** -/
theorem cnot_block_channel {t : Nat} (ht : t < dim)
    (M u A₁ rr₁ p₁ q₁ A₂ rr₂ p₂ q₂ A₃ rr₃ p₃ q₃ : Nat) (Fu Fv Fuv : BaseCom dim) {B : BaseCom dim}
    (hrel : HRel t B (czBlock2 dim M u t A₁ rr₁ p₁ q₁ A₂ rr₂ p₂ q₂ A₃ rr₃ p₃ q₃ Fu Fv Fuv))
    (hu : u < dim) (hut : u ≠ t)
    (h₁ : Resources dim A₁ M rr₁ p₁ q₁) (h₂ : Resources dim A₂ M rr₂ p₂ q₂)
    (h₃ : Resources dim A₃ M rr₃ p₃ q₃)
    (hsep : ∀ w ∈ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M], w ≠ u ∧ w ≠ t)
    (hf₂ : ∀ w ∈ [M, rr₂, p₂, q₂, rr₃, p₃, q₃], w ∉ [A₁, rr₁, p₁, q₁])
    (hf₃ : ∀ w ∈ [M, rr₃, p₃, q₃], w ∉ [A₂, rr₂, p₂, q₂])
    (hFu : ∀ ρ, c_eval Fu ρ = conjBy (paulis dim [⟨u, .z⟩]) ρ)
    (hFv : ∀ ρ, c_eval Fv ρ = conjBy (paulis dim [⟨t, .z⟩]) ρ)
    (hFuv : ∀ ρ, c_eval Fuv ρ = conjBy (paulis dim [⟨u, .z⟩, ⟨t, .z⟩]) ρ)
    (σ : DensityMat dim) (hσ : CleanOn dim [M, rr₁, p₁, q₁, rr₂, p₂, q₂, rr₃, p₃, q₃] σ) :
    c_eval B σ =
      qrJunk dim A₃ rr₃ p₃ q₃ (qrJunk dim A₂ rr₂ p₂ q₂ (qrJunk dim A₁ rr₁ p₁ q₁
        (conjBy (cnotP u t) σ))) := by
  have cH : ∀ w ∈ [A₁, rr₁, p₁, q₁, A₂, rr₂, p₂, q₂, A₃, rr₃, p₃, q₃, M],
      CommutesAt (hP dim t) w := fun w hw ↦ pad_commutesAt (Ne.symm (hsep w hw).2) _
  have hσ' : CleanOn dim [M, rr₁, p₁, q₁, rr₂, p₂, q₂, rr₃, p₃, q₃] (conjBy (hP dim t) σ) :=
    fun w hw ↦ suppAt_conjBy _ ((cH w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h | h | h | h | h | h | h | h | h <;> simp [h])).proj false) (hσ w hw)
  rw [hrel σ, czBlock2_channel M u t A₁ rr₁ p₁ q₁ A₂ rr₂ p₂ q₂ A₃ rr₃ p₃ q₃ hu ht hut h₁ h₂ h₃
    hsep hf₂ hf₃ Fu Fv Fuv hFu hFv hFuv _ hσ',
    (localJ_qrJunk A₃ rr₃ p₃ q₃).conj (fun w hw ↦ cH w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h | h | h <;> simp [h])),
    (localJ_qrJunk A₂ rr₂ p₂ q₂).conj (fun w hw ↦ cH w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h | h | h <;> simp [h])),
    (localJ_qrJunk A₁ rr₁ p₁ q₁).conj (fun w hw ↦ cH w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h | h | h <;> simp [h])),
    ← conjBy_mul, ← conjBy_mul, cnotP, Matrix.mul_assoc]

#verify_clean cnot_block_channel

end FormalRV.QParamPPM.CczTeleport
