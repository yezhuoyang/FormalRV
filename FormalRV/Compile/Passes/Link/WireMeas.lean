import FormalRV.Compile.Passes.Link.WireAlgebra
import FormalRV.PauliRotation.Compiler.ToPPM.TBlock

/-!
# Record flips and measurements through a wiring

* `view_flip_dead`: a flip of a wire the wiring does not carry is not seen.  The channel
  semantics writes a measurement outcome as such a flip.
* `lifts_halfProj`: the outcome projector of a Pauli product on carried wires is the outcome
  projector of the logical product.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PKind PFactor PauliProduct)
open FormalRV.QParamPPM.CczTeleport
  (rv rv_mul rv_one rv_add rv_smul rv_conjTranspose rv_rv rv_wireOp)
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisConjugation (paulis)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.Compile.Passes.WireView
open FormalRV.Compile.Passes.Fusion (sum_dead_free)
open FormalRV.Compile.CanonicalSourceExecution (Word product)

variable {dim lw : Nat}

/-! ## Wires the wiring does not carry -/

/-- An operator on a wire the wiring does not carry moves to the other side of the state. -/
theorem view_wireOp_dead (ω : Wiring lw dim) {e : Fin dim} (he : ω.src e = none)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    ω.view (wireOp dim e U * R) = ω.view (R * wireOp dim e U) := by
  ext i j
  simp only [Wiring.view]
  split
  · rw [sum_dead_free ω he, sum_dead_free ω he]
    simp only [Matrix.mul_apply, sum_wireOp_left, sum_wireOp_right, ← ω.lift_update_dead he,
      Function.update_self, Function.update_idem]
    simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  · rfl

/-- **A flip of a wire the wiring does not carry is not seen.** -/
theorem view_flip_dead (ω : Wiring lw dim) {e : Fin dim} (he : ω.src e = none)
    (τ : DensityMat dim) :
    ω.view (rv dim (conjBy (pad_u dim e σx) τ)) = ω.view (rv dim τ) := by
  have hrv : rv dim (pad_u dim e σx) = wireOp dim e σx := by rw [← rv_wireOp, rv_rv]
  have hx : (wireOp dim e σx)ᴴ * wireOp dim e σx = 1 := by
    rw [wireOp_conjTranspose, FormalRV.Compile.Passes.Fusion.wireOp_mul_same,
      show σxᴴ * σx = (1 : Matrix (Fin 2) (Fin 2) ℂ) by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [σx, Matrix.mul_apply, Matrix.conjTranspose_apply],
      FormalRV.Compile.Passes.Fusion.wireOp_one]
  rw [rv_conjBy, hrv, Matrix.mul_assoc, view_wireOp_dead ω he, Matrix.mul_assoc, hx, Matrix.mul_one]

/-! ## Outcome projectors -/

theorem lifts_halfProj (ω : Wiring lw dim) {P : PauliProduct} {words : List Word}
    (hd : (P.map PFactor.qubit).Nodup) (hw : ∀ f ∈ P, f.qubit < dim)
    (h : ω.WordsRel (groundWords P) words) (b : Bool) :
    ω.Lifts (rv dim (halfProj dim (FormalRV.QParamPPM.LadderConjugation.signOf b) (paulis dim P)))
      (projHalf (product lw words) b) := by
  rw [halfProj, rv_smul, rv_add, rv_one, rv_smul, rv_paulis P hd hw, projHalf,
    show (1 / 2 : ℂ) = 2⁻¹ by norm_num]
  exact ω.lifts_smul _ (ω.lifts_add ω.lifts_one (ω.lifts_smul _ (ω.lifts_product h)))

theorem offWire_projHalf (ω : Wiring lw dim) {words2 words : List Word}
    (h : ω.WordsRel words2 words) (b : Bool) (w : Fin lw) (hw : ¬ ω.Live w) :
    OffWire lw w (projHalf (product lw words) b) :=
  OffWire.smul _ (OffWire.one.add (OffWire.smul _ (ω.offWire_product h w hw)))

#verify_clean view_flip_dead
#verify_clean lifts_halfProj

end FormalRV.Compile.Passes.Link
