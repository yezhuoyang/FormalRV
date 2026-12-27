import FormalRV.Compile.CodeBlock.CodeBasisDimension
import FormalRV.Compile.CodeBlock.LogicalEncoderCoverage

/-!
# Encoder completeness from the declared binary rank

This module shows that a stabilized isometric encoder with the declared binary rank fills the whole
codespace (`fills`). The dimension comes from physical Pauli commutation duals, not from an assumed complete
encoder. `exact_complete` derives the full exact-arithmetic completeness checker's conclusion from rank and
isometry, via `right_projector`, `scaled_projector` and `unnormalize`.
-/

namespace FormalRV.Compile.EncoderCompletenessFromRank

open FormalRV.QParamQEC.Syntax CodeInterpretation CodeRankCertificate SignedPauliMatrix
open EncodingCompleteness CodeBasisDimension
open scoped Matrix BigOperators

theorem fills (code : CodeBlock) (hc : checkCode code = true)
    (w : Witness code) (hw : w.Valid) (hr : w.rank + code.k = code.n)
    (e : ExactMatrixEncoder.Certificate (Fin (2 ^ code.n)) (Fin (2 ^ code.k)))
    (hs : ∀ op ∈ code.stabs, signedMatrix code.n (denseOper code.n op) * e.matrix = e.matrix)
    (v : Fin (2 ^ code.n) → ℂ) (hv : Codespace code v) :
    ∃ logical, e.matrix *ᵥ logical = v := by
  let f : (Fin (2 ^ code.k) → ℂ) →ₗ[ℂ] space w :=
    { toFun := fun u ↦ ⟨e.matrix *ᵥ u, by
        intro S hS
        obtain ⟨op, ho, rfl⟩ := List.mem_map.mp hS
        rw [Matrix.mulVec_mulVec, hs op (basis_mem w op ho)]⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        change e.matrix *ᵥ (u + v) = e.matrix *ᵥ u + e.matrix *ᵥ v
        exact Matrix.mulVec_add _ _ _
      map_smul' := by
        intro a u
        apply Subtype.ext
        change e.matrix *ᵥ (a • u) = a • (e.matrix *ᵥ u)
        exact Matrix.mulVec_smul _ _ _ }
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg (fun u : space w ↦ e.matrix.conjTranspose *ᵥ u.val) hab
    simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec,
      e.isometry, Matrix.one_mulVec] using! h
  have hd : Module.finrank ℂ (Fin (2 ^ code.k) → ℂ) = Module.finrank ℂ (space w) := by
    rw [basis_dimension code hc w hw hr]
    simp
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj
  have hb : v ∈ space w := by
    intro S hS
    obtain ⟨op, ho, rfl⟩ := List.mem_map.mp hS
    exact hv op (basis_mem w op ho)
  obtain ⟨u, hu⟩ := hsurj ⟨v, hb⟩
  exact ⟨u, congrArg Subtype.val hu⟩

private theorem right_projector {P : Type*} (n : Nat) (ops : List CodeOper)
    (B : Matrix P (Fin (2 ^ n)) ℂ)
    (hb : ∀ op ∈ ops, B * signedMatrix n (denseOper n op) = B) :
    B * projectorSum n ops = (2 : ℂ) ^ ops.length • B := by
  induction ops with
  | nil => simp [projectorSum]
  | cons op ops ih =>
      have hh := hb op (by simp)
      have ht := ih (fun p hp ↦ hb p (by simp [hp]))
      rw [projectorSum, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one, hh,
        Matrix.add_mul, ht, List.length_cons, pow_succ]
      simp only [mul_smul, two_smul, smul_add]

theorem scaled_projector (code : CodeBlock) (hc : checkCode code = true)
    (w : Witness code) (hw : w.Valid) (hr : w.rank + code.k = code.n)
    (e : ExactMatrixEncoder.Certificate (Fin (2 ^ code.n)) (Fin (2 ^ code.k)))
    (hs : ∀ op ∈ code.stabs, signedMatrix code.n (denseOper code.n op) * e.matrix = e.matrix) :
    (2 : ℂ) ^ code.stabs.length • (e.matrix * e.matrix.conjTranspose) =
      projectorSum code.n code.stabs := by
  have hf : ∀ v, Codespace code v → (e.matrix * e.matrix.conjTranspose) *ᵥ v = v := by
    intro v hv
    obtain ⟨u, rfl⟩ := fills code hc w hw hr e hs v hv
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, e.isometry, Matrix.mul_one]
  have hl : (e.matrix * e.matrix.conjTranspose) * projectorSum code.n code.stabs =
      projectorSum code.n code.stabs := by
    funext i j
    exact congrFun (hf (fun a ↦ projectorSum code.n code.stabs a j) (by
      intro op hop
      funext a
      exact congrFun (congrFun (SignedCodespaceExistence.checked_projector_fixed code hc op hop)
        a) j)) i
  have hright : ∀ op ∈ code.stabs,
      e.matrix.conjTranspose * signedMatrix code.n (denseOper code.n op) =
        e.matrix.conjTranspose := by
    intro op hop
    have h := congrArg Matrix.conjTranspose (hs op hop)
    simpa only [Matrix.conjTranspose_mul,
      signedMatrix_hermitian code.n (denseOper code.n op) (denseOper_real _ _)] using! h
  rw [Matrix.mul_assoc, right_projector _ _ _ hright, Matrix.mul_smul] at hl
  exact hl

theorem unnormalize {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    (e : ExactMatrixEncoder.Certificate P L) :
    (e.witness.normSquared : ℂ) • (e.matrix * e.matrix.conjTranspose) =
      e.witness.amplitudes.map GaussianInt.toComplex *
        (e.witness.amplitudes.map GaussianInt.toComplex).conjTranspose := by
  have hp := (of_decide_eq_true e.accepted).1
  haveI : Nonempty (Fin e.witness.normSquared) := ⟨⟨0, hp⟩⟩
  have hn := EncodingIsometry.normalization_norm (S := Fin e.witness.normSquared)
  simp only [Fintype.card_fin] at hn
  simp only [ExactMatrixEncoder.Witness.matrix, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have he : (e.witness.normSquared : ℂ) *
      (star (EncodingIsometry.normalization (Fin e.witness.normSquared)) *
        EncodingIsometry.normalization (Fin e.witness.normSquared)) = 1 := by
    calc
      _ = star (EncodingIsometry.normalization (Fin e.witness.normSquared)) *
          EncodingIsometry.normalization (Fin e.witness.normSquared) *
            e.witness.normSquared := by ring
      _ = 1 := hn
  rw [he, one_smul]

/-- The full existing exact-arithmetic completeness checker follows from rank and isometry. -/
theorem exact_complete (code : CodeBlock) (hc : checkCode code = true)
    (w : Witness code) (hw : w.Valid) (hr : w.rank + code.k = code.n)
    (e : ExactMatrixEncoder.Certificate (Fin (2 ^ code.n)) (Fin (2 ^ code.k)))
    (hs : ∀ op ∈ code.stabs, ExactCodeEncoder.exactSigned code.n (denseOper code.n op) *
      e.witness.amplitudes = e.witness.amplitudes) :
    ExactMatrixCompleteness.check code e.witness = true := by
  have hsc : ∀ op ∈ code.stabs,
      signedMatrix code.n (denseOper code.n op) * e.matrix = e.matrix := by
    intro op hop
    simpa only [ExactCodeEncoder.exactSigned_correct] using!
      ExactMatrixEncoder.fixed e.witness _ (hs op hop)
  have hp := scaled_projector code hc w hw hr e hsc
  have hu := unnormalize e
  have hscaled : (2 : ℂ) ^ code.stabs.length •
      (e.witness.amplitudes.map GaussianInt.toComplex *
        (e.witness.amplitudes.map GaussianInt.toComplex).conjTranspose) =
      (e.witness.normSquared : ℂ) • projectorSum code.n code.stabs := by
    rw [← hu, smul_comm, hp]
  have he : (2 ^ code.stabs.length : Nat) •
      (e.witness.amplitudes * e.witness.amplitudes.conjTranspose) =
        e.witness.normSquared • exactProjectorSum code.n code.stabs := by
    apply Matrix.map_injective GaussianInt.toComplex_injective
    dsimp only
    change GaussianInt.toComplex.mapMatrix _ = GaussianInt.toComplex.mapMatrix _
    simp only [map_nsmul, RingHom.mapMatrix_apply, Matrix.map_mul, ExecutionEncoding.map_adjoint]
    have hm : (exactProjectorSum code.n code.stabs).map GaussianInt.toComplex =
        projectorSum code.n code.stabs := exactProjectorSum_correct _ _
    rw [hm]
    simpa only [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat] using! hscaled
  apply decide_eq_true
  intro j i
  simpa only [FastEncodingCompleteness.values_projector, Matrix.mulVec_single_one,
    Matrix.col_apply, Pi.smul_apply] using! congrFun (congrFun he i) j

#verify_clean fills
#verify_clean scaled_projector
#verify_clean unnormalize
#verify_clean exact_complete

end FormalRV.Compile.EncoderCompletenessFromRank
