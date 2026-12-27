import FormalRV.Compile.Code.ExactCodeEncoder

/-!
# Complete, rather than merely invariant, code encoders

An additional finite exact-arithmetic check equates the scaled orbit Gram matrix with the
ordered product of all declared `(I + stabilizer)` factors. Soundness proves that the range
of the accepted encoder is exactly the full common +1 eigenspace. No dimension equality,
commutation lemma, or codespace-surjectivity claim is assumed by this receipt.
-/

namespace FormalRV.Compile.EncodingCompleteness

open FormalRV.Framework.PauliSem
open FormalRV.QParamQEC.Syntax
open CodeInterpretation SignedPauliMatrix EncodingIsometry ExactCodeEncoder
open scoped Matrix BigOperators

local notation "GI" => GaussianInt

def exactProjectorSum (n : Nat) : List CodeOper → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) GI
  | [] => 1
  | op :: ops => (1 + exactSigned n (denseOper n op)) * exactProjectorSum n ops

noncomputable def projectorSum (n : Nat) : List CodeOper → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | [] => 1
  | op :: ops => (1 + signedMatrix n (denseOper n op)) * projectorSum n ops

theorem exactProjectorSum_correct (n : Nat) (ops : List CodeOper) :
    GaussianInt.toComplex.mapMatrix (exactProjectorSum n ops) = projectorSum n ops := by
  induction ops with
  | nil => simp [exactProjectorSum, projectorSum]
  | cons op ops ih =>
      simp only [exactProjectorSum, projectorSum, map_mul, map_add, map_one, ih]
      rw [RingHom.mapMatrix_apply, exactSigned_correct]

theorem projectorSum_fixed (n : Nat) (ops : List CodeOper) (v : Fin (2 ^ n) → ℂ)
    (hv : ∀ op ∈ ops, signedMatrix n (denseOper n op) *ᵥ v = v) :
    projectorSum n ops *ᵥ v = (2 : ℂ) ^ ops.length • v := by
  induction ops with
  | nil => simp [projectorSum]
  | cons op ops ih =>
      have hhead := hv op (by simp)
      have htail := ih (fun g hg ↦ hv g (by simp [hg]))
      simp only [projectorSum, ← Matrix.mulVec_mulVec, htail, Matrix.mulVec_smul,
        Matrix.add_mulVec, Matrix.one_mulVec, hhead, List.length_cons, pow_succ,
        mul_smul, two_smul]

private theorem orbitSum_real {S L P : Type*} [Fintype S] [DecidableEq P]
    (address : S × L → P) : (orbitSum address).conjTranspose = (orbitSum address).transpose := by
  ext l p
  simp [orbitSum, slice, Matrix.conjTranspose_apply, Matrix.sum_apply]

theorem exactOrbit_gram_correct {S L P : Type*} [Fintype S] [Fintype L] [Fintype P]
    [DecidableEq S] [DecidableEq L] [DecidableEq P] (address : S × L → P) :
    GaussianInt.toComplex.mapMatrix (exactOrbit address * (exactOrbit address).transpose) =
      orbitSum address * (orbitSum address).conjTranspose := by
  have ht : ((exactOrbit address).transpose).map GaussianInt.toComplex =
      (orbitSum address).transpose := congrArg Matrix.transpose (exactOrbit_correct address)
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, exactOrbit_correct, ht, orbitSum_real]

variable {code : CodeBlock}

/-- Integer scaling avoids division or square roots in the executable checker. -/
def check (e : ExactCodeEncoder.Certificate code) : Bool :=
  decide ((2 ^ code.stabs.length : Nat) •
    (exactOrbit e.witness.address * (exactOrbit e.witness.address).transpose) =
      e.witness.orbitCount • exactProjectorSum code.n code.stabs)

structure Certificate (code : CodeBlock) where
  encoder : ExactCodeEncoder.Certificate code
  accepted : check encoder = true

theorem Certificate.scaled_projector (c : Certificate code) :
    (2 : ℂ) ^ code.stabs.length • (c.encoder.matrix * c.encoder.matrix.conjTranspose) =
      projectorSum code.n code.stabs := by
  haveI : Nonempty (Fin c.encoder.witness.orbitCount) := ⟨⟨0, c.encoder.valid.1⟩⟩
  have hexact := of_decide_eq_true c.accepted
  have hc := congrArg GaussianInt.toComplex.mapMatrix hexact
  simp only [map_nsmul, exactOrbit_gram_correct, exactProjectorSum_correct] at hc
  have hc' : (((2 ^ code.stabs.length : Nat) : ℂ)) •
      (orbitSum c.encoder.witness.address * (orbitSum c.encoder.witness.address).conjTranspose) =
      (c.encoder.witness.orbitCount : ℂ) • projectorSum code.n code.stabs := by
    simpa only [Nat.cast_smul_eq_nsmul] using! hc
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hc'
  let a := normalization (Fin c.encoder.witness.orbitCount)
  calc
    _ = (a * star a) • ((2 : ℂ) ^ code.stabs.length •
        (orbitSum c.encoder.witness.address * (orbitSum c.encoder.witness.address).conjTranspose)) := by
      simp only [ExactCodeEncoder.Certificate.matrix, EncodingIsometry.encoder, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      dsimp [a]
      ring
    _ = (a * star a) • ((c.encoder.witness.orbitCount : ℂ) •
        projectorSum code.n code.stabs) := congrArg ((a * star a) • ·) hc'
    _ = _ := by
      rw [smul_smul, mul_comm a (star a)]
      have hn := normalization_norm (S := Fin c.encoder.witness.orbitCount)
      simp only [Fintype.card_fin] at hn
      rw [hn, one_smul]

def Codespace (code : CodeBlock) (v : Fin (2 ^ code.n) → ℂ) : Prop :=
  ∀ op ∈ code.stabs, signedMatrix code.n (denseOper code.n op) *ᵥ v = v

theorem Certificate.projector_fixed (c : Certificate code) (v : Fin (2 ^ code.n) → ℂ)
    (hv : Codespace code v) : (c.encoder.matrix * c.encoder.matrix.conjTranspose) *ᵥ v = v := by
  have h := congrArg (fun M ↦ M *ᵥ v) c.scaled_projector
  dsimp only at h
  rw [Matrix.smul_mulVec, projectorSum_fixed code.n code.stabs v hv] at h
  funext i
  apply mul_left_cancel₀ (pow_ne_zero code.stabs.length (by norm_num : (2 : ℂ) ≠ 0))
  exact congrFun h i

/-- Every vector satisfying every declared stabilizer is encoded from a logical vector. -/
theorem Certificate.range_iff (c : Certificate code) (v : Fin (2 ^ code.n) → ℂ) :
    (∃ logical, c.encoder.matrix *ᵥ logical = v) ↔ Codespace code v := by
  constructor
  · rintro ⟨logical, rfl⟩ op hop
    rw [Matrix.mulVec_mulVec, c.encoder.stabilizer op hop]
  · intro hv
    refine ⟨c.encoder.matrix.conjTranspose *ᵥ v, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact c.projector_fixed v hv

#verify_clean exactProjectorSum_correct
#verify_clean projectorSum_fixed
#verify_clean exactOrbit_gram_correct
#verify_clean Certificate.scaled_projector
#verify_clean Certificate.projector_fixed
#verify_clean Certificate.range_iff

end FormalRV.Compile.EncodingCompleteness
