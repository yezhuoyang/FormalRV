import FormalRV.Compile.Code.SignedPauliMatrix

/-!
# Encoders from disjoint computational-basis orbits

This module constructs an encoder from disjoint finite computational-basis orbits: the matrix `encoder` is an
equal superposition over each orbit (`orbitSum`, `normalization`), and injectivity of the classical address
map proves its isometry (`encoder_isometry`). No isometry or quantum channel equality is an input to that
construction. The transport lemmas (`conjugation_transport`, `projector_intertwines`,
`measurement_transport`, `measurement_transport_bilateral`, `encoded_fixed`, `trace_encode`) retain the
explicit operator-intertwining obligations required by a concrete code.
-/

namespace FormalRV.Compile.EncodingIsometry

open Matrix Complex
open scoped BigOperators

variable {S L P : Type*} [Fintype S] [Fintype L] [Fintype P]
  [DecidableEq S] [DecidableEq L] [DecidableEq P]

/-- One computational-basis representative from each logical orbit. -/
def slice (address : S × L → P) (s : S) : Matrix P L ℂ :=
  fun p l ↦ if p = address (s, l) then 1 else 0

omit [Fintype S] [Fintype L] in
/-- Distinct orbit coordinates produce orthogonal basis representatives. -/
theorem slice_orthogonal (address : S × L → P) (hinj : Function.Injective address)
    (s t : S) :
    (slice address s).conjTranspose * slice address t = if s = t then 1 else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, slice, apply_ite]
  rw [Finset.sum_eq_single (address (s, i))]
  · simp only [ite_true]
    by_cases hst : s = t <;> by_cases hij : i = j <;>
      simp [hinj.eq_iff, hst, hij, Matrix.one_apply]
  · intro p _ hp
    simp [hp]
  · simp

/-- The unnormalized encoder has exactly one orthogonal contribution per orbit coordinate. -/
noncomputable def orbitSum (address : S × L → P) : Matrix P L ℂ := ∑ s, slice address s

omit [Fintype L] in
theorem orbitSum_norm (address : S × L → P) (hinj : Function.Injective address) :
    (orbitSum address).conjTranspose * orbitSum address =
      (Fintype.card S : ℂ) • (1 : Matrix L L ℂ) := by
  simp only [orbitSum, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
    slice_orthogonal address hinj]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ]
  exact (Nat.cast_smul_eq_nsmul ℂ (Fintype.card S) (1 : Matrix L L ℂ)).symm

/-- Normalize by the number of computational-basis representatives, not the code's distance. -/
noncomputable def normalization (S : Type*) [Fintype S] : ℂ :=
  ((Real.sqrt (Fintype.card S))⁻¹ : ℝ)

omit [DecidableEq S] in
theorem normalization_norm [Nonempty S] :
    star (normalization S) * normalization S * (Fintype.card S : ℂ) = 1 := by
  have hc : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hn : Real.sqrt (Fintype.card S) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hs := Real.sq_sqrt (le_of_lt hc)
  simp only [normalization, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_one, Complex.ofReal_inj]
  field_simp
  nlinarith

/-- Explicit equal-superposition encoder for a checked classical orbit table. -/
noncomputable def encoder (address : S × L → P) : Matrix P L ℂ :=
  normalization S • orbitSum address

omit [Fintype L] in
theorem encoder_isometry [Nonempty S] (address : S × L → P)
    (hinj : Function.Injective address) :
    (encoder address).conjTranspose * encoder address = 1 := by
  simp only [encoder, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    orbitSum_norm address hinj, smul_smul]
  rw [← mul_assoc, mul_comm (normalization S), normalization_norm, one_smul]

/-- Density encoding keeps every spectator and every off-diagonal logical matrix entry. -/
noncomputable def encodeDensity (E : Matrix P L ℂ) (ρ : Matrix L L ℂ) : Matrix P P ℂ :=
  E * ρ * E.conjTranspose

omit [DecidableEq P] in
/-- An isometric encoding is injective on all matrices, including entangled mixed states. -/
theorem encodeDensity_injective (E : Matrix P L ℂ) (hE : E.conjTranspose * E = 1) :
    Function.Injective (encodeDensity E) := by
  intro ρ σ h
  have h' := congrArg (fun M ↦ E.conjTranspose * M * E) h
  simpa only [encodeDensity, Matrix.mul_assoc, ← Matrix.mul_assoc E.conjTranspose E,
    hE, Matrix.one_mul, Matrix.mul_one] using! h'

omit [DecidableEq L] [DecidableEq P] in
/-- Intertwining transports a concrete logical operation through the explicit encoder. -/
theorem conjugation_transport (E : Matrix P L ℂ) (physical : Matrix P P ℂ)
    (logical : Matrix L L ℂ) (h : physical * E = E * logical) (ρ : Matrix L L ℂ) :
    physical * encodeDensity E ρ * physical.conjTranspose =
      encodeDensity E (logical * ρ * logical.conjTranspose) := by
  have hstar := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul] at hstar
  simp only [encodeDensity]
  calc
    physical * (E * ρ * E.conjTranspose) * physical.conjTranspose =
        (physical * E) * ρ * (E.conjTranspose * physical.conjTranspose) := by
          simp only [Matrix.mul_assoc]
    _ = (E * logical) * ρ * (logical.conjTranspose * E.conjTranspose) := by rw [h, hstar]
    _ = E * (logical * ρ * logical.conjTranspose) * E.conjTranspose := by
          simp only [Matrix.mul_assoc]

/-- The same checked Pauli intertwiner transports both measurement outcomes. -/
theorem projector_intertwines (E : Matrix P L ℂ) (physical : Matrix P P ℂ)
    (logical : Matrix L L ℂ) (h : physical * E = E * logical) (outcome : Bool) :
    FormalRV.PauliRotation.projHalf physical outcome * E =
      E * FormalRV.PauliRotation.projHalf logical outcome := by
  simp only [FormalRV.PauliRotation.projHalf, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h]

/-- Logical measurement branches, including their probabilities, survive encoding exactly. -/
theorem measurement_transport (E : Matrix P L ℂ) (physical : Matrix P P ℂ)
    (logical : Matrix L L ℂ) (h : physical * E = E * logical)
    (outcome : Bool) (ρ : Matrix L L ℂ) :
    FormalRV.PauliRotation.projHalf physical outcome * encodeDensity E ρ *
        (FormalRV.PauliRotation.projHalf physical outcome).conjTranspose =
      encodeDensity E (FormalRV.PauliRotation.projHalf logical outcome * ρ *
        (FormalRV.PauliRotation.projHalf logical outcome).conjTranspose) :=
  conjugation_transport E _ _ (projector_intertwines E physical logical h outcome) ρ

/-- Bilateral intertwining transports the repository's projector-sandwich definition directly. -/
theorem measurement_transport_bilateral (E : Matrix P L ℂ) (physical : Matrix P P ℂ)
    (logical : Matrix L L ℂ) (hl : physical * E = E * logical)
    (hr : E.conjTranspose * physical = logical * E.conjTranspose)
    (outcome : Bool) (ρ : Matrix L L ℂ) :
    FormalRV.PauliRotation.projHalf physical outcome * encodeDensity E ρ *
        FormalRV.PauliRotation.projHalf physical outcome =
      encodeDensity E (FormalRV.PauliRotation.projHalf logical outcome * ρ *
        FormalRV.PauliRotation.projHalf logical outcome) := by
  have hleft := projector_intertwines E physical logical hl outcome
  have hright : E.conjTranspose * FormalRV.PauliRotation.projHalf physical outcome =
      FormalRV.PauliRotation.projHalf logical outcome * E.conjTranspose := by
    simp only [FormalRV.PauliRotation.projHalf, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hr]
  simp only [encodeDensity]
  calc
    _ = (FormalRV.PauliRotation.projHalf physical outcome * E) * ρ *
        (E.conjTranspose * FormalRV.PauliRotation.projHalf physical outcome) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hleft, hright]; simp only [Matrix.mul_assoc]

omit [DecidableEq L] [DecidableEq P] in
/-- A proved stabilizer action on the encoder establishes codespace membership for every input. -/
theorem encoded_fixed (E : Matrix P L ℂ) (stabilizer : Matrix P P ℂ)
    (h : stabilizer * E = E) (ρ : Matrix L L ℂ) :
    stabilizer * encodeDensity E ρ = encodeDensity E ρ := by
  simp only [encodeDensity, ← Matrix.mul_assoc, h]

omit [DecidableEq P] in
/-- Isometric density encoding preserves every branch weight, not just normalized inputs. -/
theorem trace_encode (E : Matrix P L ℂ) (hE : E.conjTranspose * E = 1) (ρ : Matrix L L ℂ) :
    Matrix.trace (encodeDensity E ρ) = Matrix.trace ρ := by
  rw [encodeDensity, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hE, Matrix.one_mul]

#verify_clean slice_orthogonal
#verify_clean orbitSum_norm
#verify_clean normalization_norm
#verify_clean encoder_isometry
#verify_clean encodeDensity_injective
#verify_clean conjugation_transport
#verify_clean projector_intertwines
#verify_clean measurement_transport
#verify_clean measurement_transport_bilateral
#verify_clean encoded_fixed
#verify_clean trace_encode

end FormalRV.Compile.EncodingIsometry
