import FormalRV.Compile.Passes.Fuse.FuseSource
import FormalRV.Compile.Passes.Ccz.CczAlgebra

/-!
# The third factor of a teleported `CCZ`: `Z` or `X`

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.12.  `fuse-toffoli` lays ppmc's `CCX(a, b, t)`
out as the teleported `CCZ` with the factor `X_t` in place of `Z_t` (R1's
`lower_ccz ~toffoli`).  The word of that factor (`kW`) is a Hermitian involution on one wire, as
`Z` is.  Conjugating by `√2 H` on the wire, normalised (`hc`), turns `Z` into `X` and leaves
every operator off the wire alone, so what the teleportation does for `X` follows from what it
does for `Z`.

* `kW_sq`, `kW_herm`, `offWire_kW`, `lifts_kW`, `tri_kW`: the word's algebra.
* `hc_mul`, `hc_off`, `hc_zW`, `hc_frameIf`, `hc_projHalf`, `hc_diag3`, `hc_prepW`, `view_hc`:
  the conjugation, a multiplicative involution that commutes with the view.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Fusion

open Matrix
open FormalRV.Compile.Passes.WireView
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PKind)

variable {n : Nat}

/-! ## §1. The word -/

/-- The word of a factor of kind `κ` on the wire `y`. -/
noncomputable def kW (κ : PKind) (y : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  product n [(κ, y.val)]

theorem kW_z (y : Fin n) : kW .z y = zW y := product_port .z y

theorem kW_x (y : Fin n) : kW .x y = wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix :=
  product_port .x y

theorem kW_wireOp (κ : PKind) (y : Fin n) :
    kW κ y = wireOp n y (FormalRV.Compile.SignedPauliMatrix.pauliBQ
      (FormalRV.Compile.CodeInterpretation.kindPauli κ)).toMatrix :=
  product_port κ y

theorem kW_sq {κ : PKind} (hκ : κ = .z ∨ κ = .x) (y : Fin n) : kW κ y * kW κ y = 1 := by
  rcases hκ with rfl | rfl
  · rw [kW_z]; exact wireOp_pauliZ_sq y
  · rw [kW_x]; exact wireOp_pauliX_sq y

theorem kW_herm {κ : PKind} (hκ : κ = .z ∨ κ = .x) (y : Fin n) : (kW κ y)ᴴ = kW κ y := by
  rcases hκ with rfl | rfl
  · rw [kW_z]; exact wireOp_pauliZ_herm y
  · rw [kW_x]; exact wireOp_pauliX_herm y

theorem offWire_kW (κ : PKind) {y v : Fin n} (h : y ≠ v) : OffWire n v (kW κ y) := by
  rw [kW_wireOp]; exact offWire_wireOp h _

theorem lifts_kW (κ : PKind) {ω : Wiring n n} {y : Fin n} (hy : ω.src y = some y) :
    ω.Lifts (kW κ y) (kW κ y) := by
  rw [kW_wireOp]; exact ω.lifts_wireOp hy _

theorem kW_comm (κ : PKind) {y v : Fin n} (h : y ≠ v) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    kW κ y * wireOp n v U = wireOp n v U * kW κ y := by
  rw [kW_wireOp]; exact WireView.wireOp_comm h _ _

/-- `Z_a`, `Z_b` and the word on `c`: three commuting involutions. -/
theorem tri_kW {κ : PKind} (hκ : κ = .z ∨ κ = .x) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : Tri (zW a) (zW b) (kW κ c) :=
  ⟨Fusion.wireOp_pauliZ_sq a, Fusion.wireOp_pauliZ_sq b, kW_sq hκ c,
    WireView.wireOp_comm (Ne.symm hab) _ _, kW_comm κ (Ne.symm hac) _,
    kW_comm κ (Ne.symm hbc) _⟩

/-- Two commuting involutions multiply to an involution. -/
theorem pair_inv {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : A * A = 1) (hB : B * B = 1)
    (hAB : B * A = A * B) : A * B * (A * B) = 1 := by
  calc A * B * (A * B) = A * (B * A) * B := by simp only [Matrix.mul_assoc]
    _ = (A * A) * (B * B) := by rw [hAB]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA, hB, Matrix.one_mul]

/-- Two commuting Hermitian operators multiply to a Hermitian one. -/
theorem comm_herm {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B)
    (hAB : B * A = A * B) : (A * B)ᴴ = A * B := by
  rw [Matrix.conjTranspose_mul, hA, hB, hAB]

/-! ## §2. Conjugation by `H` on one wire -/

section conj

variable (w : Fin n)

theorem hMat_Z_hMat :
    hMat * ((FormalRV.BQCode.Pauli.Z).toMatrix * hMat) =
      (2 : ℂ) • (FormalRV.BQCode.Pauli.X).toMatrix := by
  rw [pauliZ_eq, pauliX_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

theorem hH_sq : wireOp n w hMat * wireOp n w hMat = (2 : ℂ) • 1 := by
  rw [wireOp_mul_same, hMat_sq, wireOp_smul, wireOp_one]

/-- Conjugation by `√2 H` on the wire `w`, normalised. -/
noncomputable def hc (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (1 / 2 : ℂ) • (wireOp n w hMat * M * wireOp n w hMat)

theorem hc_mul (M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : hc w (M * N) = hc w M * hc w N := by
  have e : wireOp n w hMat * M * wireOp n w hMat * (wireOp n w hMat * N * wireOp n w hMat) =
      (2 : ℂ) • (wireOp n w hMat * (M * N) * wireOp n w hMat) := by
    calc _ = wireOp n w hMat * M * (wireOp n w hMat * wireOp n w hMat) * N *
          wireOp n w hMat := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hH_sq]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  simp only [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e, smul_smul]
  norm_num

theorem hc_off {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : OffWire n w M) : hc w M = M := by
  rw [hc, h hMat, Matrix.mul_assoc, hH_sq, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  norm_num

theorem hc_one : hc w (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := hc_off w OffWire.one

theorem hc_smul (c : ℂ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : hc w (c • M) = c • hc w M := by
  simp only [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c]

theorem hc_add (M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : hc w (M + N) = hc w M + hc w N := by
  simp only [hc, Matrix.mul_add, Matrix.add_mul, smul_add]

theorem hc_sub (M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : hc w (M - N) = hc w M - hc w N := by
  simp only [hc, Matrix.mul_sub, Matrix.sub_mul, smul_sub]

theorem hc_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    hc w (∑ i ∈ s, f i) = ∑ i ∈ s, hc w (f i) := by
  simp only [hc, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]

theorem hc_hc (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : hc w (hc w M) = M := by
  have e : wireOp n w hMat * (wireOp n w hMat * M * wireOp n w hMat) * wireOp n w hMat =
      (4 : ℂ) • M := by
    calc _ = (wireOp n w hMat * wireOp n w hMat) * M * (wireOp n w hMat * wireOp n w hMat) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hH_sq]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
          norm_num
  simp only [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e, smul_smul]
  norm_num

theorem hc_conjTranspose (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : hc w Mᴴ = (hc w M)ᴴ := by
  simp only [hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, wireOp_conjTranspose,
    hMat_herm, Matrix.mul_assoc]
  congr 1
  simp

theorem hc_zW : hc w (zW w) = wireOp n w (FormalRV.BQCode.Pauli.X).toMatrix := by
  rw [hc, zW, wireOp_mul_same, wireOp_mul_same, Matrix.mul_assoc, hMat_Z_hMat, wireOp_smul,
    smul_smul]
  norm_num

theorem hc_frameIf (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (b : Bool)
    (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    hc w (frameIf P b X) = frameIf (hc w P) b (hc w X) := by
  cases b
  · rfl
  · simp only [frameIf, ite_true, hc_mul, hc_conjTranspose]

theorem hc_projHalf (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (b : Bool) :
    hc w (projHalf P b) = projHalf (hc w P) b := by
  simp only [projHalf, hc_smul, hc_add, hc_one]

theorem hc_eigP (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : hc w (eigP P) = eigP (hc w P) := by
  simp only [eigP, hc_smul, hc_add, hc_one]

theorem hc_eigM (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : hc w (eigM P) = eigM (hc w P) := by
  simp only [eigM, hc_smul, hc_sub, hc_one]

theorem hc_eproj (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (b : Bool) :
    hc w (eproj P b) = eproj (hc w P) b := by
  cases b
  · exact hc_eigP w P
  · exact hc_eigM w P

theorem hc_diag3 (A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (f : Bool → Bool → Bool → ℂ) :
    hc w (diag3 A B C f) = diag3 (hc w A) (hc w B) (hc w C) f := by
  simp only [diag3, E3, hc_sum, hc_smul, hc_mul, hc_eproj]

theorem hc_resets (l : List (Fin n)) (hl : ∀ v ∈ l, v ≠ w)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : hc w (resets n l ρ) = resets n l (hc w ρ) := by
  have hoff : ∀ v ∈ l, OffWire n v (wireOp n w hMat) :=
    fun v hv ↦ offWire_wireOp (Ne.symm (hl v hv)) _
  rw [hc, hc, resets_smul, resets_conj l hoff hoff]

theorem hc_prepW {k : Nat} {W : Fin k → Fin n} (hW : ∀ t, W t ≠ w) (ψ : Bits k → ℂ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : hc w (prepW n W ψ ρ) = prepW n W ψ (hc w ρ) := by
  have hI := offWire_insertOp hW ψ
  rw [prepW, prepW, hc_mul, hc_mul, hc_off w hI, hc_off w hI.conjTranspose,
    hc_resets w _ (fun v hv ↦ by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hv
      exact hW t)]

/-- The view commutes with the conjugation on a wire it carries to itself. -/
theorem view_hc {ω : Wiring n n} (hw : ω.src w = some w) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ω.view (hc w M) = hc w (ω.view M) := by
  rw [hc, hc, Wiring.view_smul, ω.lifts_conj (ω.lifts_wireOp hw hMat) (ω.lifts_wireOp hw hMat)]

end conj

end FormalRV.Compile.Passes.Fusion
