import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.ChainIdealIQFT
import FormalRV.QParamSpec.Basis.Readout.FourierReadout
import FormalRV.Shor.EkeraHastad.ModularFourier

/-!
# The parsed IQFT matrix on coherent inputs with untouched backgrounds

This module shows that the parsed GE2021 IQFT matrix acts on coherent inputs with arbitrary untouched
backgrounds (`ladders_basis_over`, `parsed_matrix_basis_over`), and that its within-register input
reversal and negative phases agree with the explicit amplitudes of `ModularFourier`
(`phase_product`, `uniform_fourier_coefficient`, `parsed_matrix_uniform_fourier`). These are
circuit-action identities, with no assumed output distribution and no replacement QFT semantics.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareModularIQFT

open scoped BigOperators
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CorpusShor (revN)
open FormalRV.QParamSpec.CorpusShor.QftInv
open FormalRV.Audit.GidneyEkera2021.SemanticProof

/-- Both existing Fourier ladders preserve arbitrary background wires, including the
modular label register entangled with their input. -/
theorem ladders_basis_over (dim base na nb x z : Nat) (bg : Nat → Bool)
    (hfit : base + (na + nb) ≤ dim) (hx : x < 2 ^ na) (hz : z < 2 ^ nb) :
    (ascMat (stageMat dim (base + na)) nb * ascMat (stageMat dim base) na) *
        f_to_vec dim (writeBits (strideWires (base + na) 1 nb) z
          (writeBits (strideWires base 1 na) x bg)) =
      ∑ j ∈ Finset.range (2 ^ na), ∑ k ∈ Finset.range (2 ^ nb),
        (((Real.sqrt 2 / 2 : ℂ) ^ na * ph (j * revN na x) na) *
          ((Real.sqrt 2 / 2 : ℂ) ^ nb * ph (k * revN nb z) nb)) •
        f_to_vec dim (writeBits (strideWires (base + na) 1 nb) k
          (writeBits (strideWires base 1 na) j bg)) := by
  have hstart : f_to_vec dim (writeBits (strideWires (base + na) 1 nb) z
        (writeBits (strideWires base 1 na) x bg)) =
      bketOver (writeBits (strideWires (base + na) 1 nb) z bg) dim base na x := by
    rw [bketOver, ← iqr_writeBits_eq_bandOverW, giqft_writes_comm]
  rw [hstart, Matrix.mul_assoc,
    giqft_ladder_acts dim base na na x _ (by omega) hx le_rfl, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hswap : bketOver (writeBits (strideWires (base + na) 1 nb) z bg) dim base na j =
      bketOver (writeBits (strideWires base 1 na) j bg) dim (base + na) nb z := by
    rw [bketOver, bketOver, ← iqr_writeBits_eq_bandOverW,
      ← iqr_writeBits_eq_bandOverW, giqft_writes_comm]
  rw [Matrix.mul_smul, hswap,
    giqft_ladder_acts dim (base + na) nb nb z _ (by omega) hz le_rfl, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, bketOver, ← iqr_writeBits_eq_bandOverW]

/-- The matrix lowered from the parsed `gIdealIQFT` has the same background-preserving
action. The geometry is exactly that of the maintained matrix split theorem. -/
theorem parsed_matrix_basis_over (dim we base nm na nb x z : Nat) (bg : Nat → Bool)
    (hwe : 0 < we) (hna : 0 < na) (hmod : na % we = 0)
    (hsize : nm * we = na + nb) (hnb : 0 < nb) (hba : nb ≤ na)
    (hfit : base + (na + nb) ≤ dim) (hx : x < 2 ^ na) (hz : z < 2 ^ nb) :
    giqftMat dim we base nm na *
        f_to_vec dim (writeBits (strideWires (base + na) 1 nb) z
          (writeBits (strideWires base 1 na) x bg)) =
      ∑ j ∈ Finset.range (2 ^ na), ∑ k ∈ Finset.range (2 ^ nb),
        (((Real.sqrt 2 / 2 : ℂ) ^ na * ph (j * revN na x) na) *
          ((Real.sqrt 2 / 2 : ℂ) ^ nb * ph (k * revN nb z) nb)) •
        f_to_vec dim (writeBits (strideWires (base + na) 1 nb) k
          (writeBits (strideWires base 1 na) j bg)) := by
  rw [giqft_mat_splits dim we base nm na hwe hna hmod (by omega) (by omega),
    show nm * we - na = nb by omega]
  exact ladders_basis_over dim base na nb x z bg hfit hx hz

/-- The source's negative rotation phases are precisely the two-register negative
Fourier phase in the existing modular-fibre identity. -/
theorem phase_product (na nb a b j k : Nat) :
    ph (j * a) na * ph (k * b) nb =
      Complex.exp (((-(2 * Real.pi *
        ((a : ℝ) * j / (2 : ℝ) ^ na + (b : ℝ) * k / (2 : ℝ) ^ nb)) : ℝ) : ℂ) *
          Complex.I) := by
  rw [ph, ph, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Initial uniform-state weight times the actual IQFT coefficient gives the exact
normalization used by the modular Fourier theorem. -/
theorem uniform_fourier_coefficient (na nb a b j k : Nat) :
    (Real.sqrt 2 / 2 : ℂ) ^ (na + nb) *
        (((Real.sqrt 2 / 2 : ℂ) ^ na * ph (j * a) na) *
          ((Real.sqrt 2 / 2 : ℂ) ^ nb * ph (k * b) nb)) =
      Complex.exp (((-(2 * Real.pi *
        ((a : ℝ) * j / (2 : ℝ) ^ na + (b : ℝ) * k / (2 : ℝ) ^ nb)) : ℝ) : ℂ) *
          Complex.I) / (((2 : ℝ) ^ (na + nb)) : ℂ) := by
  calc
    _ = ((Real.sqrt 2 / 2 : ℂ) ^ (na + nb) *
        (Real.sqrt 2 / 2 : ℂ) ^ (na + nb)) * (ph (j * a) na * ph (k * b) nb) := by
      rw [pow_add]
      ring
    _ = _ := by
      rw [FormalRV.QParamSpec.BasisFourierReadout.sqrt2_half_pow_mul, phase_product]
      push_cast
      ring

/-- The actual parsed IQFT matrix sends a uniform entangled family to the exact negative
Fourier amplitudes. The background may encode the guarded modular label of each input pair;
no label injectivity or output distribution is assumed in this circuit-action identity. -/
theorem parsed_matrix_uniform_fourier (dim we base nm ℓ m : Nat)
    (bg : Nat → Nat → Nat → Bool)
    (hwe : 0 < we) (hna : 0 < ℓ + m) (hmod : (ℓ + m) % we = 0)
    (hsize : nm * we = (ℓ + m) + ℓ) (hℓ : 0 < ℓ)
    (hfit : base + ((ℓ + m) + ℓ) ≤ dim) :
    giqftMat dim we base nm (ℓ + m) *
        (∑ a ∈ Finset.range (2 ^ (ℓ + m)), ∑ b ∈ Finset.range (2 ^ ℓ),
          (Real.sqrt 2 / 2 : ℂ) ^ (2 * ℓ + m) •
            f_to_vec dim (writeBits (strideWires (base + (ℓ + m)) 1 ℓ) (revN ℓ b)
              (writeBits (strideWires base 1 (ℓ + m)) (revN (ℓ + m) a) (bg a b)))) =
      ∑ a ∈ Finset.range (2 ^ (ℓ + m)), ∑ b ∈ Finset.range (2 ^ ℓ),
        ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
          (Complex.exp (((-(2 * Real.pi *
            ((a : ℝ) * j / (2 : ℝ) ^ (ℓ + m) + (b : ℝ) * k / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) *
              Complex.I) / (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)) •
            f_to_vec dim (writeBits (strideWires (base + (ℓ + m)) 1 ℓ) k
              (writeBits (strideWires base 1 (ℓ + m)) j (bg a b))) := by
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Matrix.mul_smul, parsed_matrix_basis_over dim we base nm (ℓ + m) ℓ
    (revN (ℓ + m) a) (revN ℓ b) (bg a b) hwe hna hmod hsize hℓ (by omega)
    hfit (revN_lt _ _) (revN_lt _ _), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, revN_revN _ a (Finset.mem_range.mp ha),
    revN_revN _ b (Finset.mem_range.mp hb),
    show 2 * ℓ + m = (ℓ + m) + ℓ by omega, uniform_fourier_coefficient]

#verify_clean ladders_basis_over
#verify_clean parsed_matrix_basis_over
#verify_clean phase_product
#verify_clean uniform_fourier_coefficient
#verify_clean parsed_matrix_uniform_fourier

end FormalRV.Audit.GidneyEkera2021.HoareModularIQFT
