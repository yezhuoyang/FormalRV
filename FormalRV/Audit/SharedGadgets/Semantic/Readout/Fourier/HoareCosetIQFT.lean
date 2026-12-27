import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.HoareModularIQFT
import FormalRV.QParamSpec.Basis.Coset.CosetBornProbability
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.ChainIdealIQFT
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.IdealIQFTRead
import FormalRV.QParamSpec.Basis.Readout.QftPhases
import FormalRV.Shor.EkeraHastad.ModularFourier

/-!
# Born probabilities of the ideal modular Fourier state over two cosets

This module computes the physical Born probabilities of the ideal modular Fourier state with both finite
cosets, using the existing basis writes and matrix action. Coset indices are summed coherently, while
released classical records stay a separate mixture. The parsed IQFT matrix maps the uniform coset
family to the packed Fourier output (`parsed_matrix_uniform_fourier_packed`,
`parsed_matrix_uniform_coset_family`); the spectrum's probability is the residue fibre probability
(`coset_spectrum_probability`, `modular_coset_spectrum_probability`); and on the reference input
`idealCosetKet` the parsed IQFT has the corresponding output family and probability
(`parsed_iqft_coset_output`, `parsed_iqft_coset_probability`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareCosetIQFT

open scoped BigOperators Classical
open Matrix
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCosetBornProbability
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)
open FormalRV.QParamSpec.CorpusShor (revN)
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Audit.GidneyEkera2021.HoareModularIQFT

/-- Ordinary little-endian packing of the two measured exponent words. -/
def packedOutputEquiv (na nb : Nat) :
    (Fin (2 ^ na) × Fin (2 ^ nb)) ≃ Fin (2 ^ (na + nb)) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans
    (finCongr (by rw [pow_add]; exact Nat.mul_comm _ _)))

theorem packedOutputEquiv_values (na nb : Nat) (v : Fin (2 ^ na) × Fin (2 ^ nb)) :
    (packedOutputEquiv na nb v).val = v.1.val + 2 ^ na * v.2.val ∧
      (packedOutputEquiv na nb v).val % 2 ^ na = v.1.val ∧
        (packedOutputEquiv na nb v).val / 2 ^ na = v.2.val := by
  have hv : (packedOutputEquiv na nb v).val = v.1.val + 2 ^ na * v.2.val := rfl
  rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.1.isLt,
    Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ na),
    Nat.div_eq_of_lt v.1.isLt, Nat.zero_add]
  exact ⟨rfl, rfl, rfl⟩

/-- The maintained parsed matrix action, with its two outputs packed into the actual
contiguous exponent band. Its arbitrary input-dependent background is preserved. -/
theorem parsed_matrix_uniform_fourier_packed (dim we base nm ℓ m : Nat)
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
        ∑ v : Fin (2 ^ ((ℓ + m) + ℓ)),
          (Complex.exp (((-(2 * Real.pi *
            ((a : ℝ) * ((v.val % 2 ^ (ℓ + m) : Nat) : ℝ) / (2 : ℝ) ^ (ℓ + m) +
              (b : ℝ) * ((v.val / 2 ^ (ℓ + m) : Nat) : ℝ) / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) *
                Complex.I) /
                (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)) •
            f_to_vec dim (writeBits (strideWires base 1 ((ℓ + m) + ℓ)) v.val (bg a b)) := by
  rw [parsed_matrix_uniform_fourier dim we base nm ℓ m bg hwe hna hmod hsize hℓ hfit]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hfin :
      (∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
        (Complex.exp (((-(2 * Real.pi *
          ((a : ℝ) * j / (2 : ℝ) ^ (ℓ + m) + (b : ℝ) * k / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) *
            Complex.I) / (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)) •
          f_to_vec dim (writeBits (strideWires (base + (ℓ + m)) 1 ℓ) k
            (writeBits (strideWires base 1 (ℓ + m)) j (bg a b)))) =
      ∑ v : Fin (2 ^ (ℓ + m)) × Fin (2 ^ ℓ),
        (Complex.exp (((-(2 * Real.pi *
          ((a : ℝ) * v.1.val / (2 : ℝ) ^ (ℓ + m) +
            (b : ℝ) * v.2.val / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) * Complex.I) /
              (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)) •
          f_to_vec dim (writeBits (strideWires (base + (ℓ + m)) 1 ℓ) v.2.val
            (writeBits (strideWires base 1 (ℓ + m)) v.1.val (bg a b))) := by
    let F := fun j k : Nat ↦
      (Complex.exp (((-(2 * Real.pi *
        ((a : ℝ) * j / (2 : ℝ) ^ (ℓ + m) + (b : ℝ) * k / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) *
          Complex.I) / (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)) •
        f_to_vec dim (writeBits (strideWires (base + (ℓ + m)) 1 ℓ) k
          (writeBits (strideWires base 1 (ℓ + m)) j (bg a b)))
    change (∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ), F j k) =
      ∑ v : Fin (2 ^ (ℓ + m)) × Fin (2 ^ ℓ), F v.1.val v.2.val
    rw [Fintype.sum_prod_type,
      Fin.sum_univ_eq_sum_range (fun j ↦ ∑ k : Fin (2 ^ ℓ), F j k.val) (2 ^ (ℓ + m))]
    apply Finset.sum_congr rfl
    intro j _
    exact (Fin.sum_univ_eq_sum_range (F j) (2 ^ ℓ)).symm
  rw [hfin]
  apply Fintype.sum_equiv (packedOutputEquiv (ℓ + m) ℓ)
  intro v
  have hv := packedOutputEquiv_values (ℓ + m) ℓ v
  rw [hv.2.1, hv.2.2, hv.1]
  congr 2
  rw [iqr_writeBits_splice base (ℓ + m) ℓ v.1.val v.2.val (bg a b) v.1.isLt,
    iqr_writeBits_eq_bandOverW]

/-- Linearity of that same parsed matrix retains both coherently summed coset indices.
The output is exactly the indexed family used by the physical Born calculation. -/
theorem parsed_matrix_uniform_coset_family (dim we base nm ℓ m cm : Nat)
    (bg : Nat → Nat → (Fin (2 ^ cm) × Fin (2 ^ cm)) → Nat → Bool)
    (hwe : 0 < we) (hna : 0 < ℓ + m) (hmod : (ℓ + m) % we = 0)
    (hsize : nm * we = (ℓ + m) + ℓ) (hℓ : 0 < ℓ)
    (hfit : base + ((ℓ + m) + ℓ) ≤ dim) :
    giqftMat dim we base nm (ℓ + m) *
        (∑ ij : Fin (2 ^ cm) × Fin (2 ^ cm), (1 / (2 ^ cm : Nat) : ℂ) •
          (∑ a ∈ Finset.range (2 ^ (ℓ + m)), ∑ b ∈ Finset.range (2 ^ ℓ),
            (Real.sqrt 2 / 2 : ℂ) ^ (2 * ℓ + m) •
              f_to_vec dim (writeBits (strideWires (base + (ℓ + m)) 1 ℓ) (revN ℓ b)
                (writeBits (strideWires base 1 (ℓ + m)) (revN (ℓ + m) a) (bg a b ij))))) =
      ∑ t ∈ ((((Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))).product
          (Finset.univ : Finset (Fin (2 ^ ((ℓ + m) + ℓ))))).product
            (Finset.univ : Finset (Fin (2 ^ cm) × Fin (2 ^ cm)))),
        (Complex.exp (((-(2 * Real.pi *
          ((t.1.1.1 : ℝ) * ((t.1.2.val % 2 ^ (ℓ + m) : Nat) : ℝ) /
            (2 : ℝ) ^ (ℓ + m) +
            (t.1.1.2 : ℝ) * ((t.1.2.val / 2 ^ (ℓ + m) : Nat) : ℝ) /
              (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) * Complex.I) /
                (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ) / (2 ^ cm : Nat)) •
          f_to_vec dim (writeBits (strideWires base 1 ((ℓ + m) + ℓ)) t.1.2.val
            (bg t.1.1.1 t.1.1.2 t.2)) := by
  rw [Matrix.mul_sum]
  simp_rw [Matrix.mul_smul,
    parsed_matrix_uniform_fourier_packed dim we base nm ℓ m
      (fun a b ↦ bg a b _) hwe hna hmod hsize hℓ hfit,
    Finset.smul_sum, smul_smul]
  simp only [Finset.product_eq_sprod, Finset.sum_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro ij _
  congr 1
  ring

/-- A finite output spectrum entangled with two uniform cosets has the exact residue
fibre marginal. Its output encoding is required to be injective, not its input labels. -/
theorem coset_spectrum_probability {ι ο : Type} [Fintype ο] [DecidableEq ο]
    (activeHigh : Bool) (dim bits cm N pBase wBase EW n : Nat) (bg : Nat → Bool)
    (hsep : pBase + bits ≤ wBase) (hbefore : wBase + bits ≤ EW) (hfit : EW + n ≤ dim)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (S : Finset ι) (α : ι → ο → ℂ) (read : ο → Fin (2 ^ n))
    (hread : Function.Injective read) (residue : ι → Fin N) (out : ο) :
    let basis := fun a : (ι × ο) × Fin (2 ^ cm) × Fin (2 ^ cm) ↦
      writeBits (strideWires EW 1 n) (read a.1.2).val
        (writeBits (strideWires wBase 1 bits)
          ((if activeHigh then (residue a.1.1).val else 0) + a.2.2.val * N)
          (writeBits (strideWires pBase 1 bits)
            ((if activeHigh then 0 else (residue a.1.1).val) + a.2.1.val * N) bg))
    bandReadsProb dim ((List.range n).map (fun i ↦ EW + i)) (read out).val
        (superOf dim ((S.product Finset.univ).product Finset.univ)
          (fun a ↦ α a.1.1 a.1.2 / (2 ^ cm : Nat)) basis) =
      ∑ z : Fin N, ((Complex.normSq (∑ a ∈ S,
        (if residue a = z then (1 : ℂ) else 0) * α a out) : ℝ) : ℂ) := by
  dsimp only
  rw [uniform_two_coset_band_probability (ι := ι × ο)
    activeHigh dim bits cm N pBase wBase EW n (read out).val bg
    hsep hbefore hfit hcap (read out).isLt (S.product Finset.univ)
    (fun a ↦ α a.1 a.2) (fun a ↦ read a.2) (fun a ↦ residue a.1)]
  apply Finset.sum_congr rfl
  intro z _
  congr 2
  simp only [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product,
    Fin.val_inj, hread.eq_iff]
  simp

/-- Bounded modular labels may be summed over every physical residue. Labels outside
the input image contribute zero; no surjectivity or output-distribution premise is used. -/
theorem modular_residue_fibres (g N ℓ m d j k : Nat) (hg : g.Coprime N)
    (hN : 1 < N) (hd : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1) :
    let pairs := (Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))
    let label := fun ab : Nat × Nat ↦
      ((ZMod.unitOfCoprime g hg ^ ((ab.1 : ℤ) - (d : ℤ) * ab.2) : (ZMod N)ˣ) : ZMod N)
    let amplitude := fun ab : Nat × Nat ↦
      Complex.exp (((-(2 * Real.pi *
        ((ab.1 : ℝ) * j / (2 : ℝ) ^ (ℓ + m) + (ab.2 : ℝ) * k / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) *
          Complex.I) / (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)
    (∑ z : Fin N, Complex.normSq (∑ ab ∈ pairs,
      (if (label ab).val = z.val then (1 : ℂ) else 0) * amplitude ab)) =
        ehProb ℓ m d j k := by
  letI : NeZero N := ⟨by omega⟩
  dsimp only
  let S := (Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))
  let label := fun ab : Nat × Nat ↦
    ((ZMod.unitOfCoprime g hg ^ ((ab.1 : ℤ) - (d : ℤ) * ab.2) : (ZMod N)ˣ) : ZMod N)
  let α := fun ab : Nat × Nat ↦
    Complex.exp (((-(2 * Real.pi *
      ((ab.1 : ℝ) * j / (2 : ℝ) ^ (ℓ + m) + (ab.2 : ℝ) * k / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) *
        Complex.I) / (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)
  change (∑ z : Fin N, Complex.normSq (∑ ab ∈ S,
    (if (label ab).val = z.val then (1 : ℂ) else 0) * α ab)) = _
  have hFin : (∑ z : Fin N, Complex.normSq (∑ ab ∈ S,
      (if (label ab).val = z.val then (1 : ℂ) else 0) * α ab)) =
      ∑ z : ZMod N, Complex.normSq (∑ ab ∈ S.filter (fun ab ↦ label ab = z), α ab) := by
    apply Fintype.sum_equiv (ZMod.finEquiv N).toEquiv
    intro z
    congr 1
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ab _
    have hz : (label ab).val = z.val ↔ label ab = (ZMod.finEquiv N) z := by
      rw [← (ZMod.val_injective N).eq_iff]
      have hv : ((ZMod.finEquiv N) z).val = z.val := by
        cases N with
        | zero => omega
        | succ n => rfl
      rw [hv]
    simp only [hz, ite_mul, one_mul, zero_mul]
    rfl
  rw [hFin]
  have hsupport : (∑ z : ZMod N,
      Complex.normSq (∑ ab ∈ S.filter (fun ab ↦ label ab = z), α ab)) =
      ∑ z ∈ S.image label,
        Complex.normSq (∑ ab ∈ S.filter (fun ab ↦ label ab = z), α ab) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    have hf : S.filter (fun ab ↦ label ab = z) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro ab hab
      exact hz (Finset.mem_image.mpr ⟨ab, (Finset.mem_filter.mp hab).1,
        (Finset.mem_filter.mp hab).2⟩)
    simp [hf]
  rw [hsupport]
  exact FormalRV.Shor.EkeraHastad.ModularFourier.modular_fourier_sum_eq_ehProb
    g N ℓ m d j k hg hN hd hguard

/-- The explicit modular Fourier state has the existing EH probability on the actual
physical exponent band, with both uniformly populated finite cosets traced out. -/
theorem modular_coset_spectrum_probability (activeHigh : Bool)
    (dim bits cm N pBase wBase EW g ℓ m d : Nat) [NeZero N]
    (bg : Nat → Bool) (hg : g.Coprime N) (hN : 1 < N) (hd : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hsep : pBase + bits ≤ wBase) (hbefore : wBase + bits ≤ EW)
    (hfit : EW + ((ℓ + m) + ℓ) ≤ dim) (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (out : Fin (2 ^ ((ℓ + m) + ℓ))) :
    let pairs := (Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))
    let residue := fun ab : Nat × Nat ↦
      (⟨((ZMod.unitOfCoprime g hg ^ ((ab.1 : ℤ) - (d : ℤ) * ab.2) : (ZMod N)ˣ) :
        ZMod N).val, ZMod.val_lt _⟩ : Fin N)
    let α := fun (ab : Nat × Nat) (v : Fin (2 ^ ((ℓ + m) + ℓ))) ↦
      Complex.exp (((-(2 * Real.pi *
        ((ab.1 : ℝ) * ((v.val % 2 ^ (ℓ + m) : Nat) : ℝ) / (2 : ℝ) ^ (ℓ + m) +
          (ab.2 : ℝ) * ((v.val / 2 ^ (ℓ + m) : Nat) : ℝ) / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) *
            Complex.I) /
            (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)
    let basis := fun a : ((Nat × Nat) × Fin (2 ^ ((ℓ + m) + ℓ))) ×
        Fin (2 ^ cm) × Fin (2 ^ cm) ↦
      writeBits (strideWires EW 1 ((ℓ + m) + ℓ)) a.1.2.val
        (writeBits (strideWires wBase 1 bits)
          ((if activeHigh then (residue a.1.1).val else 0) + a.2.2.val * N)
          (writeBits (strideWires pBase 1 bits)
            ((if activeHigh then 0 else (residue a.1.1).val) + a.2.1.val * N) bg))
    bandReadsProb dim ((List.range ((ℓ + m) + ℓ)).map (fun i ↦ EW + i)) out.val
        (superOf dim ((pairs.product Finset.univ).product Finset.univ)
          (fun a ↦ α a.1.1 a.1.2 / (2 ^ cm : Nat)) basis) =
      ((ehProb ℓ m d (out.val % 2 ^ (ℓ + m)) (out.val / 2 ^ (ℓ + m)) : ℝ) : ℂ) := by
  intro pairs residue α basis
  trans ∑ z : Fin N, ((Complex.normSq (∑ a ∈ pairs,
    (if residue a = z then (1 : ℂ) else 0) * α a out) : ℝ) : ℂ)
  · simpa only [id, basis] using!
      coset_spectrum_probability activeHigh dim bits cm N pBase wBase EW ((ℓ + m) + ℓ)
        bg hsep hbefore hfit hcap pairs α id Function.injective_id residue out
  have h := modular_residue_fibres g N ℓ m d (out.val % 2 ^ (ℓ + m))
    (out.val / 2 ^ (ℓ + m)) hg hN hd hguard
  dsimp only at h
  norm_cast
  simpa only [pairs, residue, α, Fin.ext_iff, apply_ite, Nat.cast_one, Nat.cast_zero] using! h

/-- The reference input vector used by arithmetic and readout proofs: the existing
basis writes, both finite cosets, and the source's within-register exponent reversal. -/
noncomputable def idealCosetKet (activeHigh : Bool)
    (dim bits cm N pBase wBase EW g ℓ m d : Nat) (bg : Nat → Bool) (hg : g.Coprime N) :=
    let residue := fun ab : Nat × Nat ↦
      ((ZMod.unitOfCoprime g hg ^ ((ab.1 : ℤ) - (d : ℤ) * ab.2) : (ZMod N)ˣ) : ZMod N).val
    let background := fun (ab : Nat × Nat) (ij : Fin (2 ^ cm) × Fin (2 ^ cm)) ↦
      writeBits (strideWires wBase 1 bits)
        ((if activeHigh then residue ab else 0) + ij.2.val * N)
        (writeBits (strideWires pBase 1 bits)
          ((if activeHigh then 0 else residue ab) + ij.1.val * N) bg)
    ∑ ij : Fin (2 ^ cm) × Fin (2 ^ cm), (1 / (2 ^ cm : Nat) : ℂ) •
      (∑ a ∈ Finset.range (2 ^ (ℓ + m)), ∑ b ∈ Finset.range (2 ^ ℓ),
        (Real.sqrt 2 / 2 : ℂ) ^ (2 * ℓ + m) •
          f_to_vec dim (writeBits (strideWires (EW + (ℓ + m)) 1 ℓ) (revN ℓ b)
            (writeBits (strideWires EW 1 (ℓ + m)) (revN (ℓ + m) a) (background (a, b) ij))))

/-- Exact output density of the maintained IQFT command on the reference vector.
This exposes the computed coherent family for subsequent parsed measurement rules. -/
theorem parsed_iqft_coset_output (activeHigh : Bool)
    (dim bits cm N pBase wBase EW we nm g ℓ m d : Nat) [NeZero N]
    (bg : Nat → Bool) (hg : g.Coprime N)
    (hfit : EW + ((ℓ + m) + ℓ) ≤ dim)
    (hwe : 0 < we) (hna : 0 < ℓ + m) (hmod : (ℓ + m) % we = 0)
    (hsize : nm * we = (ℓ + m) + ℓ) (hℓ : 0 < ℓ) :
    let pairs := (Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))
    let residue := fun ab : Nat × Nat ↦
      (⟨((ZMod.unitOfCoprime g hg ^ ((ab.1 : ℤ) - (d : ℤ) * ab.2) : (ZMod N)ˣ) :
        ZMod N).val, ZMod.val_lt _⟩ : Fin N)
    let α := fun (ab : Nat × Nat) (v : Fin (2 ^ ((ℓ + m) + ℓ))) ↦
      Complex.exp (((-(2 * Real.pi *
        ((ab.1 : ℝ) * ((v.val % 2 ^ (ℓ + m) : Nat) : ℝ) / (2 : ℝ) ^ (ℓ + m) +
          (ab.2 : ℝ) * ((v.val / 2 ^ (ℓ + m) : Nat) : ℝ) / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) *
            Complex.I) / (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)
    let basis := fun a : ((Nat × Nat) × Fin (2 ^ ((ℓ + m) + ℓ))) ×
        Fin (2 ^ cm) × Fin (2 ^ cm) ↦
      writeBits (strideWires EW 1 ((ℓ + m) + ℓ)) a.1.2.val
        (writeBits (strideWires wBase 1 bits)
          ((if activeHigh then (residue a.1.1).val else 0) + a.2.2.val * N)
          (writeBits (strideWires pBase 1 bits)
            ((if activeHigh then 0 else (residue a.1.1).val) + a.2.1.val * N) bg))
    let ψ := idealCosetKet activeHigh dim bits cm N pBase wBase EW g ℓ m d bg hg
    c_eval (giqftCom dim we EW nm (ℓ + m)) (ψ * ψᴴ) =
      superOf dim ((pairs.product Finset.univ).product Finset.univ)
        (fun a ↦ α a.1.1 a.1.2 / (2 ^ cm : Nat)) basis := by
  intro pairs residue α basis ψ
  rw [c_eval_giqftCom, FormalRV.QParamSpec.BasisTransport.superOf_eq_ket]
  have hket := parsed_matrix_uniform_coset_family dim we EW nm ℓ m cm
    (fun a b ij ↦ writeBits (strideWires wBase 1 bits)
      ((if activeHigh then (residue (a, b)).val else 0) + ij.2.val * N)
      (writeBits (strideWires pBase 1 bits)
        ((if activeHigh then 0 else (residue (a, b)).val) + ij.1.val * N) bg))
    hwe hna hmod hsize hℓ hfit
  convert congrArg (fun v ↦ v * vᴴ) hket using 1
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ψ, idealCosetKet, residue]

/-- The actual maintained IQFT command has the EH Born probability on the reference
input with TWO finite cosets. Preparing this input by the approximate arithmetic program
is a separate obligation; the output distribution is proved here, never assumed. -/
theorem parsed_iqft_coset_probability (activeHigh : Bool)
    (dim bits cm N pBase wBase EW we nm g ℓ m d : Nat) [NeZero N]
    (bg : Nat → Bool) (hg : g.Coprime N) (hN : 1 < N) (hd : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hsep : pBase + bits ≤ wBase) (hbefore : wBase + bits ≤ EW)
    (hfit : EW + ((ℓ + m) + ℓ) ≤ dim) (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (hwe : 0 < we) (hna : 0 < ℓ + m) (hmod : (ℓ + m) % we = 0)
    (hsize : nm * we = (ℓ + m) + ℓ) (hℓ : 0 < ℓ)
    (out : Fin (2 ^ ((ℓ + m) + ℓ))) :
    let ψ := idealCosetKet activeHigh dim bits cm N pBase wBase EW g ℓ m d bg hg
    bandReadsProb dim ((List.range ((ℓ + m) + ℓ)).map (fun i ↦ EW + i)) out.val
        (c_eval (giqftCom dim we EW nm (ℓ + m)) (ψ * ψᴴ)) =
      ((ehProb ℓ m d (out.val % 2 ^ (ℓ + m)) (out.val / 2 ^ (ℓ + m)) : ℝ) : ℂ) := by
  dsimp only
  rw [parsed_iqft_coset_output activeHigh dim bits cm N pBase wBase EW we nm g ℓ m d
    bg hg hfit hwe hna hmod hsize hℓ]
  exact modular_coset_spectrum_probability activeHigh dim bits cm N pBase wBase EW
    g ℓ m d bg hg hN hd hguard hsep hbefore hfit hcap out

#verify_clean packedOutputEquiv_values
#verify_clean parsed_matrix_uniform_fourier_packed
#verify_clean parsed_matrix_uniform_coset_family
#verify_clean coset_spectrum_probability
#verify_clean modular_residue_fibres
#verify_clean modular_coset_spectrum_probability
#verify_clean parsed_iqft_coset_output
#verify_clean parsed_iqft_coset_probability

end FormalRV.Audit.GidneyEkera2021.HoareCosetIQFT
