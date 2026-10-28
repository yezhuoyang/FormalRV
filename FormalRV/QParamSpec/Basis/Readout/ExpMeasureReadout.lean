import FormalRV.QParamSpec.Hoare.Measure.ExpMeasure
import FormalRV.QParamSpec.Basis.Readout.FourierReadout
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Basis.BasisAct

/-!
# Born readout through the exponent-measurement loop

This module transports Born readout through the existing exponent-measurement loop, reusing its canonical
coherent pair action. `emFold_read_bits` and `emFold_index_iff` describe the classical fold, which copies
the source bits into both destination bands, and `emLoop_bandReadsProb_pair`,
`emLoop_bandReadsProb_superposition` and `emLoop_bandReadsProb_pure_sum` transfer each band's Born
probability to its records, including all off-diagonal terms. Clean record and copy bands are explicit;
surrounding registers and the measured input may be entangled.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisExpMeasureReadout

open scoped BigOperators Classical
open Matrix
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisMeasBasis
open FormalRV.QParamSpec.BasisFourierReadout
open FormalRV.QParamSpec.BasisReadoutEvent
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail

/-- The existing fold clears its source and copies its bits into both destination bands. -/
theorem emFold_read_bits (EW CB RB n : Nat)
    (hEC : ∀ a b, a < n → b < n → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < n → b < n → RB + a ≠ CB + b)
    (hER : ∀ a b, a < n → b < n → EW + a ≠ RB + b)
    (f : Nat → Bool) (hR : ∀ i < n, f (RB + i) = false)
    (hC : ∀ i < n, f (CB + i) = false) (i : Nat) (hi : i < n) :
    emFold EW CB RB n f (EW + i) = false ∧
      emFold EW CB RB n f (RB + i) = f (EW + i) ∧
      emFold EW CB RB n f (CB + i) = f (EW + i) := by
  have hb := emFold_bands EW CB RB n (bitWord (fun j ↦ f (EW + j)) n) f hEC hRC hER
    (fun j hj ↦ (testBit_bitWord (fun k ↦ f (EW + k)) n j hj).symm) hR hC n le_rfl i hi
  simpa only [if_pos hi, testBit_bitWord _ n i hi] using hb

/-- With fresh destinations, the classical basis action retains the entire original
physical label. This does not assert that measurement retains quantum coherence. -/
theorem emFold_index_iff (dim EW CB RB n : Nat)
    (hE : EW + n ≤ dim) (hC : CB + n ≤ dim)
    (hEC : ∀ a b, a < n → b < n → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < n → b < n → RB + a ≠ CB + b)
    (hER : ∀ a b, a < n → b < n → EW + a ≠ RB + b)
    (f g : Nat → Bool)
    (hfR : ∀ i < n, f (RB + i) = false) (hfC : ∀ i < n, f (CB + i) = false)
    (hgR : ∀ i < n, g (RB + i) = false) (hgC : ∀ i < n, g (CB + i) = false) :
    funbool_to_nat dim (emFold EW CB RB n f) = funbool_to_nat dim (emFold EW CB RB n g) ↔
      funbool_to_nat dim f = funbool_to_nat dim g := by
  have hfb := emFold_read_bits EW CB RB n hEC hRC hER f hfR hfC
  have hgb := emFold_read_bits EW CB RB n hEC hRC hER g hgR hgC
  constructor
  · intro h
    have he := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim _ _ h
    apply funbool_to_nat_congr
    intro w hw
    by_cases hEW : ∃ i < n, w = EW + i
    · obtain ⟨i, hi, rfl⟩ := hEW
      exact (hfb i hi).2.2.symm.trans ((he (CB + i) (by omega)).trans (hgb i hi).2.2)
    by_cases hCW : ∃ i < n, w = CB + i
    · obtain ⟨i, hi, rfl⟩ := hCW
      rw [hfC i hi, hgC i hi]
    by_cases hRW : ∃ i < n, w = RB + i
    · obtain ⟨i, hi, rfl⟩ := hRW
      rw [hfR i hi, hgR i hi]
    have hoff : ∀ i < n, w ≠ EW + i ∧ w ≠ CB + i ∧ w ≠ RB + i := by
      intro i hi
      exact ⟨fun h ↦ hEW ⟨i, hi, h⟩, fun h ↦ hCW ⟨i, hi, h⟩,
        fun h ↦ hRW ⟨i, hi, h⟩⟩
    simpa only [emFold_off EW CB RB n f w hoff n le_rfl,
      emFold_off EW CB RB n g w hoff n le_rfl] using he w hw
  · intro h
    have he := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim _ _ h
    apply funbool_to_nat_congr
    intro w hw
    by_cases hEW : ∃ i < n, w = EW + i
    · obtain ⟨i, hi, rfl⟩ := hEW
      rw [(hfb i hi).1, (hgb i hi).1]
    by_cases hCW : ∃ i < n, w = CB + i
    · obtain ⟨i, hi, rfl⟩ := hCW
      rw [(hfb i hi).2.2, (hgb i hi).2.2]
      exact he _ (by omega)
    by_cases hRW : ∃ i < n, w = RB + i
    · obtain ⟨i, hi, rfl⟩ := hRW
      rw [(hfb i hi).2.1, (hgb i hi).2.1]
      exact he _ (by omega)
    have hoff : ∀ i < n, w ≠ EW + i ∧ w ≠ CB + i ∧ w ≠ RB + i := by
      intro i hi
      exact ⟨fun h ↦ hEW ⟨i, hi, h⟩, fun h ↦ hCW ⟨i, hi, h⟩,
        fun h ↦ hRW ⟨i, hi, h⟩⟩
    rw [emFold_off EW CB RB n f w hoff n le_rfl,
      emFold_off EW CB RB n g w hoff n le_rfl]
    exact he w hw

/-- The existing band probability of a single cross term keeps exactly the matching
left label with equal physical basis indices. -/
theorem bandReadsProb_outerOf (dim : Nat) (ws : List Nat) (v : Nat)
    (f g : Nat → Bool) (hw : ∀ w ∈ ws, w < dim) :
    bandReadsProb dim ws v (outerOf dim f g) =
      if (∀ p ∈ ws.zipIdx, f p.1 = Nat.testBit v p.2) ∧
        funbool_to_nat dim f = funbool_to_nat dim g then 1 else 0 := by
  rw [bandReadsProb, bandProj_mul_outerOf dim ws (Nat.testBit v) f g hw]
  by_cases hp : ∀ p ∈ ws.zipIdx, f p.1 = Nat.testBit v p.2
  · rw [if_pos hp, FormalRV.Shor.ProgramAdapters.CircBornRail.trace_outerOf_delta]
    by_cases he : funbool_to_nat dim f = funbool_to_nat dim g
    · rw [if_pos he, if_pos ⟨hp, he⟩]
    · rw [if_neg he, if_neg (fun h ↦ he h.2)]
  · rw [if_neg hp, Matrix.trace_zero, if_neg (fun h ↦ hp h.1)]

/-- The actual exponent-measurement loop transfers each band's Born probability to
its records. This includes every off-diagonal matrix term, not only basis inputs. -/
theorem emLoop_bandReadsProb_pair (dim EW CB RB n v : Nat)
    (hE : EW + n ≤ dim) (hC : CB + n ≤ dim) (hR : RB + n ≤ dim)
    (hEC : ∀ a b, a < n → b < n → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < n → b < n → RB + a ≠ CB + b)
    (hER : ∀ a b, a < n → b < n → EW + a ≠ RB + b)
    (f g : Nat → Bool)
    (hfR : ∀ i < n, f (RB + i) = false) (hfC : ∀ i < n, f (CB + i) = false)
    (hgR : ∀ i < n, g (RB + i) = false) (hgC : ∀ i < n, g (CB + i) = false) :
    bandReadsProb dim ((List.range n).map (fun i ↦ CB + i)) v
      (c_eval ((List.range n).foldl
        (fun acc i ↦ Com.useq acc (emCellCom dim (EW + i) (CB + i) (RB + i))) Com.cskip)
        (outerOf dim f g)) =
      bandReadsProb dim ((List.range n).map (fun i ↦ EW + i)) v (outerOf dim f g) := by
  have hw (base : Nat) (hb : base + n ≤ dim) :
      ∀ w ∈ ((List.range n).map (fun i ↦ base + i)), w < dim := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hi
    omega
  rw [emLoop_pair dim EW CB RB n (fun i hi ↦ by omega) (fun i hi ↦ by omega)
    (fun i hi ↦ by omega) hEC hRC hER f g hfC hgC]
  simp only [bandReadsProb, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  change _ * bandReadsProb dim _ v (outerOf dim _ _) = bandReadsProb dim _ v (outerOf dim f g)
  rw [bandReadsProb_outerOf dim _ v _ _ (hw CB hC),
    bandReadsProb_outerOf dim _ v f g (hw EW hE)]
  have hpattern : (∀ p ∈ ((List.range n).map (fun i ↦ CB + i)).zipIdx,
      emFold EW CB RB n f p.1 = Nat.testBit v p.2) ↔
      (∀ p ∈ ((List.range n).map (fun i ↦ EW + i)).zipIdx,
        f p.1 = Nat.testBit v p.2) := by
    rw [window_pattern_iff, window_pattern_iff]
    constructor
    · intro h i hi
      rw [← (emFold_read_bits EW CB RB n hEC hRC hER f hfR hfC i hi).2.2]
      exact h i hi
    · intro h i hi
      rw [(emFold_read_bits EW CB RB n hEC hRC hER f hfR hfC i hi).2.2]
      exact h i hi
  have hindex := emFold_index_iff dim EW CB RB n hE hC hEC hRC hER f g hfR hfC hgR hgC
  by_cases heq : funbool_to_nat dim f = funbool_to_nat dim g
  · have hsame : ∀ i < n, f (EW + i) = g (EW + i) := by
      intro i hi
      exact FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim f g heq _ (by omega)
    rw [if_pos hsame, one_mul]
    congr 1
    exact propext (and_congr hpattern hindex)
  · have hne : funbool_to_nat dim (emFold EW CB RB n f) ≠
        funbool_to_nat dim (emFold EW CB RB n g) := fun h ↦ heq (hindex.mp h)
    simp only [hne, heq, and_false, if_false, mul_zero]

/-- Exact Born transport for arbitrary coherent finite families, including the two
coset indices, modular labels, and every other background register. -/
theorem emLoop_bandReadsProb_superposition (dim EW CB RB n v : Nat)
    (hE : EW + n ≤ dim) (hC : CB + n ≤ dim) (hR : RB + n ≤ dim)
    (hEC : ∀ a b, a < n → b < n → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < n → b < n → RB + a ≠ CB + b)
    (hER : ∀ a b, a < n → b < n → EW + a ≠ RB + b)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (hcleanR : ∀ a ∈ S, ∀ i < n, F a (RB + i) = false)
    (hcleanC : ∀ a ∈ S, ∀ i < n, F a (CB + i) = false) :
    bandReadsProb dim ((List.range n).map (fun i ↦ CB + i)) v
      (c_eval ((List.range n).foldl
        (fun acc i ↦ Com.useq acc (emCellCom dim (EW + i) (CB + i) (RB + i))) Com.cskip)
        (superOf dim S α F)) =
      bandReadsProb dim ((List.range n).map (fun i ↦ EW + i)) v (superOf dim S α F) := by
  simp only [superOf, c_eval_finset_sum, c_eval_smul, bandReadsProb,
    Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  congr 1
  exact emLoop_bandReadsProb_pair dim EW CB RB n v hE hC hR hEC hRC hER (F a) (F b)
    (hcleanR a ha) (hcleanC a ha) (hcleanR b hb) (hcleanC b hb)

/-- The same statement on the existing pure density of a finite vector sum. -/
theorem emLoop_bandReadsProb_pure_sum (dim EW CB RB n v : Nat)
    (hE : EW + n ≤ dim) (hC : CB + n ≤ dim) (hR : RB + n ≤ dim)
    (hEC : ∀ a b, a < n → b < n → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < n → b < n → RB + a ≠ CB + b)
    (hER : ∀ a b, a < n → b < n → EW + a ≠ RB + b)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (hcleanR : ∀ a ∈ S, ∀ i < n, F a (RB + i) = false)
    (hcleanC : ∀ a ∈ S, ∀ i < n, F a (CB + i) = false) :
    let ψ := ∑ a ∈ S, α a • f_to_vec dim (F a)
    bandReadsProb dim ((List.range n).map (fun i ↦ CB + i)) v
      (c_eval ((List.range n).foldl
        (fun acc i ↦ Com.useq acc (emCellCom dim (EW + i) (CB + i) (RB + i))) Com.cskip)
        (ψ * ψᴴ)) =
      bandReadsProb dim ((List.range n).map (fun i ↦ EW + i)) v (ψ * ψᴴ) := by
  simpa only [FormalRV.QParamSpec.BasisTransport.superOf_eq_ket] using
    emLoop_bandReadsProb_superposition dim EW CB RB n v hE hC hR hEC hRC hER S α F
      hcleanR hcleanC

#verify_clean emFold_read_bits
#verify_clean emFold_index_iff
#verify_clean bandReadsProb_outerOf
#verify_clean emLoop_bandReadsProb_pair
#verify_clean emLoop_bandReadsProb_superposition
#verify_clean emLoop_bandReadsProb_pure_sum

end FormalRV.QParamSpec.BasisExpMeasureReadout
