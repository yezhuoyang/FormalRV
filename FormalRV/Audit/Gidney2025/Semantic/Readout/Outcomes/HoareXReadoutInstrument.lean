import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutCore
import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute
import FormalRV.QParam.Ex1_HBandWires
import FormalRV.QParamSpec.Basis.Readout.ExpMeasureReadout

/-!
# Record-dependent phases of the X-readout loop

This module gives the exact record-dependent phases of the existing X-readout loop: the branch label
`branch` and phase `phase` of a recorded word, their step laws (`branch_succ`, `phase_succ_true`), each
record word's equal weight on a fixed data word including spectator cross terms (`pair_probability`), and
uniform readout on every matrix supported on the source's fixed-word input cells (`probability_on_cells`).
`HoareXReadoutOutcomes` derives the uniform Born column from this channel proof. The source's fixed-word row
does not characterize the readout's action on coherent data words.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareXReadoutInstrument

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParam.Ex1W
open HoareReadoutContracts
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisReadoutEvent
open FormalRV.QParamSpec.BasisExpMeasureReadout FormalRV.QParamSpec.BasisFourierReadout
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.SeqBasisWriter
open Matrix

/-- The maintained band writer commutes with an update outside its band. -/
theorem bandOverW_update (f : BasisFn) (wire : Nat → Nat) (n m q : Nat) (b : Bool)
    (hq : ∀ i < n, q ≠ wire i) :
    update (bandOverW f wire n m) q b = bandOverW (update f q b) wire n m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bandOverW_succ, update_comm _ _ _ _ _ (Ne.symm (hq n (by omega))),
      ih (fun i hi ↦ hq i (by omega)), bandOverW_succ]

def branch (base stride cb n m : Nat) (f : BasisFn) : BasisFn :=
  bandOverW (bandOverW f (fun k ↦ base + stride * k) n 0) (fun k ↦ cb + k) n m

noncomputable def phase (base stride n m : Nat) (f : BasisFn) : ℂ :=
  ∏ k ∈ Finset.range n, if m.testBit k then (if f (base + stride * k) then -1 else 1) else 1

theorem branch_data_above (base stride cb n N m i : Nat) (f : BasisFn)
    (hst : 0 < stride) (hn : n ≤ i) (hi : i < N)
    (hsep : ∀ a b, a < N → b < N → base + stride * a ≠ cb + b) :
    branch base stride cb n m f (base + stride * i) = f (base + stride * i) := by
  rw [branch, bandOverW_off _ _ _ _ _ (fun j hj ↦ hsep i j hi (by omega))]
  apply bandOverW_off
  intro j hj he
  have := Nat.eq_of_mul_eq_mul_left hst (Nat.add_left_cancel he)
  omega

theorem branch_record_above (base stride cb n N m i : Nat) (f : BasisFn)
    (hn : n ≤ i) (hi : i < N)
    (hsep : ∀ a b, a < N → b < N → base + stride * a ≠ cb + b) :
    branch base stride cb n m f (cb + i) = f (cb + i) := by
  rw [branch, bandOverW_off _ _ _ _ _ (by intro j hj; omega)]
  exact bandOverW_off _ _ _ _ _ (fun j hj ↦ Ne.symm (hsep j i (by omega) hi))

theorem branch_succ (base stride cb n m : Nat) (f : BasisFn) (hm : m < 2 ^ n)
    (hsep : ∀ j < n, base + stride * n ≠ cb + j) (b : Bool) :
    update (update (branch base stride cb n m f) (base + stride * n) false) (cb + n) b =
      branch base stride cb (n + 1) (if b then 2 ^ n + m else m) f := by
  rw [branch, bandOverW_update _ _ n m _ false hsep]
  have hz : update (bandOverW f (fun k ↦ base + stride * k) n 0)
      (base + stride * n) false = bandOverW f (fun k ↦ base + stride * k) (n + 1) 0 := by
    rw [bandOverW_succ, Nat.zero_testBit]
  rw [hz]
  cases b
  · exact bandOverW_snoc_false _ _ n m hm
  · exact bandOverW_snoc_true _ _ n m hm

theorem phase_succ_false (base stride n m : Nat) (f : BasisFn) (hm : m < 2 ^ n) :
    phase base stride (n + 1) m f = phase base stride n m f := by
  simp only [phase, Finset.prod_range_succ, Nat.testBit_lt_two_pow hm,
    Bool.false_eq_true, if_false, mul_one]

theorem phase_succ_true (base stride n m : Nat) (f : BasisFn) (hm : m < 2 ^ n) :
    phase base stride (n + 1) (2 ^ n + m) f =
      phase base stride n m f * (if f (base + stride * n) then -1 else 1) := by
  rw [phase, Finset.prod_range_succ, Nat.testBit_two_pow_add_eq,
    Nat.testBit_lt_two_pow hm, Bool.not_false]
  simp only [if_true]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hk)]

theorem phase_star (base stride n m : Nat) (f : BasisFn) :
    star (phase base stride n m f) = phase base stride n m f := by
  simp only [phase, star_prod]
  apply Finset.prod_congr rfl
  intro k _
  cases m.testBit k <;> cases f (base + stride * k) <;> simp

/-- Reuse the existing recorded release rule with identity phase correction. -/
theorem cell_pair (dim base stride cb k : Nat)
    (hq : base + stride * k < dim) (hr : cb + k < dim)
    (hqr : base + stride * k ≠ cb + k) (f g : BasisFn)
    (hf : f (cb + k) = false) (hg : g (cb + k) = false) :
    c_eval (mxCell dim base stride cb k) (outerOf dim f g) =
      (1 / 2 : ℂ) • outerOf dim
        (update (update f (base + stride * k) false) (cb + k) false)
        (update (update g (base + stride * k) false) (cb + k) false) +
      (((if f (base + stride * k) then (-1 : ℂ) else 1) *
          (if g (base + stride * k) then (-1 : ℂ) else 1)) * (1 / 2)) • outerOf dim
        (update (update f (base + stride * k) false) (cb + k) true)
        (update (update g (base + stride * k) false) (cb + k) true) := by
  have h := phaseRelease_pair dim _ _ hq hr hqr .cskip (fun _ ↦ 1)
    (fun _ _ ↦ by simp) f g hf hg
  simpa only [star_one, one_mul, mul_one] using h

/-- The exact classical-quantum output, including every cross term and recorded sign.
The proof is the canonical range rule over the existing source-lowered cells. -/
theorem chain_pair (dim W base stride cb : Nat) (hst : 0 < stride)
    (hdata : ∀ k < W, base + stride * k < dim) (hrec : cb + W ≤ dim)
    (hsep : ∀ a b, a < W → b < W → base + stride * a ≠ cb + b)
    (f g : BasisFn) (hf : ∀ k < W, f (cb + k) = false)
    (hg : ∀ k < W, g (cb + k) = false) :
    c_eval (mxChain dim base stride cb W) (outerOf dim f g) =
      (1 / 2 : ℂ) ^ W • ∑ m ∈ Finset.range (2 ^ W),
        (phase base stride W m f * phase base stride W m g) •
          outerOf dim (branch base stride cb W m f) (branch base stride cb W m g) := by
  let σ : Nat → DensityMat dim := fun n ↦ (1 / 2 : ℂ) ^ n •
    ∑ m ∈ Finset.range (2 ^ n), (phase base stride n m f * phase base stride n m g) •
      outerOf dim (branch base stride cb n m f) (branch base stride cb n m g)
  have hstep : ∀ n, n < W → Triple (fun ρ ↦ ρ = σ n) (mxCell dim base stride cb n)
      (fun ρ ↦ ρ = σ (n + 1)) := by
    intro n hn
    apply Triple.exactState
    dsimp only [σ]
    rw [c_eval_smul, c_eval_finset_sum]
    have hc (m : Nat) (hm : m ∈ Finset.range (2 ^ n)) := cell_pair dim base stride cb n
      (hdata n hn) (by omega) (hsep n n hn hn)
      (branch base stride cb n m f) (branch base stride cb n m g)
      ((branch_record_above base stride cb n W m n f le_rfl hn hsep).trans (hf n hn))
      ((branch_record_above base stride cb n W m n g le_rfl hn hsep).trans (hg n hn))
    have he (m : Nat) (hm : m ∈ Finset.range (2 ^ n)) :
        c_eval (mxCell dim base stride cb n)
          ((phase base stride n m f * phase base stride n m g) •
            outerOf dim (branch base stride cb n m f) (branch base stride cb n m g)) =
          (1 / 2 : ℂ) •
            ((phase base stride (n + 1) m f * phase base stride (n + 1) m g) •
              outerOf dim (branch base stride cb (n + 1) m f)
                (branch base stride cb (n + 1) m g) +
             (phase base stride (n + 1) (2 ^ n + m) f *
                phase base stride (n + 1) (2 ^ n + m) g) •
              outerOf dim (branch base stride cb (n + 1) (2 ^ n + m) f)
                (branch base stride cb (n + 1) (2 ^ n + m) g)) := by
      have hmn := Finset.mem_range.mp hm
      rw [c_eval_smul, hc m hm, branch_data_above base stride cb n W m n f hst le_rfl hn hsep,
        branch_data_above base stride cb n W m n g hst le_rfl hn hsep,
        branch_succ base stride cb n m f hmn (fun j hj ↦ hsep n j hn (by omega)) false,
        branch_succ base stride cb n m g hmn (fun j hj ↦ hsep n j hn (by omega)) false,
        branch_succ base stride cb n m f hmn (fun j hj ↦ hsep n j hn (by omega)) true,
        branch_succ base stride cb n m g hmn (fun j hj ↦ hsep n j hn (by omega)) true,
        phase_succ_false base stride n m f hmn, phase_succ_false base stride n m g hmn,
        phase_succ_true base stride n m f hmn, phase_succ_true base stride n m g hmn]
      simp only [Bool.false_eq_true, if_false, if_true, smul_add, smul_smul]
      congr 1 <;> congr 1 <;> ring
    rw [Finset.sum_congr rfl he, ← Finset.smul_sum, Finset.sum_add_distrib,
      smul_smul, ← pow_succ]
    congr 1
    rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by omega, Finset.sum_range_add]
  have hh := Triple.range (mxCell dim base stride cb) (fun n ρ ↦ ρ = σ n) W hstep
  rw [← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl] at hh
  exact hh (outerOf dim f g) (by simp [σ, phase, branch, bandOverW])

/-- Finite coherent inputs retain their spectator correlations in each recorded branch. -/
theorem chain_family (dim W base stride cb : Nat) (hst : 0 < stride)
    (hdata : ∀ k < W, base + stride * k < dim) (hrec : cb + W ≤ dim)
    (hsep : ∀ a b, a < W → b < W → base + stride * a ≠ cb + b)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (f : ι → BasisFn)
    (hf : ∀ a ∈ S, ∀ k < W, f a (cb + k) = false) :
    c_eval (mxChain dim base stride cb W) (superOf dim S α f) =
      (1 / 2 : ℂ) ^ W • ∑ m ∈ Finset.range (2 ^ W),
        superOf dim S (fun a ↦ α a * phase base stride W m (f a))
          (fun a ↦ branch base stride cb W m (f a)) := by
  have hc : c_eval (mxChain dim base stride cb W) (superOf dim S α f) =
      ∑ a ∈ S, ∑ b ∈ S, (α a * star (α b)) • ((1 / 2 : ℂ) ^ W •
        ∑ m ∈ Finset.range (2 ^ W),
          (phase base stride W m (f a) * phase base stride W m (f b)) •
            outerOf dim (branch base stride cb W m (f a))
              (branch base stride cb W m (f b))) := by
    simp only [superOf, c_eval_finset_sum, c_eval_smul]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [chain_pair dim W base stride cb hst hdata hrec hsep _ _ (hf a ha) (hf b hb)]
  rw [hc]
  simp only [superOf, Finset.smul_sum, smul_smul, StarMul.star_mul, phase_star]
  simp_rw [Finset.sum_comm (s := S) (t := Finset.range (2 ^ W))]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  congr 1
  ring

theorem phase_square (base stride W m : Nat) (f : BasisFn) :
    phase base stride W m f * phase base stride W m f = 1 := by
  rw [phase, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k hk
  cases m.testBit k <;> cases f (base + stride * k) <;> norm_num

theorem branch_record (base stride cb W m : Nat) (f : BasisFn) (k : Nat) (hk : k < W) :
    branch base stride cb W m f (cb + k) = m.testBit k :=
  bandOverW_at _ _ _ _ _ hk (fun _ _ _ _ h ↦ Nat.add_left_cancel h)

theorem branch_off (base stride cb W m q : Nat) (f : BasisFn)
    (hd : ∀ k < W, q ≠ base + stride * k) (hr : ∀ k < W, q ≠ cb + k) :
    branch base stride cb W m f q = f q := by
  rw [branch, bandOverW_off _ _ _ _ _ hr, bandOverW_off _ _ _ _ _ hd]

theorem branch_data (base stride cb W m : Nat) (f : BasisFn) (hst : 0 < stride)
    (hsep : ∀ a b, a < W → b < W → base + stride * a ≠ cb + b)
    (k : Nat) (hk : k < W) : branch base stride cb W m f (base + stride * k) = false := by
  rw [branch, bandOverW_off _ _ _ _ _ (fun j hj ↦ hsep k j hk hj),
    bandOverW_at _ _ _ _ _ hk (fun a b _ _ h ↦
      Nat.eq_of_mul_eq_mul_left hst (Nat.add_left_cancel h)), Nat.zero_testBit]

/-- Erasing equal input words preserves equality of the physical spectator labels. -/
theorem branch_index_iff (dim base stride cb W m : Nat) (f g : BasisFn)
    (hst : 0 < stride)
    (hsep : ∀ a b, a < W → b < W → base + stride * a ≠ cb + b)
    (hd : ∀ k < W, f (base + stride * k) = g (base + stride * k))
    (hr : ∀ k < W, f (cb + k) = g (cb + k)) :
    funbool_to_nat dim (branch base stride cb W m f) =
        funbool_to_nat dim (branch base stride cb W m g) ↔
      funbool_to_nat dim f = funbool_to_nat dim g := by
  constructor <;> intro he
  all_goals
    have he' := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim _ _ he
    apply funbool_to_nat_congr
    intro q hq
    by_cases hD : ∃ k < W, q = base + stride * k
    · obtain ⟨k, hk, rfl⟩ := hD
      first | exact hd k hk | rw [branch_data _ _ _ _ _ _ hst hsep k hk,
        branch_data _ _ _ _ _ _ hst hsep k hk]
    by_cases hR : ∃ k < W, q = cb + k
    · obtain ⟨k, hk, rfl⟩ := hR
      first | exact hr k hk | rw [branch_record _ _ _ _ _ _ k hk,
        branch_record _ _ _ _ _ _ k hk]
    have hd' : ∀ k < W, q ≠ base + stride * k := fun k hk he ↦ hD ⟨k, hk, he⟩
    have hr' : ∀ k < W, q ≠ cb + k := fun k hk he ↦ hR ⟨k, hk, he⟩
    simpa only [branch_off _ _ _ _ _ _ _ hd' hr'] using he' q hq

/-- Each record word has equal weight on a fixed data word, including spectator cross terms. -/
theorem pair_probability (dim W base stride cb m : Nat) (hm : m < 2 ^ W)
    (hst : 0 < stride) (hdata : ∀ k < W, base + stride * k < dim)
    (hrec : cb + W ≤ dim)
    (hsep : ∀ a b, a < W → b < W → base + stride * a ≠ cb + b)
    (f g : BasisFn) (hf : ∀ k < W, f (cb + k) = false)
    (hg : ∀ k < W, g (cb + k) = false)
    (hd : ∀ k < W, f (base + stride * k) = g (base + stride * k)) :
    bandReadsProb dim (strideWires cb 1 W) m
      (c_eval (mxChain dim base stride cb W) (outerOf dim f g)) =
      (1 / 2 : ℂ) ^ W * Matrix.trace (outerOf dim f g) := by
  have hphase (r : Nat) : phase base stride W r f = phase base stride W r g := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [hd k (Finset.mem_range.mp hk)]
  rw [chain_pair dim W base stride cb hst hdata hrec hsep f g hf hg]
  simp only [bandReadsProb, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  have hterm (r : Nat) (hr : r ∈ Finset.range (2 ^ W)) :
      (phase base stride W r f * phase base stride W r g) *
        bandReadsProb dim (strideWires cb 1 W) m
          (outerOf dim (branch base stride cb W r f) (branch base stride cb W r g)) =
      if r = m then Matrix.trace (outerOf dim f g) else 0 := by
    rw [hphase, phase_square, one_mul, bandReadsProb_outerOf]
    · have hp : (∀ p ∈ (strideWires cb 1 W).zipIdx,
          branch base stride cb W r f p.1 = m.testBit p.2) ↔ r = m := by
        simp only [strideWires, Nat.one_mul, window_pattern_iff]
        constructor
        · intro hb
          apply Nat.eq_of_testBit_eq
          intro k
          by_cases hk : k < W
          · simpa only [branch_record _ _ _ _ _ _ k hk] using hb k hk
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Finset.mem_range.mp hr)
                (Nat.pow_le_pow_right (by decide) (by omega))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hm
                (Nat.pow_le_pow_right (by decide) (by omega)))]
        · intro he; subst r; exact fun k hk ↦ branch_record _ _ _ _ _ _ k hk
      simp only [hp, branch_index_iff dim base stride cb W r f g hst hsep hd
        (fun k hk ↦ (hf k hk).trans (hg k hk).symm), FormalRV.Shor.ProgramAdapters.CircBornRail.trace_outerOf_delta]
      split_ifs <;> simp_all
    · intro q hq
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      have := List.mem_range.mp hk
      simp only [Nat.one_mul] at *
      omega
  change (∑ r ∈ Finset.range (2 ^ W), _ * bandReadsProb dim _ m _) = _
  rw [Finset.sum_congr rfl hterm]
  simp [hm]

/-- Uniform readout on every matrix supported on the source's fixed-word input cells.
The trace factor makes the statement valid before normalization as well. -/
theorem probability_on_cells (v : String → Nat) (hg : Geometry v) (x m : Nat)
    (hm : m < 2 ^ v "W") (ρ : DensityMat (v "dim"))
    (hin : satCells (v "dim") (zeroBandCells (v "cb") (v "W") ++ dataCells v x) ρ) :
    bandReadsProb (v "dim") (strideWires (v "cb") 1 (v "W")) m
      (c_eval (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) ρ) =
      (1 / 2 : ℂ) ^ v "W" * Matrix.trace ρ := by
  let L := zeroBandCells (v "cb") (v "W") ++ dataCells v x
  have hL : ∀ p ∈ L, p.1 < v "dim" := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp <;>
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp <;> rw [List.mem_range] at hk
    · have := hg.record_fit; dsimp only; omega
    · exact hg.data_fit k hk
  have hpair (f g : BasisFn) (hf : ∀ p ∈ L, f p.1 = p.2)
      (hgf : ∀ p ∈ L, g p.1 = p.2) :=
    pair_probability (v "dim") (v "W") (v "base") (v "stride") (v "cb") m hm
      hg.stride_pos hg.data_fit hg.record_fit hg.separated f g
      (fun k hk ↦ hf _ (List.mem_append_left _
        (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))
      (fun k hk ↦ hgf _ (List.mem_append_left _
        (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))
      (fun k hk ↦ (hf _ (List.mem_append_right _
        (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))).trans
          (hgf _ (List.mem_append_right _
            (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))).symm)
  conv_lhs => rw [expand_outerOf (v "dim") ρ]
  conv_rhs => rw [expand_outerOf (v "dim") ρ]
  simp only [c_eval_finset_sum, c_eval_smul, bandReadsProb, Matrix.mul_sum,
    Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, Finset.mul_sum, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : cellsInd L (labelOf (v "dim") i) = 1 ∧
      cellsInd L (labelOf (v "dim") j) = 1
  · change ρ i j * bandReadsProb _ _ _ _ = _
    rw [hpair _ _ ((cellsInd_eq_one_iff _ _).mp hij.1)
      ((cellsInd_eq_one_iff _ _).mp hij.2)]
    ring
  · have he := entries_of_stab (v "dim") _ _
      (cellsProj_mul_f_to_vec (v "dim") L hL) ρ hin i j
    rw [star_cellsInd] at he
    have hz : ρ i j = 0 := by
      rcases not_and_or.mp hij with hi | hj
      · rw [cellsInd_eq_zero_of_ne_one _ _ hi, zero_mul, zero_mul] at he
        exact he
      · rw [cellsInd_eq_zero_of_ne_one _ _ hj, mul_zero, zero_mul] at he
        exact he
    simp only [hz, zero_mul, mul_zero]

#verify_clean bandOverW_update
#verify_clean branch_data_above
#verify_clean branch_record_above
#verify_clean branch_succ
#verify_clean phase_succ_false
#verify_clean phase_succ_true
#verify_clean phase_star
#verify_clean cell_pair
#verify_clean chain_pair
#verify_clean chain_family
#verify_clean phase_square
#verify_clean branch_record
#verify_clean branch_off
#verify_clean branch_data
#verify_clean branch_index_iff
#verify_clean pair_probability
#verify_clean probability_on_cells

end FormalRV.Audit.Gidney2025.HoareXReadoutInstrument
