import FormalRV.Audit.IonQ.Semantic.Success.ProgramOracle
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Exact

/-!
# The reading of the work states, from windows exact on part of their inputs

`windowed_controls_good` asks for a linear map that does not increase norms and reads the work
state of every pair of scalars that does not fail as the basis state of its ideal value.  This
module constructs it from a contract of the windows (`Blocks/Exact.ExactWindow`): each Kraus
operator sends an admitted word to a multiple of a word, the coefficient and the rest of the word
depending on the operator only.

* `exists_reading`: vectors whose inner products are those of the basis states of their values
  are read as these basis states by a linear map that does not increase norms (Bessel's
  inequality on one representative a value).
* `workState_exact`: the work state of a pair on which every window is exact is, on each Kraus
  branch, the branch's coefficient on one word.
* `workState_exact_inner`: two such work states have inner product one when the data after the
  windows agree, zero otherwise.
* `exact_controls_good`: the success bound for windows that preserve trace, avoid the readout's
  records, read the exponent wires as controls and are exact on their admitted inputs, when the
  data after the windows determines the group element (`hcurve`) and every pair has an inexact
  window with probability at most `p` over the masks.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.IonQ.Success

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare (krausList ComAvoids)
open FormalRV.Audit.Shared.Semiclassical
open FormalRV.Shor.DiscreteLog
open GEWordContract (Vec word)
open Matrix

/-! ## A reading from inner products -/

open scoped Classical in
/-- **Vectors with the inner products of basis states are read as basis states.**  If the
vectors `g e`, `e ∈ S`, have inner product one when their values agree and zero otherwise, a
linear map that does not increase norms sends each `g e` to the basis state of its value. -/
theorem exists_reading {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X Y : Type*} [Fintype Y] [DecidableEq Y] (g : X → H) (val : X → Y) (S : Set X)
    (hg : ∀ e ∈ S, ∀ e' ∈ S, inner ℂ (g e) (g e') = if val e = val e' then (1 : ℂ) else 0) :
    ∃ T : H →ₗ[ℂ] EuclideanSpace ℂ Y, (∀ x, ‖T x‖ ≤ ‖x‖) ∧
      ∀ e ∈ S, T (g e) = basisState (val e) := by
  have hrep : ∀ y : {y : Y // ∃ e, e ∈ S ∧ val e = y}, ∃ e, e ∈ S ∧ val e = y.val :=
    fun y ↦ y.property
  choose rep hrepS hrepv using hrep
  have hv : Orthonormal ℂ (fun y : {y : Y // ∃ e, e ∈ S ∧ val e = y} ↦ g (rep y)) := by
    rw [orthonormal_iff_ite]
    intro y y'
    rw [hg _ (hrepS y) _ (hrepS y'), hrepv, hrepv]
    by_cases h : y = y'
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (Subtype.ext h'))]
  have hb : Orthonormal ℂ (fun y : {y : Y // ∃ e, e ∈ S ∧ val e = y} ↦
      (basisState y.val : EuclideanSpace ℂ Y)) := by
    rw [orthonormal_iff_ite]
    intro y y'
    rw [basisState_inner]
    by_cases h : y = y'
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (Subtype.ext h'))]
  obtain ⟨T, hTdef⟩ : ∃ T : H →ₗ[ℂ] EuclideanSpace ℂ Y, ∀ x, T x =
      ∑ y : {y : Y // ∃ e, e ∈ S ∧ val e = y}, inner ℂ (g (rep y)) x • basisState y.val :=
    ⟨∑ y : {y : Y // ∃ e, e ∈ S ∧ val e = y},
        ((innerSL ℂ (g (rep y)) : H →L[ℂ] ℂ) : H →ₗ[ℂ] ℂ).smulRight (basisState y.val),
      fun x ↦ by
        simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply]⟩
  refine ⟨T, fun x ↦ ?_, fun e he ↦ ?_⟩
  · have hsq : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : (inner ℂ (T x) (T x) : ℂ) =
          ∑ y : {y : Y // ∃ e, e ∈ S ∧ val e = y},
            (starRingEnd ℂ) (inner ℂ (g (rep y)) x) * inner ℂ (g (rep y)) x := by
        rw [hTdef x]
        exact hb.inner_sum _ _ Finset.univ
      have h2 : ‖T x‖ ^ 2 = ∑ y : {y : Y // ∃ e, e ∈ S ∧ val e = y},
          ‖(inner ℂ (g (rep y)) x : ℂ)‖ ^ 2 := by
        have h3 := inner_self_eq_norm_sq (𝕜 := ℂ) (T x)
        rw [h1, map_sum] at h3
        rw [← h3]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      rw [h2]
      exact hv.sum_inner_products_le x
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rw [hTdef]
    rw [Finset.sum_eq_single (⟨val e, e, he, rfl⟩ : {y : Y // ∃ e, e ∈ S ∧ val e = y})]
    · rw [hg _ (hrepS _) _ he, hrepv, ite_eq_left rfl, one_smul]
    · intro y _ hy
      rw [hg _ (hrepS _) _ he, hrepv, ite_eq_right, zero_smul]
      intro h
      exact hy (Subtype.ext h)
    · intro h
      exact absurd (Finset.mem_univ _) h

/-! ## The work states of the pairs on which every window is exact -/

section Reading

variable {dim xw wE R0 : ℕ}

/-- **The work state of an exact pair**: on each Kraus branch, the branch's coefficient on one
word with clear exponent wires and records, whose data is the data after the windows and whose
rest is the branch's. -/
theorem workState_exact {δ : Type} (n1 n2 : ℕ) (hx : xw + wE ≤ dim)
    (hfit : R0 + (n1 + n2) ≤ dim) (M : ℕ → BaseCom dim) (wid : ℕ → ℕ) (n : ℕ)
    (hpos : blkPos wid n = n1 + n2) (dat : ℕ → δ) (rest : ℕ → ℕ) (Cl : ℕ → ℕ → Prop)
    (G : ℕ → ℕ → δ → Prop) (nx : ℕ → ℕ → δ → δ) (rs : ℕ → Square dim → ℕ → ℕ)
    (cf : ℕ → Square dim → ℂ)
    (hwin : ∀ k < n, ExactWindow dim xw wE R0 (n1 + n2) (M k) (wid k) dat rest (Cl k)
      (Cl (k + 1)) (G k) (nx k) (rs k) (cf k))
    (z0 : ℕ) (hz0 : z0 < 2 ^ dim) (hc0 : blkWord xw wE R0 (n1 + n2) 0 0 z0 = z0)
    (hcl0 : Cl 0 z0) (u0 : ℕ → ℂ) (hu0 : ∀ c < 2 ^ dim, u0 c = if c = z0 then 1 else 0)
    (e : Pair n1 n2) (he : trExact wid G nx (dat z0) n (expWord n1 n2 e)) :
    ∃ zf : Fin (blkBranches M n).length → ℕ,
      (∀ i, zf i < 2 ^ dim ∧ blkWord xw wE R0 (n1 + n2) 0 0 (zf i) = zf i ∧
        dat (zf i) = trData wid nx (dat z0) n (expWord n1 n2 e) ∧
        rest (zf i) = trRest rs (rest z0) (blkBranches M n)[i.val]) ∧
      workState dim xw wE R0 n1 n2 M (fun _ K a ↦ blkBlock dim xw wE R0 (n1 + n2) K a) wid u0 n
          e =
        WithLp.toLp 2 fun p ↦
          if p.2.val = zf p.1 then trCoef cf (blkBranches M n)[p.1.val] else 0 := by
  have hbr : ∀ i : Fin (blkBranches M n).length, ∃ z, z < 2 ^ dim ∧
      blkWord xw wE R0 (n1 + n2) 0 0 z = z ∧
      dat z = trData wid nx (dat z0) n (expWord n1 n2 e) ∧
      rest z = trRest rs (rest z0) (blkBranches M n)[i.val] ∧
      ∀ c < 2 ^ dim, blkU (fun _ K a ↦ blkBlock dim xw wE R0 (n1 + n2) K a) wid u0
        (blkBranches M n)[i.val] (expWord n1 n2 e) c =
          if c = z then trCoef cf (blkBranches M n)[i.val] else 0 := by
    intro i
    obtain ⟨z, hz, hcan, _, hd, hr, hu⟩ := blkU_exact hx hfit M wid n dat rest Cl G nx rs cf hwin
      z0 hz0 hc0 hcl0 u0 hu0 n (le_refl n) (blkBranches M n)[i.val] (List.getElem_mem _)
      (expWord n1 n2 e) (by rw [hpos]; exact expWord_lt n1 n2 e) he
    exact ⟨z, hz, hcan, hd, hr, hu⟩
  choose zf hzf using hbr
  refine ⟨zf, fun i ↦ ⟨(hzf i).1, (hzf i).2.1, (hzf i).2.2.1, (hzf i).2.2.2.1⟩, ?_⟩
  unfold workState
  congr 1
  funext p
  exact blkFold_indicator _ (zf p.1) (hzf p.1).1 (hzf p.1).2.1 _ (hzf p.1).2.2.2.2 p.2.val

/-- The indicator of a word below `2^dim` has mass one. -/
theorem blkMass_indicator (nE z0 : ℕ) (hz0 : z0 < 2 ^ dim)
    (hc0 : blkWord xw wE R0 nE 0 0 z0 = z0) (u0 : ℕ → ℂ)
    (hu0 : ∀ c < 2 ^ dim, u0 c = if c = z0 then 1 else 0) :
    blkMass dim xw wE R0 nE u0 = 1 := by
  unfold blkMass
  rw [Finset.sum_eq_single z0]
  · rw [blkFold_indicator u0 z0 hz0 hc0 1 hu0 z0, ite_eq_left rfl, Complex.normSq_one]
  · intro c _ hc
    rw [blkFold_indicator u0 z0 hz0 hc0 1 hu0 c, ite_eq_right hc, Complex.normSq_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hz0) h

/-- **Two exact pairs' work states**: inner product one when the data after the windows agree,
zero otherwise.  The windows preserve trace, avoid the readout's records and read the exponent
wires as controls; a word with clear exponent wires and records is determined by its data and
its rest (`hinj`). -/
theorem workState_exact_inner {δ : Type} [DecidableEq δ] (n1 n2 : ℕ) (hx : xw + wE ≤ dim)
    (hfit : R0 + (n1 + n2) ≤ dim) (M : ℕ → BaseCom dim) (wid : ℕ → ℕ) (n : ℕ)
    (hpos : blkPos wid n = n1 + n2)
    (hM : ∀ k < n, ∀ ρ, Matrix.trace (c_eval (M k) ρ) = Matrix.trace ρ)
    (hrec : ∀ k < n, ∀ q, R0 ≤ q → q < R0 + (n1 + n2) → ComAvoids q (M k))
    (hexp : ∀ k < n, ∀ q, xw ≤ q → q < xw + wE → ReadsAsControl q (M k))
    (dat : ℕ → δ) (rest : ℕ → ℕ) (Cl : ℕ → ℕ → Prop)
    (G : ℕ → ℕ → δ → Prop) (nx : ℕ → ℕ → δ → δ) (rs : ℕ → Square dim → ℕ → ℕ)
    (cf : ℕ → Square dim → ℂ)
    (hwin : ∀ k < n, ExactWindow dim xw wE R0 (n1 + n2) (M k) (wid k) dat rest (Cl k)
      (Cl (k + 1)) (G k) (nx k) (rs k) (cf k))
    (hinj : ∀ z z', z < 2 ^ dim → z' < 2 ^ dim → blkWord xw wE R0 (n1 + n2) 0 0 z = z →
      blkWord xw wE R0 (n1 + n2) 0 0 z' = z' → dat z = dat z' → rest z = rest z' → z = z')
    (z0 : ℕ) (hz0 : z0 < 2 ^ dim) (hc0 : blkWord xw wE R0 (n1 + n2) 0 0 z0 = z0)
    (hcl0 : Cl 0 z0) (u0 : ℕ → ℂ) (hu0 : ∀ c < 2 ^ dim, u0 c = if c = z0 then 1 else 0)
    (e e' : Pair n1 n2) (he : trExact wid G nx (dat z0) n (expWord n1 n2 e))
    (he' : trExact wid G nx (dat z0) n (expWord n1 n2 e')) :
    inner ℂ
        (workState dim xw wE R0 n1 n2 M (fun _ K a ↦ blkBlock dim xw wE R0 (n1 + n2) K a) wid u0
          n e)
        (workState dim xw wE R0 n1 n2 M (fun _ K a ↦ blkBlock dim xw wE R0 (n1 + n2) K a) wid u0
          n e') =
      if trData wid nx (dat z0) n (expWord n1 n2 e) = trData wid nx (dat z0) n (expWord n1 n2 e')
      then (1 : ℂ) else 0 := by
  obtain ⟨zf, hzf, hw⟩ := workState_exact n1 n2 hx hfit M wid n hpos dat rest Cl G nx rs cf hwin
    z0 hz0 hc0 hcl0 u0 hu0 e he
  obtain ⟨zf', hzf', hw'⟩ := workState_exact n1 n2 hx hfit M wid n hpos dat rest Cl G nx rs cf
    hwin z0 hz0 hc0 hcl0 u0 hu0 e' he'
  -- the inner product of two branch-indicator families
  have hform : ∀ (a b : Fin (blkBranches M n).length → ℕ), (∀ i, a i < 2 ^ dim) →
      inner ℂ
        (WithLp.toLp 2 fun p : Fin (blkBranches M n).length × Fin (2 ^ dim) ↦
          if p.2.val = a p.1 then trCoef cf (blkBranches M n)[p.1.val] else 0 :
            EuclideanSpace ℂ (Fin (blkBranches M n).length × Fin (2 ^ dim)))
        (WithLp.toLp 2 fun p : Fin (blkBranches M n).length × Fin (2 ^ dim) ↦
          if p.2.val = b p.1 then trCoef cf (blkBranches M n)[p.1.val] else 0) =
      ∑ i : Fin (blkBranches M n).length, if a i = b i then
        (starRingEnd ℂ) (trCoef cf (blkBranches M n)[i.val]) *
          trCoef cf (blkBranches M n)[i.val] else 0 := by
    intro a b ha
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (⟨a i, ha i⟩ : Fin (2 ^ dim))]
    · simp only [ite_true]
      by_cases h : a i = b i
      · rw [ite_eq_left h, ite_eq_left h, mul_comm]
      · rw [ite_eq_right h, ite_eq_right h, zero_mul]
    · intro c _ hc
      rw [ite_eq_right (fun h ↦ hc (Fin.ext h)), map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- the coefficients have unit mass
  have hΛ := blk_hyp_of_controls hx hfit M wid n (le_of_eq hpos) hrec hexp
  have hnorm := workState_norm_sq n1 n2 hx hfit M
    (fun _ K a ↦ blkBlock dim xw wE R0 (n1 + n2) K a) wid u0 n hpos hM
    (fun k hk K hK a ha u ↦ hΛ k hk K hK a ha 0 (Nat.two_pow_pos _) u) e
  rw [blkMass_indicator (n1 + n2) z0 hz0 hc0 u0 hu0] at hnorm
  have hone : ∑ i : Fin (blkBranches M n).length,
      (starRingEnd ℂ) (trCoef cf (blkBranches M n)[i.val]) *
        trCoef cf (blkBranches M n)[i.val] = 1 := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (workState dim xw wE R0 n1 n2 M (fun _ K a ↦ blkBlock dim xw wE R0 (n1 + n2) K a) wid u0
        n e)
    rw [hw, hform zf zf (fun i ↦ (hzf i).1)] at h1
    simp only [ite_true] at h1
    rw [h1, ← hw, (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp hnorm]
    simp
  rw [hw, hw', hform zf zf' (fun i ↦ (hzf i).1)]
  by_cases hd : trData wid nx (dat z0) n (expWord n1 n2 e) =
      trData wid nx (dat z0) n (expWord n1 n2 e')
  · rw [ite_eq_left hd, ← hone]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left]
    exact hinj _ _ (hzf i).1 (hzf' i).1 (hzf i).2.1 (hzf' i).2.1
      (by rw [(hzf i).2.2.1, (hzf' i).2.2.1, hd]) (by rw [(hzf i).2.2.2, (hzf' i).2.2.2])
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right]
    intro h
    apply hd
    rw [← (hzf i).2.2.1, ← (hzf' i).2.2.1, h]

open scoped Classical in
/-- **The success bound for windows exact on their admitted inputs.**  For each choice `ω` of
the masks, windows `M ω k` that preserve trace, avoid the readout's records, read the exponent
wires as controls and are exact on their admitted inputs (`ExactWindow`, with the data `dat ω`,
the admission `G ω` and the step `nx ω`).  If, on the pairs with every window exact, the data
after the windows determines the group element (`hcurve`), and every pair has an inexact window
with probability at most `p` over the masks, the readout's records hold a good pair with expected
probability at least `(max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²`. -/
theorem exact_controls_good {Ω : Type*} [Fintype Ω] {δ : Type} [DecidableEq δ]
    (r d n1 n2 : ℕ) (hr : 0 < r) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2) (hn : n2 ≤ n1)
    (hx : xw + wE ≤ dim) (hfit : R0 + (n1 + n2) ≤ dim)
    (hdis : xw + wE ≤ R0 ∨ R0 + (n1 + n2) ≤ xw)
    (M : Ω → ℕ → BaseCom dim) (wid : ℕ → ℕ) (n : ℕ)
    (hwid : ∀ k < n, wid k ≤ wE) (hpos : blkPos wid n = n1 + n2)
    (hM : ∀ ω, ∀ k < n, ∀ ρ, Matrix.trace (c_eval (M ω k) ρ) = Matrix.trace ρ)
    (hrec : ∀ ω, ∀ k < n, ∀ q, R0 ≤ q → q < R0 + (n1 + n2) → ComAvoids q (M ω k))
    (hexp : ∀ ω, ∀ k < n, ∀ q, xw ≤ q → q < xw + wE → ReadsAsControl q (M ω k))
    (dat : Ω → ℕ → δ) (rest : Ω → ℕ → ℕ) (Cl : Ω → ℕ → ℕ → Prop)
    (G : Ω → ℕ → ℕ → δ → Prop) (nx : Ω → ℕ → ℕ → δ → δ) (rs : Ω → ℕ → Square dim → ℕ → ℕ)
    (cf : Ω → ℕ → Square dim → ℂ)
    (hwin : ∀ ω, ∀ k < n, ExactWindow dim xw wE R0 (n1 + n2) (M ω k) (wid k) (dat ω) (rest ω)
      (Cl ω k) (Cl ω (k + 1)) (G ω k) (nx ω k) (rs ω k) (cf ω k))
    (hinj : ∀ ω, ∀ z z', z < 2 ^ dim → z' < 2 ^ dim → blkWord xw wE R0 (n1 + n2) 0 0 z = z →
      blkWord xw wE R0 (n1 + n2) 0 0 z' = z' → dat ω z = dat ω z' → rest ω z = rest ω z' →
      z = z')
    (z0 : ℕ) (hz0 : z0 < 2 ^ dim) (hc0 : blkWord xw wE R0 (n1 + n2) 0 0 z0 = z0)
    (hcl0 : ∀ ω, Cl ω 0 z0)
    (hcurve : ∀ ω, ∀ e e' : Pair n1 n2,
      trExact wid (G ω) (nx ω) (dat ω z0) n (expWord n1 n2 e) →
      trExact wid (G ω) (nx ω) (dat ω z0) n (expWord n1 n2 e') →
      (trData wid (nx ω) (dat ω z0) n (expWord n1 n2 e) =
          trData wid (nx ω) (dat ω z0) n (expWord n1 n2 e') ↔
        (e.1.val + d * e.2.val) % r = (e'.1.val + d * e'.2.val) % r))
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (p : ℝ)
    (hp : ∀ e : Pair n1 n2, ∑ ω, w ω *
      (if trExact wid (G ω) (nx ω) (dat ω z0) n (expWord n1 n2 e) then 0 else 1) ≤ p) :
    (max 0 (Real.sqrt (((r : ℝ) - 1) / r * (8 / Real.pi ^ 2) ^ 2) - 2 * p)) ^ 2 ≤
      ∑ ω, w ω * ∑ v ∈ goodOutcomes r d n1 n2,
        (bandReadsProb dim ((List.range (n1 + n2)).map (fun j ↦ R0 + j)) (outWord n1 n2 v)
          (c_eval (blkLoop dim xw R0 n1 wid (M ω) n) (word dim z0 * (word dim z0)ᴴ))).re := by
  obtain ⟨u0, hu0def⟩ : ∃ u0 : ℕ → ℂ, u0 = fun z ↦ if z = z0 then 1 else 0 := ⟨_, rfl⟩
  have hu0 : ∀ c < 2 ^ dim, u0 c = if c = z0 then 1 else 0 := fun c _ ↦ by rw [hu0def]
  have hvec : blkVec dim xw wE R0 (n1 + n2) 0 0 u0 = word dim z0 := by
    rw [blkVec_indicator 0 0 u0 z0 hz0 1 hu0, one_smul, hc0]
  -- the ideal value: the residue
  obtain ⟨val, hvaldef⟩ : ∃ val : Pair n1 n2 → Fin r,
      val = fun e ↦ ⟨(e.1.val + d * e.2.val) % r, Nat.mod_lt _ hr⟩ := ⟨_, rfl⟩
  have hval : ∀ e e', val e = val e' ↔
      (e.1.val + d * e.2.val) % r = (e'.1.val + d * e'.2.val) % r := by
    intro e e'
    rw [hvaldef]
    exact Fin.mk.injEq _ _ _ _ ▸ Iff.rfl
  -- the reading under each choice of the masks
  have hread : ∀ ω, ∃ T : EuclideanSpace ℂ (Fin (blkBranches (M ω) n).length × Fin (2 ^ dim))
      →ₗ[ℂ] EuclideanSpace ℂ (Fin r), (∀ x, ‖T x‖ ≤ ‖x‖) ∧
      ∀ e ∈ {e : Pair n1 n2 | trExact wid (G ω) (nx ω) (dat ω z0) n (expWord n1 n2 e)},
        T (workState dim xw wE R0 n1 n2 (M ω)
          (fun _ K a ↦ blkBlock dim xw wE R0 (n1 + n2) K a) wid u0 n e) = basisState (val e) := by
    intro ω
    refine exists_reading _ val _ fun e he e' he' ↦ ?_
    rw [workState_exact_inner n1 n2 hx hfit (M ω) wid n hpos (hM ω) (hrec ω) (hexp ω) (dat ω)
      (rest ω) (Cl ω) (G ω) (nx ω) (rs ω) (cf ω) (hwin ω) (hinj ω) z0 hz0 hc0 (hcl0 ω) u0 hu0
      e e' he he']
    by_cases h : val e = val e'
    · rw [ite_eq_left h, ite_eq_left ((hcurve ω e e' he he').mpr ((hval e e').mp h))]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((hval e e').mpr ((hcurve ω e e' he he').mp h')))]
  choose T hT hTe using hread
  have hmain := windowed_controls_good r d n1 n2 hr hn1 hn2 hn hx hfit hdis M wid u0 n hwid hpos
    hM hrec hexp (le_of_eq (blkMass_indicator (n1 + n2) z0 hz0 hc0 u0 hu0)) val hval w hw0 hw1 T
    hT (fun ω ↦ Finset.univ.filter fun e ↦
      ¬ trExact wid (G ω) (nx ω) (dat ω z0) n (expWord n1 n2 e))
    (fun ω e he ↦ hTe ω e (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at he
      exact he))
    p (fun e ↦ by
      refine le_trans (le_of_eq ?_) (hp e)
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      congr 1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : trExact wid (G ω) (nx ω) (dat ω z0) n (expWord n1 n2 e)
      · rw [ite_eq_right (not_not.mpr h), ite_eq_left h]
      · rw [ite_eq_left h, ite_eq_right h])
  rw [hvec] at hmain
  exact hmain

end Reading

#verify_clean exists_reading
#verify_clean workState_exact
#verify_clean workState_exact_inner
#verify_clean exact_controls_good

end FormalRV.Audit.IonQ.Success
