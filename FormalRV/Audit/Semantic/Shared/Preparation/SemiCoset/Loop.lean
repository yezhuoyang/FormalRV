import FormalRV.Audit.Semantic.Shared.Preparation.SemiCoset.Step
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.Audit.Semantic.Shared.FullState.Top.Amplitudes

/-!
# The semiclassical coset preparation

`m` steps (`Step.stepCom`), step `k` adding `2^k·N` with its records in the band
`[cb + 2k·nL, cb + 2(k+1)·nL)` (Gouzien–Sangouard's `jcCosetInit` layout).  On a label pair whose
register value is below `N` and whose control and carries are clear, the preparation, every
record forgotten, is `2^(−m) Σ_{j,j' < 2^m} |x + jN⟩⟨x' + j'N|` (`coset_pair`): each step doubles
the branches below the next constant, and a later step never touches an earlier step's records
(`step_avoids`), so their forgetting moves past it.  On words this is the pair of uniform coset
superpositions `cosetOut` (`coset_word`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.SemiCoset

open FormalRV.Audit.Shared
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.QParamSpec.Meaning (forgetRest)
open FormalRV.QParamSpec.BasisRail (bitWord testBit_bitWord)
open FormalRV.Audit.Shared.WordContract (word outer_label_word setRegN getRegN testBit_setRegN
  testBit_getRegN forgetRest_sum')
open FormalRV.Audit.Shared.FullState (hadS)
open FormalRV.QParamSpec.Hoare (ComAvoids c_eval_forgetRest_comm loopRecs mem_loopRecs)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.Audit.Shared.ConstCarry
open FormalRV.QParam.Ex1 (bandUpd)
open Matrix

/-! ## Labels with a register value

`bandUpd zB nL F v` (`QParam/Ex1ParallelH.lean`) is the label `F` with the register
`[zB, zB + nL)` holding `v`. -/

theorem cosetLab_eq (zB nL K : Nat) (F : Nat → Bool) (a : Bool) :
    cosetLab zB nL K F a = bandUpd zB nL F ((if a then K else 0) + zWord zB nL F) := rfl

theorem bandUpd_off {zB nL : Nat} (F : Nat → Bool) (v : Nat) {w : Nat}
    (hw : w < zB ∨ zB + nL ≤ w) : bandUpd zB nL F v w = F w := by
  unfold bandUpd; rw [ite_eq_right (by omega)]

theorem zWord_bandUpd {zB nL : Nat} (F : Nat → Bool) {v : Nat} (hv : v < 2 ^ nL) :
    zWord zB nL (bandUpd zB nL F v) = v := by
  have e : zWord zB nL (bandUpd zB nL F v) = bitWord v.testBit nL :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ nL (fun j hj ↦ by
      unfold bandUpd; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left])
  rw [e, FormalRV.QParamSpec.Hoare.bitWord_testBit_lt hv]

theorem bandUpd_bandUpd {zB nL : Nat} (F : Nat → Bool) (u v : Nat) :
    bandUpd zB nL (bandUpd zB nL F u) v = bandUpd zB nL F v := by
  funext w; unfold bandUpd; split_ifs <;> rfl

theorem bandUpd_zWord {zB nL : Nat} (F : Nat → Bool) : bandUpd zB nL F (zWord zB nL F) = F := by
  funext w; unfold bandUpd
  split_ifs with h
  · rw [testBit_bitWord _ _ _ (by omega)]; congr 1; omega
  · rfl

/-- a sum over `2^(m+1)` as a sum over `2^m` and the top bit -/
theorem sum_range_two_pow_succ {M : Type*} [AddCommMonoid M] (h : Nat → M) (m : Nat) :
    ∑ J ∈ Finset.range (2 ^ (m + 1)), h J =
      ∑ j ∈ Finset.range (2 ^ m), ∑ a : Bool, h (j + if a then 2 ^ m else 0) := by
  rw [pow_succ, mul_two, Finset.sum_range_add]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun j _ ↦ by rw [Nat.add_comm])

/-! ## The preparation -/

section Loop

variable {dim : Nat} (zB cB nL ctl N cb : Nat)

/-- step `k`: the addition of `2^k·N`, its records from `cb + 2k·nL` -/
noncomputable def cosetStep (k : Nat) : BaseCom dim :=
  stepCom zB cB nL ctl (2 ^ k * N) (cb + k * (2 * nL)) (cb + k * (2 * nL) + nL - 1)
    (cb + k * (2 * nL) + nL)

/-- the preparation: `m` steps -/
noncomputable def cosetCom (m : Nat) : BaseCom dim :=
  comAsc (cosetStep (dim := dim) zB cB nL ctl N cb) m

/-- The preparation's wires: register, carries (the top one may be the control) and the record
band `[cb, cb + 2m·nL)` apart. -/
structure CosetLay (dim zB cB nL ctl cb m : Nat) : Prop where
  h2 : 2 ≤ nL
  dz : zB + nL ≤ dim
  dc : cB + nL ≤ dim
  dctl : ctl < dim
  dr : cb + m * (2 * nL) ≤ dim
  sep : zB + nL ≤ cB ∨ cB + nL ≤ zB
  cz : ctl < zB ∨ zB + nL ≤ ctl
  cc : ctl < cB ∨ cB + (nL - 1) ≤ ctl
  rz : cb + m * (2 * nL) ≤ zB ∨ zB + nL ≤ cb
  rc : cb + m * (2 * nL) ≤ cB ∨ cB + nL ≤ cb
  rctl : ctl < cb ∨ cb + m * (2 * nL) ≤ ctl

set_option hygiene false in
/-- `coset_facts ly` puts the bounds and disjointness facts of the preparation layout `ly` in the
context, for `omega`. -/
macro "coset_facts" ly:term : tactic => `(tactic| (
  have := ($ly).h2; have := ($ly).dz; have := ($ly).dc; have := ($ly).dctl; have := ($ly).dr
  have := ($ly).sep; have := ($ly).cz; have := ($ly).cc; have := ($ly).rz; have := ($ly).rc
  have := ($ly).rctl))

variable {zB cB nL ctl N cb}

/-- the bound on step `k`'s band -/
theorem band_le {nL k m : Nat} (hk : k < m) : k * (2 * nL) + 2 * nL ≤ m * (2 * nL) := by
  have := Nat.mul_le_mul_right (2 * nL) (show k + 1 ≤ m by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  exact this

theorem CosetLay.step {m : Nat} (Ly : CosetLay dim zB cB nL ctl cb m) {k : Nat} (hk : k < m) :
    StepLay dim zB cB nL ctl (cb + k * (2 * nL)) (cb + k * (2 * nL) + nL - 1)
      (cb + k * (2 * nL) + nL) := by
  coset_facts Ly
  have := band_le (nL := nL) hk
  exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- step `k` never touches an earlier step's records -/
theorem cosetStep_avoids {m : Nat} (Ly : CosetLay dim zB cB nL ctl cb m) {k : Nat} (hk : k < m)
    {w : Nat} (hw1 : cb ≤ w) (hw2 : w < cb + k * (2 * nL)) :
    ComAvoids w (cosetStep (dim := dim) zB cB nL ctl N cb k) := by
  coset_facts Ly
  have := band_le (nL := nL) hk
  exact step_avoids (Ly.step hk) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- the preparation never touches a wire off its register, carries, control and record band -/
theorem cosetCom_avoids {m : Nat} (Ly : CosetLay dim zB cB nL ctl cb m) {w : Nat}
    (hwz : w < zB ∨ zB + nL ≤ w) (hwc : w < cB ∨ cB + nL ≤ w) (hwctl : w ≠ ctl)
    (hwr : w < cb ∨ cb + m * (2 * nL) ≤ w) :
    ComAvoids w (cosetCom (dim := dim) zB cB nL ctl N cb m) := by
  coset_facts Ly
  refine FormalRV.QParamSpec.Hoare.ComAvoids_comAsc _ _ (fun k hk ↦ ?_)
  have := band_le (nL := nL) hk
  exact step_avoids (Ly.step hk) hwz hwc hwctl (by omega) (by omega) (by omega)

/-- the stage-`m` coset labels: the register's value `x` moved to `x + jN` -/
def cLab (zB nL N : Nat) (F : Nat → Bool) (j : Nat) : Nat → Bool :=
  bandUpd zB nL F (zWord zB nL F + j * N)

theorem cLab_off {zB nL N : Nat} (F : Nat → Bool) (j : Nat) {w : Nat}
    (hw : w < zB ∨ zB + nL ≤ w) : cLab zB nL N F j w = F w := bandUpd_off F _ hw

theorem cLab_zero {zB nL N : Nat} (F : Nat → Bool) : cLab zB nL N F 0 = F := by
  rw [cLab, Nat.zero_mul, Nat.add_zero, bandUpd_zWord]

theorem zWord_cLab {zB nL N : Nat} (F : Nat → Bool) {j : Nat}
    (hv : zWord zB nL F + j * N < 2 ^ nL) :
    zWord zB nL (cLab zB nL N F j) = zWord zB nL F + j * N :=
  zWord_bandUpd F hv

theorem cLab_step {zB nL N : Nat} (F : Nat → Bool) {j m : Nat} (hv : zWord zB nL F + j * N < 2 ^ nL)
    (a : Bool) :
    cosetLab zB nL (2 ^ m * N) (cLab zB nL N F j) a =
      cLab zB nL N F (j + if a then 2 ^ m else 0) := by
  rw [cosetLab_eq, zWord_cLab F hv, cLab, cLab, bandUpd_bandUpd]
  congr 1
  cases a <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> ring

/-- **The semiclassical coset preparation, on label pairs**: on a pair whose register value is
below `N` and whose control and carries are clear, `m' ≤ m` steps leave, every record forgotten,
`2^(−m') Σ_{j,j' < 2^m'} |x + jN⟩⟨x' + j'N|` -/
theorem coset_pair {m : Nat} (Ly : CosetLay dim zB cB nL ctl cb m) (hN : 0 < N)
    (hNm : 2 ^ m * N ≤ 2 ^ nL) {F G : Nat → Bool}
    (hF : F ctl = false ∧ CarriesClear cB nL F) (hG : G ctl = false ∧ CarriesClear cB nL G)
    (hFu : zWord zB nL F < N) (hGu : zWord zB nL G < N) :
    ∀ m', m' ≤ m → ∀ (rs : List Nat), (∀ w ∈ rs, w < dim) → (∀ w ∈ rs, w < zB ∨ zB + nL ≤ w) →
      (∀ i, i < m' * (2 * nL) → cb + i ∈ rs) → (∀ w ∈ rs, F w = false) →
      (∀ w ∈ rs, G w = false) →
      forgetRest dim rs (c_eval (cosetCom (dim := dim) zB cB nL ctl N cb m') (outerOf dim F G)) =
        (1 / 2 : ℂ) ^ m' • ∑ j ∈ Finset.range (2 ^ m'), ∑ j' ∈ Finset.range (2 ^ m'),
          outerOf dim (cLab zB nL N F j) (cLab zB nL N G j') := by
  coset_facts Ly
  intro m'
  induction m' with
  | zero =>
    intro _ rs hrs _ _ hFr hGr
    simp only [cosetCom, comAsc, c_eval_skip, pow_zero, Finset.range_one, Finset.sum_singleton,
      cLab_zero, one_smul]
    exact forgetRest_outerOf_clear dim rs hrs hFr hGr
  | succ m' ih =>
    intro hm rs hrs hrsZ hR hFr hGr
    -- the earlier records, as a list
    set R' := loopRecs (fun i ↦ [cb + i]) (m' * (2 * nL)) with hR'
    have hmem : ∀ w ∈ R', ∃ i, i < m' * (2 * nL) ∧ w = cb + i := fun w hw ↦ by
      obtain ⟨i, hi, hw'⟩ := mem_loopRecs hw
      exact ⟨i, hi, List.mem_singleton.mp hw'⟩
    have hle : m' * (2 * nL) ≤ m * (2 * nL) := Nat.mul_le_mul_right _ (by omega)
    have hsucc : (m' + 1) * (2 * nL) = m' * (2 * nL) + 2 * nL := by ring
    have hRsub : ∀ w ∈ R', w ∈ rs := fun w hw ↦ by
      obtain ⟨i, hi, rfl⟩ := hmem w hw
      exact hR i (by omega)
    have hRdim : ∀ w ∈ R', w < dim := fun w hw ↦ hrs w (hRsub w hw)
    have hav : ∀ w ∈ R', ComAvoids w (cosetStep (dim := dim) zB cB nL ctl N cb m') := fun w hw ↦ by
      obtain ⟨i, hi, rfl⟩ := hmem w hw
      exact cosetStep_avoids Ly (show m' < m by omega) (by omega) (by omega)
    have hIH := ih (by omega) R' hRdim (fun w hw ↦ hrsZ w (hRsub w hw))
      (fun i hi ↦ List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_singleton_self _⟩)
      (fun w hw ↦ hFr w (hRsub w hw)) (fun w hw ↦ hGr w (hRsub w hw))
    have e : c_eval (cosetCom (dim := dim) zB cB nL ctl N cb (m' + 1)) (outerOf dim F G) =
        c_eval (cosetStep (dim := dim) zB cB nL ctl N cb m')
          (c_eval (cosetCom (dim := dim) zB cB nL ctl N cb m') (outerOf dim F G)) := by
      simp only [cosetCom, comAsc, c_eval_useq]
    rw [e, ← FormalRV.QParamSpec.Hoare.forgetRest_absorb_subset dim R' rs hRsub hRdim,
      ← c_eval_forgetRest_comm R' hav, hIH]
    -- one step on each pair of stage-`m'` labels
    have hst := Ly.step (show m' < m by omega)
    have hb := band_le (nL := nL) (show m' < m by omega)
    have hpow : 2 * (2 ^ m' * N) ≤ 2 ^ nL := by
      have := Nat.mul_le_mul_right N (Nat.pow_le_pow_right (show 0 < 2 by norm_num)
        (show m' + 1 ≤ m by omega))
      rw [pow_succ] at this
      nlinarith
    have hlt : ∀ j, j < 2 ^ m' → ∀ (X : Nat → Bool), zWord zB nL X < N →
        zWord zB nL X + j * N < 2 ^ m' * N := fun j hj X hX ↦ by
      have := Nat.mul_le_mul_right N (show j + 1 ≤ 2 ^ m' by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hclean : ∀ (X : Nat → Bool), X ctl = false ∧ CarriesClear cB nL X →
        (∀ w ∈ rs, X w = false) → ∀ j,
        StepClean cB nL ctl (cb + m' * (2 * nL)) (cb + m' * (2 * nL) + nL - 1)
          (cb + m' * (2 * nL) + nL) (cLab zB nL N X j) := fun X hX hXr j ↦ by
      refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
      · rw [cLab_off _ _ (by omega)]; exact hX.1
      · rw [cLab_off _ _ (by omega)]; exact hX.2 i hi
      · rw [cLab_off _ _ (by omega)]
        exact hXr _ (by have := hR (m' * (2 * nL) + i) (by omega); rwa [Nat.add_assoc])
      · rw [cLab_off _ _ (by omega)]
        exact hXr _ (by
          have := hR (m' * (2 * nL) + nL - 1) (by omega)
          rwa [show cb + (m' * (2 * nL) + nL - 1) = cb + m' * (2 * nL) + nL - 1 by omega] at this)
      · rw [cLab_off _ _ (by omega)]
        exact hXr _ (by
          have := hR (m' * (2 * nL) + nL + i) (by omega)
          rwa [show cb + (m' * (2 * nL) + nL + i) = cb + m' * (2 * nL) + nL + i by omega] at this)
    have hpair : ∀ j, j < 2 ^ m' → ∀ j', j' < 2 ^ m' →
        forgetRest dim rs (c_eval (cosetStep (dim := dim) zB cB nL ctl N cb m')
          (outerOf dim (cLab zB nL N F j) (cLab zB nL N G j'))) =
        (1 / 2 : ℂ) • ∑ a : Bool, ∑ b : Bool, outerOf dim
          (cLab zB nL N F (j + if a then 2 ^ m' else 0))
          (cLab zB nL N G (j' + if b then 2 ^ m' else 0)) := fun j hj j' hj' ↦ by
      have hFv := hlt j hj F hFu
      have hGv := hlt j' hj' G hGu
      rw [cosetStep, step_pair hst (Nat.mul_pos (Nat.two_pow_pos m') hN) hpow
        (hclean F hF hFr j) (hclean G hG hGr j')
        (by rw [zWord_cLab F (by omega)]; exact hFv)
        (by rw [zWord_cLab G (by omega)]; exact hGv) rs hrs hrsZ
        (fun w hw ↦ by
          obtain ⟨i, hi, rfl⟩ := mem_addRecs (by omega) hw
          have := hR (m' * (2 * nL) + i) (by omega); rwa [Nat.add_assoc])
        (by
          have := hR (m' * (2 * nL) + nL - 1) (by omega)
          rwa [show cb + (m' * (2 * nL) + nL - 1) = cb + m' * (2 * nL) + nL - 1 by omega] at this)
        (fun w hw ↦ by
          obtain ⟨i, hi, hw'⟩ := mem_loopRecs hw
          rw [List.mem_singleton.mp hw']
          have := hR (m' * (2 * nL) + nL + i) (by omega)
          rwa [show cb + (m' * (2 * nL) + nL + i) = cb + m' * (2 * nL) + nL + i by omega] at this)
        (fun w hw ↦ by rw [cLab_off _ _ (hrsZ w hw)]; exact hFr w hw)
        (fun w hw ↦ by rw [cLab_off _ _ (hrsZ w hw)]; exact hGr w hw)]
      congr 1
      refine Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun b _ ↦ ?_))
      rw [cLab_step F (by omega) a, cLab_step G (by omega) b]
    simp only [c_eval_smul, c_eval_finset_sum,
      FormalRV.QParamSpec.Meaning.forgetRest_smul, forgetRest_sum']
    rw [Finset.sum_congr rfl (fun j hj ↦ Finset.sum_congr rfl (fun j' hj' ↦
      hpair j (Finset.mem_range.mp hj) j' (Finset.mem_range.mp hj')))]
    simp only [sum_range_two_pow_succ]
    rw [pow_succ, SemigroupAction.mul_smul]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    conv_rhs => rw [Finset.sum_comm, Finset.smul_sum]

/-! ## On words -/

/-- The coset superposition of the word `z` on the band `[zB, zB + nL)`: its value `x` becomes
`x + j·N` for every `j < 2^cm`, each with amplitude `2^(−cm/2)`. -/
noncomputable def cosetOut (dim zB nL cm N z : Nat) : FormalRV.Audit.Shared.WordContract.Vec dim :=
  hadS cm • ∑ j ∈ Finset.range (2 ^ cm), word dim (setRegN z zB nL (getRegN z zB nL + j * N))

theorem zWord_testBit (z zB nL : Nat) : zWord zB nL z.testBit = getRegN z zB nL := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_getRegN]
  by_cases hi : i < nL
  · rw [testBit_bitWord _ _ _ hi, decide_eq_true hi, Bool.true_and]
  · rw [FormalRV.QParamSpec.BasisRail.testBit_bitWord_high _ _ _ (by omega), decide_eq_false hi,
      Bool.false_and]

theorem bitWord_cLab {dim zB nL N z : Nat} (j : Nat) (hz : z < 2 ^ dim) (hd : zB + nL ≤ dim) :
    bitWord (cLab zB nL N z.testBit j) dim = setRegN z zB nL (getRegN z zB nL + j * N) := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_setRegN]
  by_cases hq : q < dim
  · rw [testBit_bitWord _ _ _ hq, cLab, bandUpd, zWord_testBit]
  · rw [FormalRV.QParamSpec.BasisRail.testBit_bitWord_high _ _ _ (by omega),
      ite_eq_right (by omega),
      Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- **The semiclassical coset preparation, on words**: on a pair of words whose register value
is below `N` and whose control, carries and records are clear, `m` steps leave, the records
forgotten, the pair of coset superpositions `2^(−m/2) Σ_{j < 2^m} |x + jN⟩` -/
theorem coset_word {m : Nat} (Ly : CosetLay dim zB cB nL ctl cb m) (hN : 0 < N)
    (hNm : 2 ^ m * N ≤ 2 ^ nL) (rs : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    (hrsZ : ∀ w ∈ rs, w < zB ∨ zB + nL ≤ w) (hR : ∀ i, i < m * (2 * nL) → cb + i ∈ rs)
    {z z' : Nat} (hz : z < 2 ^ dim) (hz' : z' < 2 ^ dim)
    (hzc : z.testBit ctl = false) (hzc' : z'.testBit ctl = false)
    (hzC : ∀ i, i < nL → z.testBit (cB + i) = false)
    (hzC' : ∀ i, i < nL → z'.testBit (cB + i) = false)
    (hzr : ∀ w ∈ rs, z.testBit w = false) (hzr' : ∀ w ∈ rs, z'.testBit w = false)
    (hzu : getRegN z zB nL < N) (hzu' : getRegN z' zB nL < N) :
    forgetRest dim rs (c_eval (cosetCom (dim := dim) zB cB nL ctl N cb m)
        (word dim z * (word dim z')ᴴ)) =
      cosetOut dim zB nL m N z * (cosetOut dim zB nL m N z')ᴴ := by
  coset_facts Ly
  have e : word dim z * (word dim z')ᴴ = outerOf dim z.testBit z'.testBit := by
    rw [outer_label_word, FormalRV.QParamSpec.Hoare.bitWord_testBit_lt hz,
      FormalRV.QParamSpec.Hoare.bitWord_testBit_lt hz']
  rw [e, coset_pair Ly hN hNm ⟨hzc, hzC⟩ ⟨hzc', hzC'⟩ (by rw [zWord_testBit]; exact hzu)
    (by rw [zWord_testBit]; exact hzu') m le_rfl rs hrs hrsZ hR hzr hzr']
  unfold cosetOut
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    FormalRV.Audit.Shared.FullState.hadS_mul_star, Matrix.conjTranspose_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun j' _ ↦ ?_)
  rw [outer_label_word, bitWord_cLab j hz (by omega), bitWord_cLab j' hz' (by omega)]

end Loop

#verify_clean bandUpd_zWord
#verify_clean sum_range_two_pow_succ
#verify_clean cosetStep_avoids
#verify_clean cosetCom_avoids
#verify_clean coset_pair
#verify_clean bitWord_cLab
#verify_clean coset_word

end FormalRV.Audit.Shared.SemiCoset
