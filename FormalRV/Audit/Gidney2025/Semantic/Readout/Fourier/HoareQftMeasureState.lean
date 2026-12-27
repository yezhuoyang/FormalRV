import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureLowering
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryCoherent

/-! # The semiclassical readout's state family — the labels and the numbers

`gQftMeasure`'s row fixes, for an outcome word `r`, the coherent input whose readout is `r` with
probability one.  After `s` stages the state is the family `Σ_{x < 2^(w-s)} Σ_{k < 2^g}
amp s x k |lab s s x k⟩`: the top `s` data wires already read the bits of `r` (reversed), the
`s` outcome records hold them, the gradient rail holds `k` with the phase `ω(-P s x - k)`, and
`P s x` is the parsed `qftReadPhase` restricted to the stages still to come.  This module is the
classical bookkeeping: the label function and its reads (§2), the kickback word and its bits (§3),
the kickback fold as a label action (§4), the trip's label identity — kick, measured adder, unkick
is `k ↦ (kickWord + k) % 2^g` on the gradient rail and nothing else (§5), the phase `ω` (§6) and
the stage-split of the labels (§7).  The channel steps are `HoareQftMeasureSteps`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareQftMeasureState

open FormalRV.Framework
open FormalRV.Examples.MeasAdder.Spec (cxA)
open HoareAddNoCarryLabels (addAct final_read final_target_sum final_carry final_rest)
open HoareQftMeasureLowering (kickTrips adderRec Outside)

/-! ## §1 The instance, its geometry, its wires -/

/-- one readout instance: the parsed formals and the outcome word `r` -/
structure Inst where
  dim : Nat
  base : Nat
  w : Nat
  gradBase : Nat
  g : Nat
  cb : Nat
  r : Nat

/-- the parsed guard and the binder bound -/
structure Geo (Q : Inst) : Prop where
  w_pos : 0 < Q.w
  g2 : 2 ≤ Q.g
  /-- the gradient band lies below the data word, or between the data word and the records -/
  grad_sep : Q.gradBase + 3 * Q.g ≤ Q.base ∨
    (Q.base + Q.w ≤ Q.gradBase ∧ Q.gradBase + 3 * Q.g ≤ Q.cb)
  base_cb : Q.base + Q.w ≤ Q.cb
  cb_dim : Q.cb + Q.w + (Q.w - 1) * (Q.g - 1) ≤ Q.dim
  r_lt : Q.r < 2 ^ Q.w

def rail0 (Q : Inst) (j : Nat) : Nat := Q.gradBase + 3 * j
def rail1 (Q : Inst) (j : Nat) : Nat := Q.gradBase + 3 * j + 1
def rail2 (Q : Inst) (j : Nat) : Nat := Q.gradBase + 3 * j + 2
/-- the wire stage `u` measures, as the stage command spells it -/
def dataW (Q : Inst) (u : Nat) : Nat := Q.base + (Q.w - 1 - u)
/-- the same wire, as the kickback cell spells it -/
def ctrlW (Q : Inst) (u : Nat) : Nat := Q.base + Q.w - 1 - u
/-- the kickback target of cell `m`: rail 0, position `g - 2 - m` -/
def kickT (Q : Inst) (m : Nat) : Nat := Q.gradBase + 3 * (Q.g - (1 + m) - 1)
/-- the record cell `m` of trip `u` reads -/
def kickR (Q : Inst) (u m : Nat) : Nat := Q.cb + u - (1 + m)

theorem ctrlW_eq (Q : Inst) (u : Nat) (hu : u < Q.w) : ctrlW Q u = dataW Q u := by
  unfold ctrlW dataW; omega

theorem kickTrips_le (Q : Inst) (u : Nat) :
    kickTrips Q.g u ≤ Q.g - 1 ∧ kickTrips Q.g u ≤ u := by
  unfold kickTrips; split <;> omega

theorem kickTrips_eq (Q : Inst) (u : Nat) : kickTrips Q.g u = min Q.g (u + 1) - 1 := by
  unfold kickTrips; split <;> omega

theorem kickT_eq (Q : Inst) (m : Nat) : kickT Q m = rail0 Q (Q.g - (1 + m) - 1) := rfl

/-! ## §2 The label function and its reads -/

/-- the label after `sd` measured data wires and `sr` written outcome records: gradient rail 1
holds `k`, the low `w - sd` data wires hold `x`, the top `sd` hold the bits of `r` reversed
(`base + w - 1 - u` reads `r_u`), record `cb + u` (`u < sr`) reads `r_u`; every other wire is
`0` -/
def lab (Q : Inst) (sd sr x k : Nat) (i : Nat) : Bool :=
  if Q.gradBase ≤ i ∧ i < Q.gradBase + 3 * Q.g ∧ (i - Q.gradBase) % 3 = 1 then
    k.testBit ((i - Q.gradBase) / 3)
  else if Q.base ≤ i ∧ i < Q.base + (Q.w - sd) then x.testBit (i - Q.base)
  else if Q.base + (Q.w - sd) ≤ i ∧ i < Q.base + Q.w then Q.r.testBit (Q.w - 1 - (i - Q.base))
  else if Q.cb ≤ i ∧ i < Q.cb + sr then Q.r.testBit (i - Q.cb)
  else false

theorem lab_rail1 (Q : Inst) (sd sr x k j : Nat) (hj : j < Q.g) :
    lab Q sd sr x k (rail1 Q j) = k.testBit j := by
  unfold lab rail1
  rw [ite_eq_left ⟨by omega, by omega, by omega⟩]
  congr 1; omega

theorem lab_rail0 (Q : Inst) (G : Geo Q) (sd sr x k j : Nat) (hj : j < Q.g) :
    lab Q sd sr x k (rail0 Q j) = false := by
  have := G.grad_sep; have := G.base_cb
  unfold lab rail0
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem lab_rail2 (Q : Inst) (G : Geo Q) (sd sr x k j : Nat) (hj : j < Q.g) :
    lab Q sd sr x k (rail2 Q j) = false := by
  have := G.grad_sep; have := G.base_cb
  unfold lab rail2
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem lab_data_lo (Q : Inst) (G : Geo Q) (sd sr x k j : Nat) (hj : j < Q.w - sd) :
    lab Q sd sr x k (Q.base + j) = x.testBit j := by
  have := G.grad_sep
  unfold lab
  rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
  congr 1; omega

theorem lab_data_hi (Q : Inst) (G : Geo Q) (sd sr x k j : Nat) (h1 : Q.w - sd ≤ j)
    (h2 : j < Q.w) : lab Q sd sr x k (Q.base + j) = Q.r.testBit (Q.w - 1 - j) := by
  have := G.grad_sep
  unfold lab
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
  congr 1; omega

theorem lab_rec (Q : Inst) (G : Geo Q) (sd sr x k j : Nat) (hj : j < sr) :
    lab Q sd sr x k (Q.cb + j) = Q.r.testBit j := by
  have := G.grad_sep; have := G.base_cb
  unfold lab
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
  congr 1; omega

theorem lab_zero (Q : Inst) (sd sr x k i : Nat) (h1 : ∀ j, j < 3 * Q.g → i ≠ Q.gradBase + j)
    (h2 : ∀ j, j < Q.w → i ≠ Q.base + j) (h3 : ∀ j, j < sr → i ≠ Q.cb + j) :
    lab Q sd sr x k i = false := by
  unfold lab
  rw [ite_eq_right (fun h ↦ h1 (i - Q.gradBase) (by omega) (by omega)),
    ite_eq_right (fun h ↦ h2 (i - Q.base) (by omega) (by omega)),
    ite_eq_right (fun h ↦ h2 (i - Q.base) (by omega) (by omega)),
    ite_eq_right (fun h ↦ h3 (i - Q.cb) (by omega) (by omega))]

/-- the label does not read `k` away from rail 1 -/
theorem lab_congr_k (Q : Inst) (sd sr x k k' i : Nat) (hi : ∀ j, j < Q.g → i ≠ rail1 Q j) :
    lab Q sd sr x k i = lab Q sd sr x k' i := by
  unfold lab
  by_cases h : Q.gradBase ≤ i ∧ i < Q.gradBase + 3 * Q.g ∧ (i - Q.gradBase) % 3 = 1
  · exact absurd (by unfold rail1; omega) (hi ((i - Q.gradBase) / 3) (by omega))
  · rw [ite_eq_right h, ite_eq_right h]

/-- the label does not read `x` away from the low data wires -/
theorem lab_congr_x (Q : Inst) (sd sr x k x' i : Nat)
    (hi : ∀ j, j < Q.w - sd → i ≠ Q.base + j) :
    lab Q sd sr x k i = lab Q sd sr x' k i := by
  unfold lab
  by_cases h1 : Q.gradBase ≤ i ∧ i < Q.gradBase + 3 * Q.g ∧ (i - Q.gradBase) % 3 = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : Q.base ≤ i ∧ i < Q.base + (Q.w - sd)
    · exact absurd (by omega) (hi (i - Q.base) (by omega))
    · rw [ite_eq_right h2, ite_eq_right h2]


/-- every wire is a rail cell, a data wire, a record, or outside the row -/
theorem classify (Q : Inst) (G : Geo Q) (i : Nat) :
    (∃ j, j < Q.g ∧ i = rail0 Q j) ∨ (∃ j, j < Q.g ∧ i = rail1 Q j) ∨
    (∃ j, j < Q.g ∧ i = rail2 Q j) ∨ (∃ j, j < Q.w ∧ i = Q.base + j) ∨
    (∃ j, j < Q.w + (Q.w - 1) * (Q.g - 1) ∧ i = Q.cb + j) ∨
    Outside Q.base Q.w Q.gradBase Q.g Q.cb i := by
  have := G.grad_sep; have := G.base_cb
  by_cases h1 : Q.gradBase ≤ i ∧ i < Q.gradBase + 3 * Q.g
  · rcases (by omega : (i - Q.gradBase) % 3 = 0 ∨ (i - Q.gradBase) % 3 = 1 ∨
        (i - Q.gradBase) % 3 = 2) with h | h | h
    · exact Or.inl ⟨(i - Q.gradBase) / 3, by omega, by unfold rail0; omega⟩
    · exact Or.inr (Or.inl ⟨(i - Q.gradBase) / 3, by omega, by unfold rail1; omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(i - Q.gradBase) / 3, by omega, by unfold rail2; omega⟩))
  · by_cases h2 : Q.base ≤ i ∧ i < Q.base + Q.w
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i - Q.base, by omega, by omega⟩)))
    · by_cases h3 : Q.cb ≤ i ∧ i < Q.cb + (Q.w + (Q.w - 1) * (Q.g - 1))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i - Q.cb, by omega, by omega⟩))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))))
        · intro j hj; omega
        · intro j hj; omega
        · intro j hj; omega

/-! ## §3 The kickback word and its bits -/

def bitN (n i : Nat) : Nat := if n.testBit i then 1 else 0

/-- the parsed inner sum of `qftReadPhase`: the word trip `u` adds,
`Σ_{1 ≤ d < min(g, u+1)} r_{u-d} 2^(g-d-1)` -/
def a (Q : Inst) (u : Nat) : Nat :=
  ∑ d ∈ Finset.range (min Q.g (u + 1)),
    if d = 0 then 0 else bitN Q.r (u - d) * 2 ^ (Q.g - d - 1)

/-- the parsed per-stage phase word: the Hadamard sign `r_u 2^(g-1)` plus the kickback word -/
def term (Q : Inst) (u : Nat) : Nat := bitN Q.r u * 2 ^ (Q.g - 1) + a Q u

/-- `qftReadPhase` restricted to the stages `s ≤ u < w` -/
def P (Q : Inst) (s x : Nat) : Nat :=
  ∑ i ∈ Finset.range (Q.w - s), bitN x (Q.w - 1 - (s + i)) * term Q (s + i)

/-- what the kickback of trip `u` writes on rail 0: the word `a u` if the stage wire is set -/
def kickWord (Q : Inst) (u x : Nat) : Nat := if x.testBit (Q.w - 1 - u) then a Q u else 0

/-- bit `j` of `a u`: set at `j = g - 2 - m` for a kickback cell `m` reading a set bit -/
def aBit (Q : Inst) (u j : Nat) : Bool :=
  decide (j + 2 ≤ Q.g ∧ Q.g - 2 - j < kickTrips Q.g u) && Q.r.testBit (u - 1 - (Q.g - 2 - j))

theorem sum_ite_lt (F : Nat → Bool) :
    ∀ n, (∑ i ∈ Finset.range n, if F i then 2 ^ i else 0) < 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have := sum_ite_lt F n
    split <;> omega

theorem testBit_sum_ite (F : Nat → Bool) : ∀ n j,
    (∑ i ∈ Finset.range n, if F i then 2 ^ i else 0).testBit j = (decide (j < n) && F j)
  | 0, j => by simp
  | n + 1, j => by
    rw [Finset.sum_range_succ]
    have hlt := sum_ite_lt F n
    have ih := testBit_sum_ite F n j
    by_cases hF : F n = true
    · rw [ite_eq_left hF, add_comm]
      rcases Nat.lt_trichotomy j n with hj | rfl | hj
      · rw [Nat.testBit_two_pow_add_gt hj, ih]
        simp [hj, Nat.lt_succ_of_lt hj]
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp [hF]
      · have h2 : 2 ^ (n + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        rw [pow_succ] at h2
        rw [Nat.testBit_lt_two_pow (by omega)]
        simp; omega
    · rw [ite_eq_right hF, add_zero, ih]
      by_cases hj : j = n
      · subst hj; simp [hF]
      · by_cases hjn : j < n
        · simp [hjn, Nat.lt_succ_of_lt hjn]
        · have : ¬ j < n + 1 := by omega
          simp [hjn, this]

theorem a_eq_bits (Q : Inst) (u : Nat) (hg : 1 ≤ Q.g) :
    a Q u = ∑ j ∈ Finset.range Q.g, if aBit Q u j then 2 ^ j else 0 := by
  rw [← Finset.sum_range_reflect]
  have hkt := kickTrips_eq Q u
  have hm : min Q.g (u + 1) ≤ Q.g := Nat.min_le_left _ _
  have hm1 : 1 ≤ min Q.g (u + 1) := by omega
  unfold a
  rw [← Finset.sum_subset (Finset.range_mono hm) ?_]
  · refine Finset.sum_congr rfl (fun d hd ↦ ?_)
    rw [Finset.mem_range] at hd
    have hdg : d < Q.g := lt_of_lt_of_le hd (Nat.min_le_left _ _)
    have hdu : d ≤ u := by have := lt_of_lt_of_le hd (Nat.min_le_right _ _); omega
    by_cases hd0 : d = 0
    · subst hd0
      have : aBit Q u (Q.g - 1 - 0) = false := by
        simp only [aBit, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        left; omega
      rw [ite_eq_left rfl, this]
      simp
    · have : aBit Q u (Q.g - 1 - d) = Q.r.testBit (u - d) := by
        simp only [aBit, hkt]
        rw [decide_eq_true (by omega), Bool.true_and]
        congr 1; omega
      rw [ite_eq_right hd0, this, bitN]
      by_cases hb : Q.r.testBit (u - d) = true
      · rw [ite_eq_left hb, ite_eq_left hb, one_mul]; congr 1; omega
      · rw [ite_eq_right hb, ite_eq_right hb, zero_mul]
  · intro d hd hnd
    rw [Finset.mem_range] at hd hnd
    have : aBit Q u (Q.g - 1 - d) = false := by
      simp only [aBit, hkt, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; omega
    rw [this]
    simp

theorem a_testBit (Q : Inst) (u j : Nat) (hg : 1 ≤ Q.g) :
    (a Q u).testBit j = (decide (j < Q.g) && aBit Q u j) := by
  rw [a_eq_bits Q u hg, testBit_sum_ite]

theorem aBit_target (Q : Inst) (u m : Nat) (hm : m < kickTrips Q.g u) :
    aBit Q u (Q.g - 2 - m) = Q.r.testBit (u - 1 - m) := by
  have := kickTrips_le Q u
  simp only [aBit]
  rw [decide_eq_true (by omega), Bool.true_and]
  congr 1; omega

theorem aBit_off (Q : Inst) (u j : Nat) (h : ∀ m, m < kickTrips Q.g u → j ≠ Q.g - 2 - m) :
    aBit Q u j = false := by
  simp only [aBit, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left
  rintro ⟨h1, h2⟩
  exact h (Q.g - 2 - j) h2 (by omega)

theorem kickWord_testBit (Q : Inst) (u x j : Nat) :
    (kickWord Q u x).testBit j = (x.testBit (Q.w - 1 - u) && (a Q u).testBit j) := by
  unfold kickWord
  split <;> simp_all

theorem a_zero (Q : Inst) (hg : 1 ≤ Q.g) : a Q 0 = 0 := by
  unfold a
  rw [show min Q.g (0 + 1) = 1 by omega]
  simp

theorem kickWord_zero (Q : Inst) (hg : 1 ≤ Q.g) (x : Nat) : kickWord Q 0 x = 0 := by
  unfold kickWord
  rw [a_zero Q hg]
  simp

/-! ## §4 The kickback fold as a label action -/

/-- cell `m` of trip `u` on a label: `CX(ctrl, rail0 (g-2-m))` if the record it reads is set -/
def cellAct (Q : Inst) (u m : Nat) (f : Nat → Bool) : Nat → Bool :=
  if f (kickR Q u m) then cxA (ctrlW Q u) (kickT Q m) f else f

def kickAct (Q : Inst) (u : Nat) (f : Nat → Bool) : Nat → Bool :=
  (List.range (kickTrips Q.g u)).foldl (fun f m ↦ cellAct Q u m f) f

theorem kickT_inj (Q : Inst) (u m m' : Nat) (hm : m < kickTrips Q.g u)
    (hm' : m' < kickTrips Q.g u) (h : kickT Q m = kickT Q m') : m = m' := by
  have := kickTrips_le Q u
  unfold kickT at h; omega

/-- the kickback fold flips exactly the targets whose record bit is set, by the control -/
theorem kickAct_spec (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (f : Nat → Bool)
    (hrec : ∀ m, m < kickTrips Q.g u → f (kickR Q u m) = Q.r.testBit (u - 1 - m)) :
    (∀ i, (∀ m, m < kickTrips Q.g u → i ≠ kickT Q m) → kickAct Q u f i = f i) ∧
    (∀ m, m < kickTrips Q.g u → kickAct Q u f (kickT Q m) =
      xor (f (kickT Q m)) (Q.r.testBit (u - 1 - m) && f (ctrlW Q u))) := by
  have hkt := kickTrips_le Q u
  have hg := G.g2; have hgb := G.grad_sep; have hbc := G.base_cb
  have key : ∀ n, n ≤ kickTrips Q.g u →
      (∀ i, (∀ m, m < n → i ≠ kickT Q m) →
        (List.range n).foldl (fun f m ↦ cellAct Q u m f) f i = f i) ∧
      (∀ m, m < n → (List.range n).foldl (fun f m ↦ cellAct Q u m f) f (kickT Q m) =
        xor (f (kickT Q m)) (Q.r.testBit (u - 1 - m) && f (ctrlW Q u))) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ _ ↦ rfl, fun m hm ↦ absurd hm (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set fn := (List.range n).foldl (fun f m ↦ cellAct Q u m f) f with hfn
      have hq : fn (ctrlW Q u) = f (ctrlW Q u) :=
        ih1 _ (fun m hm ↦ by unfold kickT ctrlW; omega)
      have hr : fn (kickR Q u n) = f (kickR Q u n) :=
        ih1 _ (fun m hm ↦ by unfold kickT kickR; omega)
      have ht : fn (kickT Q n) = f (kickT Q n) :=
        ih1 _ (fun m hm ↦ by unfold kickT; omega)
      have hcell : cellAct Q u n fn = fun i ↦ if i = kickT Q n then
          xor (f (kickT Q n)) (Q.r.testBit (u - 1 - n) && f (ctrlW Q u)) else fn i := by
        funext i
        unfold cellAct
        rw [hr, hrec n (by omega)]
        by_cases hi : i = kickT Q n
        · subst hi
          cases hb : Q.r.testBit (u - 1 - n)
          · simp [ht]
          · simp [cxA, ht, hq]
        · cases hb : Q.r.testBit (u - 1 - n)
          · simp [hi]
          · simp [cxA, update_neq _ _ _ _ hi, hi]
      rw [hcell]
      refine ⟨fun i hi ↦ ?_, fun m hm ↦ ?_⟩
      · dsimp only
        rw [ite_eq_right (hi n (by omega))]
        exact ih1 i (fun m hm ↦ hi m (by omega))
      · dsimp only
        by_cases hmn : m = n
        · subst hmn; rw [ite_eq_left rfl]
        · rw [ite_eq_right (fun h ↦ hmn (kickT_inj Q u m n (by omega) (by omega) h))]
          exact ih2 m (by omega)
  exact key _ le_rfl

/-! ## §5 The trip's label identity -/

theorem rail0_eq_kickT (Q : Inst) (u j m : Nat) (hm : m < kickTrips Q.g u) :
    rail0 Q j = kickT Q m ↔ j = Q.g - 2 - m := by
  have := kickTrips_le Q u
  unfold rail0 kickT
  omega

/-- kick, adder, unkick on a stage-`u` label: the gradient rail becomes `(kickWord + k) % 2^g`
and nothing else changes -/
theorem trip_labels (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (x k : Nat) :
    kickAct Q u (addAct Q.gradBase (Q.g - 2) (kickAct Q u (lab Q u u x k))) =
      lab Q u u x ((kickWord Q u x + k) % 2 ^ Q.g) := by
  have hg := G.g2; have hgb := G.grad_sep; have hbc := G.base_cb
  have hkt := kickTrips_le Q u
  set f0 := lab Q u u x k with hf0
  have hrec0 : ∀ m, m < kickTrips Q.g u → f0 (kickR Q u m) = Q.r.testBit (u - 1 - m) := by
    intro m hm
    have : kickR Q u m = Q.cb + (u - 1 - m) := by unfold kickR; omega
    rw [this, hf0, lab_rec Q G _ _ _ _ _ (by omega)]
  obtain ⟨k1, k2⟩ := kickAct_spec Q G u hu f0 hrec0
  set f1 := kickAct Q u f0 with hf1
  have hctrl : f0 (ctrlW Q u) = x.testBit (Q.w - 1 - u) := by
    rw [ctrlW_eq Q u hu, dataW, hf0, lab_data_lo Q G _ _ _ _ _ (by omega)]
  have f1_rail0 : ∀ j, j < Q.g → f1 (rail0 Q j) = (kickWord Q u x).testBit j := by
    intro j hj
    rw [kickWord_testBit, a_testBit Q u j (by omega), decide_eq_true hj, Bool.true_and]
    by_cases hm : ∃ m, m < kickTrips Q.g u ∧ j = Q.g - 2 - m
    · obtain ⟨m, hm, rfl⟩ := hm
      have he : rail0 Q (Q.g - 2 - m) = kickT Q m := (rail0_eq_kickT Q u _ m hm).mpr rfl
      rw [he, k2 m hm, hctrl, ← he, hf0, lab_rail0 Q G _ _ _ _ _ (by omega),
        aBit_target Q u m hm, Bool.false_xor, Bool.and_comm]
    · rw [aBit_off Q u j (fun m hm' he ↦ hm ⟨m, hm', he⟩), Bool.and_false,
        k1 _ (fun m hm' he ↦ hm ⟨m, hm', (rail0_eq_kickT Q u j m hm').mp he⟩), hf0,
        lab_rail0 Q G _ _ _ _ _ hj]
  have f1_rail1 : ∀ j, j < Q.g → f1 (rail1 Q j) = k.testBit j := fun j hj ↦ by
    rw [k1 _ (fun m hm ↦ by unfold rail1 kickT; omega), hf0, lab_rail1 Q _ _ _ _ _ hj]
  have f1_rail2 : ∀ j, j < Q.g → f1 (rail2 Q j) = false := fun j hj ↦ by
    rw [k1 _ (fun m hm ↦ by unfold rail2 kickT; omega), hf0, lab_rail2 Q G _ _ _ _ _ hj]
  have f1_rest : ∀ i, (∀ j, j < 3 * Q.g → i ≠ Q.gradBase + j) → f1 i = f0 i := fun i hi ↦
    k1 i (fun m hm ↦ by
      have := hi (3 * (Q.g - (1 + m) - 1)) (by omega)
      unfold kickT; exact this)
  obtain ⟨J, hJ⟩ : ∃ J, Q.g = J + 2 := ⟨Q.g - 2, by omega⟩
  have hJ' : Q.g - 2 = J := by omega
  have hclean : ∀ j, j ≤ J + 1 → f1 (Q.gradBase + 3 * j + 2) = false :=
    fun j hj ↦ f1_rail2 j (by omega)
  set f2 := addAct Q.gradBase (Q.g - 2) f1 with hf2
  rw [hJ'] at hf2
  have f2_rail1 : ∀ j, j < Q.g → f2 (rail1 Q j) = (kickWord Q u x + k).testBit j := fun j hj ↦ by
    rw [hf2]
    exact final_target_sum Q.gradBase J f1 hclean (kickWord Q u x) k
      (fun j hj ↦ f1_rail0 j (by omega)) (fun j hj ↦ f1_rail1 j (by omega)) j (by omega)
  have f2_rail0 : ∀ j, j < Q.g → f2 (rail0 Q j) = f1 (rail0 Q j) := fun j hj ↦ by
    rw [hf2]; exact final_read Q.gradBase J f1 hclean j (by omega)
  have f2_rail2 : ∀ j, j < Q.g → f2 (rail2 Q j) = false := fun j hj ↦ by
    rw [hf2]; exact final_carry Q.gradBase J f1 hclean j (by omega)
  have f2_rest : ∀ i, (∀ j, j < 3 * Q.g → i ≠ Q.gradBase + j) → f2 i = f1 i := fun i hi ↦ by
    rw [hf2]
    exact final_rest Q.gradBase J f1 hclean i (fun j hj ↦
      ⟨hi (3 * j) (by omega), hi (3 * j + 1) (by omega), hi (3 * j + 2) (by omega)⟩)
  have hrec2 : ∀ m, m < kickTrips Q.g u → f2 (kickR Q u m) = Q.r.testBit (u - 1 - m) := by
    intro m hm
    rw [f2_rest _ (fun j hj ↦ by unfold kickR; omega),
      f1_rest _ (fun j hj ↦ by unfold kickR; omega)]
    exact hrec0 m hm
  obtain ⟨k1', k2'⟩ := kickAct_spec Q G u hu f2 hrec2
  have hctrl2 : f2 (ctrlW Q u) = x.testBit (Q.w - 1 - u) := by
    rw [f2_rest _ (fun j hj ↦ by unfold ctrlW; omega),
      f1_rest _ (fun j hj ↦ by unfold ctrlW; omega), hctrl]
  funext i
  rcases classify Q G i with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ |
    ⟨j, hj, rfl⟩ | ho
  · rw [lab_rail0 Q G _ _ _ _ _ hj]
    by_cases hm : ∃ m, m < kickTrips Q.g u ∧ j = Q.g - 2 - m
    · obtain ⟨m, hm, rfl⟩ := hm
      have he : rail0 Q (Q.g - 2 - m) = kickT Q m := (rail0_eq_kickT Q u _ m hm).mpr rfl
      rw [he, k2' m hm, ← he, f2_rail0 _ (by omega), f1_rail0 _ (by omega), hctrl2,
        kickWord_testBit, a_testBit Q u _ (by omega), decide_eq_true (by omega), Bool.true_and,
        aBit_target Q u m hm]
      cases x.testBit (Q.w - 1 - u) <;> cases Q.r.testBit (u - 1 - m) <;> rfl
    · rw [k1' _ (fun m hm' he ↦ hm ⟨m, hm', (rail0_eq_kickT Q u j m hm').mp he⟩),
        f2_rail0 j hj, f1_rail0 j hj, kickWord_testBit, a_testBit Q u j (by omega),
        aBit_off Q u j (fun m hm' he ↦ hm ⟨m, hm', he⟩)]
      simp
  · rw [lab_rail1 Q _ _ _ _ _ hj, k1' _ (fun m hm ↦ by unfold rail1 kickT; omega),
      f2_rail1 j hj, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  · rw [lab_rail2 Q G _ _ _ _ _ hj, k1' _ (fun m hm ↦ by unfold rail2 kickT; omega),
      f2_rail2 j hj]
  · rw [k1' (Q.base + j) (fun m hm ↦ by unfold kickT; omega),
      f2_rest (Q.base + j) (fun j' hj' ↦ by omega), f1_rest (Q.base + j) (fun j' hj' ↦ by omega),
      hf0]
    exact lab_congr_k Q _ _ _ _ _ _ (fun j' hj' ↦ by unfold rail1; omega)
  · rw [k1' (Q.cb + j) (fun m hm ↦ by unfold kickT; omega),
      f2_rest (Q.cb + j) (fun j' hj' ↦ by omega), f1_rest (Q.cb + j) (fun j' hj' ↦ by omega), hf0]
    exact lab_congr_k Q _ _ _ _ _ _ (fun j' hj' ↦ by unfold rail1; omega)
  · rw [k1' i (fun m hm ↦ by unfold kickT; exact ho.grad _ (by omega)),
      f2_rest i ho.grad, f1_rest i ho.grad, hf0]
    exact lab_congr_k Q _ _ _ _ _ _
      (fun j' hj' ↦ by unfold rail1; exact ho.grad (3 * j' + 1) (by omega))

/-! ## §6 The phase `ω` and the parsed phase word -/

/-- `ω(m) = exp(2πi m / 2^g)` on an integer argument -/
noncomputable def ω (Q : Inst) (m : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((2 : ℂ) ^ Q.g))

theorem two_pow_ne_zero (Q : Inst) : ((2 : ℂ) ^ Q.g) ≠ 0 := pow_ne_zero _ two_ne_zero

theorem ω_add (Q : Inst) (m n : ℤ) : ω Q (m + n) = ω Q m * ω Q n := by
  unfold ω
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ω_zero (Q : Inst) : ω Q 0 = 1 := by
  unfold ω; simp

theorem ω_period (Q : Inst) (m t : ℤ) : ω Q (m + 2 ^ Q.g * t) = ω Q m := by
  rw [ω_add]
  have : ω Q (2 ^ Q.g * t) = 1 := by
    unfold ω
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((2 ^ Q.g * t : ℤ) : ℂ) / (2 : ℂ) ^ Q.g
        = (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      rw [div_eq_iff (two_pow_ne_zero Q)]
      push_cast
      ring]
    exact Complex.exp_int_mul_two_pi_mul_I t
  rw [this, mul_one]

/-- `ω(-2^(g-1)) = -1`: the Hadamard sign -/
theorem ω_half (Q : Inst) (hg : 1 ≤ Q.g) : ω Q (-(2 ^ (Q.g - 1) : ℕ)) = -1 := by
  unfold ω
  have h2 : (2 : ℂ) ^ Q.g = 2 * (2 : ℂ) ^ (Q.g - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-(2 ^ (Q.g - 1) : ℕ) : ℤ) : ℂ) / (2 : ℂ) ^ Q.g
      = -((Real.pi : ℂ) * Complex.I) by
    rw [h2, div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero _ two_ne_zero))]
    push_cast
    ring]
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem ω_sign (Q : Inst) (hg : 1 ≤ Q.g) (b : Bool) :
    ω Q (-((if b then 1 else 0) * 2 ^ (Q.g - 1) : ℕ)) = if b then (-1 : ℂ) else 1 := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, zero_mul, Nat.cast_zero, neg_zero, ω_zero]
  · simp only [ite_true, one_mul]
    exact ω_half Q hg

/-! ### the phase word `P` -/

theorem P_succ (Q : Inst) (s x : Nat) (hs : s < Q.w) :
    P Q s x = bitN x (Q.w - 1 - s) * term Q s + P Q (s + 1) x := by
  unfold P
  rw [show Q.w - s = (Q.w - (s + 1)) + 1 by omega, Finset.sum_range_succ', add_comm, add_zero]
  congr 1
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [show s + (i + 1) = s + 1 + i by omega]

theorem P_top (Q : Inst) (s : Nat) (hs : Q.w ≤ s) (x : Nat) : P Q s x = 0 := by
  unfold P
  rw [show Q.w - s = 0 by omega]
  simp

/-- `P s` reads only the low `w - s` bits of `x` -/
theorem P_congr (Q : Inst) (s x y : Nat) (h : ∀ j, j < Q.w - s → x.testBit j = y.testBit j) :
    P Q s x = P Q s y := by
  unfold P
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  unfold bitN
  rw [h _ (by omega)]

/-- the low bits are unchanged by adding the top bit -/
theorem testBit_add_top (p x j : Nat) (hx : x < 2 ^ p) (hj : j < p) :
    (2 ^ p + x).testBit j = x.testBit j := Nat.testBit_two_pow_add_gt hj x

theorem testBit_top (p x : Nat) (hx : x < 2 ^ p) : (2 ^ p + x).testBit p = true := by
  rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]; rfl

theorem testBit_low_top (p x : Nat) (hx : x < 2 ^ p) : x.testBit p = false :=
  Nat.testBit_lt_two_pow hx

/-- the phase of the top stage splits off -/
theorem P_split (Q : Inst) (u : Nat) (hu : u < Q.w) (x : Nat) (hx : x < 2 ^ (Q.w - 1 - u)) :
    P Q u x = P Q (u + 1) x ∧
    P Q u (2 ^ (Q.w - 1 - u) + x) = term Q u + P Q (u + 1) x := by
  have hlow : P Q (u + 1) (2 ^ (Q.w - 1 - u) + x) = P Q (u + 1) x :=
    P_congr Q _ _ _ (fun j hj ↦ testBit_add_top _ _ _ hx (by omega))
  constructor
  · rw [P_succ Q u x hu, bitN, testBit_low_top _ _ hx]
    simp
  · rw [P_succ Q u _ hu, bitN, testBit_top _ _ hx, hlow]
    simp

/-! ## §7 The stage split of the labels -/

section stage
variable (Q : Inst) (G : Geo Q) (u : Nat) (hu : u < Q.w) (x k : Nat) (hx : x < 2 ^ (Q.w - 1 - u))
include G hu hx

theorem lab_stage_lo : lab Q u u x k (dataW Q u) = false := by
  unfold dataW
  rw [lab_data_lo Q G _ _ _ _ _ (by omega)]
  exact testBit_low_top _ _ hx

theorem lab_stage_hi : lab Q u u (2 ^ (Q.w - 1 - u) + x) k (dataW Q u) = true := by
  unfold dataW
  rw [lab_data_lo Q G _ _ _ _ _ (by omega)]
  exact testBit_top _ _ hx

theorem lab_next_data : lab Q (u + 1) u x k (dataW Q u) = Q.r.testBit u := by
  unfold dataW
  rw [lab_data_hi Q G _ _ _ _ _ (by omega) (by omega)]
  congr 1; omega

theorem lab_next_rec : lab Q (u + 1) u x k (Q.cb + u) = false := by
  have := G.grad_sep; have := G.base_cb
  unfold lab
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- away from the stage wire, the stage-`u` label at `x` is the next label at `x` -/
theorem lab_stage_lo_off (i : Nat) (hi : i ≠ dataW Q u) :
    lab Q u u x k i = lab Q (u + 1) u x k i := by
  have := G.grad_sep; have := G.base_cb
  unfold dataW at hi
  unfold lab
  by_cases h1 : Q.gradBase ≤ i ∧ i < Q.gradBase + 3 * Q.g ∧ (i - Q.gradBase) % 3 = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : Q.base ≤ i ∧ i < Q.base + (Q.w - (u + 1))
    · rw [ite_eq_left h2, ite_eq_left ⟨h2.1, by omega⟩]
    · rw [ite_eq_right h2]
      by_cases h3 : Q.base ≤ i ∧ i < Q.base + (Q.w - u)
      · exact absurd (by omega) hi
      · rw [ite_eq_right h3]
        by_cases h4 : Q.base + (Q.w - u) ≤ i ∧ i < Q.base + Q.w
        · rw [ite_eq_left h4, ite_eq_left ⟨by omega, h4.2⟩]
        · rw [ite_eq_right h4,
            ite_eq_right (show ¬ (Q.base + (Q.w - (u + 1)) ≤ i ∧ i < Q.base + Q.w) by omega)]

/-- away from the stage wire, the stage-`u` label at `2^p + x` is the next label at `x` -/
theorem lab_stage_hi_off (i : Nat) (hi : i ≠ dataW Q u) :
    lab Q u u (2 ^ (Q.w - 1 - u) + x) k i = lab Q (u + 1) u x k i := by
  have := G.grad_sep; have := G.base_cb
  unfold dataW at hi
  unfold lab
  by_cases h1 : Q.gradBase ≤ i ∧ i < Q.gradBase + 3 * Q.g ∧ (i - Q.gradBase) % 3 = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : Q.base ≤ i ∧ i < Q.base + (Q.w - (u + 1))
    · rw [ite_eq_left h2, ite_eq_left ⟨h2.1, by omega⟩]
      exact testBit_add_top _ _ _ hx (by omega)
    · rw [ite_eq_right h2]
      by_cases h3 : Q.base ≤ i ∧ i < Q.base + (Q.w - u)
      · exact absurd (by omega) hi
      · rw [ite_eq_right h3]
        by_cases h4 : Q.base + (Q.w - u) ≤ i ∧ i < Q.base + Q.w
        · rw [ite_eq_left h4, ite_eq_left ⟨by omega, h4.2⟩]
        · rw [ite_eq_right h4,
            ite_eq_right (show ¬ (Q.base + (Q.w - (u + 1)) ≤ i ∧ i < Q.base + Q.w) by omega)]

theorem update_stage_lo (b : Bool) :
    update (lab Q u u x k) (dataW Q u) b = update (lab Q (u + 1) u x k) (dataW Q u) b := by
  funext i
  by_cases hi : i = dataW Q u
  · subst hi; simp
  · rw [update_neq _ _ _ _ hi, update_neq _ _ _ _ hi, lab_stage_lo_off Q G u hu x k hx i hi]

theorem update_stage_hi (b : Bool) :
    update (lab Q u u (2 ^ (Q.w - 1 - u) + x) k) (dataW Q u) b =
      update (lab Q (u + 1) u x k) (dataW Q u) b := by
  funext i
  by_cases hi : i = dataW Q u
  · subst hi; simp
  · rw [update_neq _ _ _ _ hi, update_neq _ _ _ _ hi, lab_stage_hi_off Q G u hu x k hx i hi]

theorem update_stage_self :
    update (lab Q (u + 1) u x k) (dataW Q u) (Q.r.testBit u) = lab Q (u + 1) u x k := by
  rw [← lab_next_data Q G u hu x k hx]
  exact update_self _ _

theorem update_stage_rec :
    update (lab Q (u + 1) u x k) (Q.cb + u) (Q.r.testBit u) = lab Q (u + 1) (u + 1) x k := by
  have := G.grad_sep; have := G.base_cb
  funext i
  by_cases hi : i = Q.cb + u
  · subst hi
    rw [update_eq, lab_rec Q G _ _ _ _ _ (by omega)]
  · rw [update_neq _ _ _ _ hi]
    unfold lab
    by_cases h1 : Q.gradBase ≤ i ∧ i < Q.gradBase + 3 * Q.g ∧ (i - Q.gradBase) % 3 = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : Q.base ≤ i ∧ i < Q.base + (Q.w - (u + 1))
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : Q.base + (Q.w - (u + 1)) ≤ i ∧ i < Q.base + Q.w
        · rw [ite_eq_left h3, ite_eq_left h3]
        · rw [ite_eq_right h3, ite_eq_right h3]
          by_cases h4 : Q.cb ≤ i ∧ i < Q.cb + u
          · rw [ite_eq_left h4, ite_eq_left ⟨h4.1, by omega⟩]
          · rw [ite_eq_right h4, ite_eq_right (by omega)]

end stage

#verify_clean classify
#verify_clean a_testBit
#verify_clean kickAct_spec
#verify_clean trip_labels
#verify_clean ω_period
#verify_clean ω_half
#verify_clean P_split
#verify_clean update_stage_rec

end FormalRV.Audit.Gidney2025.HoareQftMeasureState
