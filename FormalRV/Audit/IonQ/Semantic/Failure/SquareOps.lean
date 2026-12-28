import FormalRV.Audit.IonQ.Semantic.Failure.Ops

/-!
# The failing targets of the square-subtract's operations

The square-subtract (`Run.SquareArith`) runs wrap additions and subtractions into a window of
the target, local digits, wrap digits and the subtraction of `G`.  For each, a bound on the targets
on which its exactness predicate fails, the addend fixed, and the facts that make each a step of a
run (`Count.Step`): its value stays below the register's top.

* `setRegN_lt`, `wrapVal_lt`, `complCVal_lt`, `wrapSubVal_lt`, `digitVal_lt`, `cdigVal_lt`;
* `wrapS_inj`, `wrapS_add`, `wrapVal_eq_wrapS`: the window's sum written over the target is a
  bijection, and the wrap addition is it plus `K` after a carry when the low bits do not overflow;
* `card_not_wrapExact` (`K·2^(t + w − kap)`), `card_not_wrapSubExact`
  (`3·K + 4·K·2^(t + w − kap)`), `card_not_localSubExact` and `card_not_digitExact`
  (`K + 3·K·2^(n − kap) + 2·2^(n − rr)`);
* `complCVal_inj`, `card_not_wrapOk_complC`: the phase comparison at the complemented target,
  `2^(t + w − del)`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Failure

open Finset
open FormalRV.Audit.IonQ.Compilation.Run
open FormalRV.Audit.Shared.WordContract (setRegN testBit_setRegN)
open scoped Classical

/-! ## Values below the register's top -/

theorem lt_mul_add {a B c M : Nat} (ha : a < B) (hc : c < M) : a + B * c < B * M := by
  have h := Nat.mul_le_mul_left B (show c + 1 ≤ M by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  linarith

/-- A register written into a word below `2^M` keeps it below `2^M`. -/
theorem setRegN_lt {z base m v M : Nat} (hz : z < 2 ^ M) (hb : base + m ≤ M) :
    setRegN z base m v < 2 ^ M := by
  unfold setRegN
  have h1 : z % 2 ^ base + 2 ^ base * (v % 2 ^ m) < 2 ^ base * 2 ^ m :=
    lt_mul_add (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  have h3 : z >>> (base + m) < 2 ^ (M - (base + m)) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      Nat.sub_add_cancel hb]
    exact hz
  have := lt_mul_add (B := 2 ^ (base + m)) (by rw [pow_add]; exact h1) h3
  rwa [← pow_add, Nat.add_sub_cancel' hb] at this

theorem wrapVal_lt {w kap t K X T : Nat} (hT : T < 2 ^ (t + w)) (hk : kap ≤ t + w) :
    wrapVal w kap t K X T < 2 ^ (t + w) :=
  setRegN_lt (setRegN_lt hT le_rfl) (by omega)

theorem complCVal_lt (n kap K T : Nat) : complCVal n kap K T < 2 ^ n := cmplN_lt _ _

theorem wrapSubVal_lt (w kap t K X T : Nat) : wrapSubVal w kap t K X T < 2 ^ (t + w) :=
  complCVal_lt _ _ _ _

theorem digitVal_lt {sg n kap K w rr t X T : Nat} (hT : T < 2 ^ n) (h : t + (w + rr) ≤ n) :
    digitVal sg n kap K w rr t X T < 2 ^ n := by
  unfold digitVal
  split_ifs
  · exact setRegN_lt hT h
  · exact complCVal_lt _ _ _ _

theorem cdigVal_lt {sg n kap K d X T : Nat} (hT : T < 2 ^ n) (hd : d ≤ n) (hk : kap ≤ n) :
    cdigVal sg n kap K d X T < 2 ^ n := by
  unfold cdigVal
  split_ifs
  · have := wrapVal_lt (w := n - d) (t := d) (kap := kap) (K := K) (X := X)
      (by rwa [Nat.add_sub_cancel' hd]) (by omega)
    rwa [Nat.add_sub_cancel' hd] at this
  · have := wrapSubVal_lt (n - d) kap d K X T
    rwa [Nat.add_sub_cancel' hd] at this

/-! ## The window's sum written over the target -/

theorem wrapS_lt {w t X T : Nat} : wrapS w t X T < 2 ^ (t + w) := by
  unfold wrapS
  rw [pow_add]
  exact lt_mul_add (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))

/-- **The window's sum written over the target is a bijection of the targets of `t + w` bits.** -/
theorem wrapS_inj {w t X T1 T2 : Nat} (h1 : T1 < 2 ^ (t + w)) (h2 : T2 < 2 ^ (t + w))
    (h : wrapS w t X T1 = wrapS w t X T2) : T1 = T2 := by
  unfold wrapS at h
  have hlo : T1 % 2 ^ t = T2 % 2 ^ t := by
    have := congrArg (· % 2 ^ t) h
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_mod] using this
  have hhi : (X % 2 ^ w + T1 / 2 ^ t) % 2 ^ w = (X % 2 ^ w + T2 / 2 ^ t) % 2 ^ w := by
    rw [hlo] at h
    have := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hd := Nat.ModEq.add_left_cancel' (X % 2 ^ w) hhi
  unfold Nat.ModEq at hd
  have q1 : T1 / 2 ^ t < 2 ^ w := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact h1)
  have q2 : T2 / 2 ^ t < 2 ^ w := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact h2)
  rw [Nat.mod_eq_of_lt q1, Nat.mod_eq_of_lt q2] at hd
  have e1 := Nat.mod_add_div T1 (2 ^ t)
  have e2 := Nat.mod_add_div T2 (2 ^ t)
  rw [hlo, hd] at e1
  exact e1.symm.trans e2

/-- The window's sum written over the target, with the carry out of the window put back: the
target plus the addend at `2^t`. -/
theorem wrapS_add {w t X T : Nat} (hT : T < 2 ^ (t + w)) :
    wrapS w t X T + (if wrapC w t X T then 2 ^ (t + w) else 0) = T + 2 ^ t * (X % 2 ^ w) := by
  unfold wrapS wrapC
  have hTh : T / 2 ^ t < 2 ^ w := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hT)
  have hx := Nat.mod_lt X (show 0 < 2 ^ w by positivity)
  have hTd := Nat.mod_add_div T (2 ^ t)
  have hA : (X % 2 ^ w + T / 2 ^ t) % 2 ^ w +
      (if 2 ^ w ≤ X % 2 ^ w + T / 2 ^ t then 2 ^ w else 0) = X % 2 ^ w + T / 2 ^ t := by
    by_cases hc : 2 ^ w ≤ X % 2 ^ w + T / 2 ^ t
    · rw [ite_eq_left hc, Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [ite_eq_right hc, Nat.mod_eq_of_lt (by omega), Nat.add_zero]
  have hm := congrArg (fun z ↦ 2 ^ t * z) hA
  simp only [Nat.mul_add] at hm
  by_cases hc : 2 ^ w ≤ X % 2 ^ w + T / 2 ^ t
  · rw [ite_eq_left hc] at hm ⊢
    rw [pow_add]
    linarith
  · rw [ite_eq_right hc] at hm ⊢
    simp only [Nat.mul_zero, Nat.add_zero] at hm ⊢
    linarith

/-- **The wrap addition without an overflow of its low bits**: the window's sum written over the
target, and `K` after a carry. -/
theorem wrapVal_eq_wrapS {w kap t K X T : Nat} (hT : T < 2 ^ (t + w))
    (hov : wrapS w t X T % 2 ^ kap + (if wrapC w t X T then K else 0) < 2 ^ kap) :
    wrapVal w kap t K X T = wrapS w t X T + (if wrapC w t X T then K else 0) := by
  have h1 := wrapVal_gen (K := K) hT hov
  have h2 := wrapS_add (X := X) hT
  split_ifs at h1 h2 ⊢ <;> omega

/-! ## Counts of the square-subtract's operations -/

/-- **The wrap addition into the top `w` bits fails on at most `K·2^(t + w − kap)` targets.** -/
theorem card_not_wrapExact {w kap t K X : Nat} (hk : kap ≤ t + w) :
    ((range (2 ^ (t + w))).filter (fun V ↦ ¬ WrapExact w kap t K X V)).card ≤
      K * 2 ^ (t + w - kap) := by
  refine (card_le_card_of_injOn (t := (range (2 ^ (t + w))).filter
      (fun W ↦ W / 2 ^ 0 % 2 ^ kap ∈ Ico (2 ^ kap - K) (2 ^ kap)))
    (fun V ↦ wrapS w t X V) (fun V hV ↦ ?_) (fun a ha b hb h ↦ ?_)).trans
    ((card_window_le (t + w) 0 kap (by omega) _).trans ?_)
  · simp only [mem_coe, mem_filter, mem_range, WrapExact, not_and_or, not_lt] at hV ⊢
    refine ⟨wrapS_lt, ?_⟩
    rw [pow_zero, Nat.div_one, mem_Ico]
    have := Nat.mod_lt (wrapS w t X V) (show 0 < 2 ^ kap by positivity)
    rcases hV.2 with h | h
    · omega
    · split_ifs at h <;> omega
  · simp only [mem_coe, mem_filter, mem_range] at ha hb
    exact wrapS_inj ha.1 hb.1 h
  · rw [Nat.card_Ico]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Inputs sent injectively to numbers below `2^M` whose low `m` bits lie in `B`. -/
theorem card_le_of_inj_window {s : Finset Nat} {f : Nat → Nat} {M m : Nat} {B : Finset Nat}
    (hm : m ≤ M) (hf : ∀ x ∈ s, f x < 2 ^ M ∧ f x % 2 ^ m ∈ B) (hinj : Set.InjOn f s) :
    s.card ≤ B.card * 2 ^ (M - m) := by
  refine (card_le_card_of_injOn (t := (range (2 ^ M)).filter (fun W ↦ W / 2 ^ 0 % 2 ^ m ∈ B))
    f (fun x hx ↦ ?_) hinj).trans (card_window_le M 0 m (by omega) B)
  simp only [mem_coe, mem_filter, mem_range, pow_zero, Nat.div_one]
  exact hf x hx

/-- Inputs sent injectively into `[a, b)`. -/
theorem card_le_of_inj_Ico {s : Finset Nat} {f : Nat → Nat} {a b : Nat}
    (hf : ∀ x ∈ s, f x ∈ Ico a b) (hinj : Set.InjOn f s) : s.card ≤ b - a := by
  refine (card_le_card_of_injOn (t := Ico a b) f (fun x hx ↦ hf x hx) hinj).trans ?_
  rw [Nat.card_Ico]

/-- **The wrap subtraction into the top `w` bits fails on at most `3·K + 4·K·2^(t + w − kap)`
targets**: its two complements and its wrap addition, the complement a bijection of the targets
below `2^(t + w) − K`. -/
theorem card_not_wrapSubExact {w kap t K X : Nat} (hk : kap ≤ t + w) (hK : K ≤ 2 ^ kap) :
    ((range (2 ^ (t + w))).filter (fun V ↦ ¬ WrapSubExact w kap t K X V)).card ≤
      3 * K + 4 * (K * 2 ^ (t + w - kap)) := by
  set N := 2 ^ (t + w) with hN
  have hKN : 2 ^ kap ≤ N := Nat.pow_le_pow_right (by norm_num) hk
  set C : Nat → Nat := fun V ↦ N - 1 - V - K with hC
  set A : Nat → Prop := fun V ↦ V + K < N with hA
  set C3 : Nat → Prop := fun V ↦ wrapS w t X (C V) % 2 ^ kap +
    (if wrapC w t X (C V) then K else 0) < 2 ^ kap with hC3
  have hsub : (range N).filter (fun V ↦ ¬ WrapSubExact w kap t K X V) ⊆
      (((range N).filter (fun V ↦ ¬ A V) ∪ (range N).filter (fun V ↦ ¬ (V % 2 ^ kap + K < 2 ^ kap)))
        ∪ (range N).filter (fun V ↦ A V ∧ ¬ C3 V)) ∪
      ((range N).filter (fun V ↦ A V ∧ C3 V ∧ ¬ (wrapVal w kap t K X (C V) + K < N)) ∪
        (range N).filter (fun V ↦ A V ∧ C3 V ∧
          ¬ (wrapVal w kap t K X (C V) % 2 ^ kap + K < 2 ^ kap))) := by
    intro V hV
    simp only [mem_filter, mem_range, mem_union, WrapSubExact, not_and_or] at hV ⊢
    rcases hV with ⟨hV, h | h | h | h | h⟩
    · exact Or.inl (Or.inl (Or.inl ⟨hV, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hV, h⟩))
    · by_cases ha : A V
      · exact Or.inl (Or.inr ⟨hV, ha, h⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨hV, ha⟩))
    · by_cases ha : A V
      · by_cases hc : C3 V
        · exact Or.inr (Or.inl ⟨hV, ha, hc, h⟩)
        · exact Or.inl (Or.inr ⟨hV, ha, hc⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨hV, ha⟩))
    · by_cases ha : A V
      · by_cases hc : C3 V
        · exact Or.inr (Or.inr ⟨hV, ha, hc, h⟩)
        · exact Or.inl (Or.inr ⟨hV, ha, hc⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨hV, ha⟩))
  have hCinj : Set.InjOn (fun V ↦ wrapS w t X (C V))
    ((range N).filter (fun V ↦ A V) : Set Nat) := by
    intro a ha b hb h
    simp only [mem_coe, mem_filter, mem_range, hA] at ha hb
    have := wrapS_inj (show C a < 2 ^ (t + w) by simp only [hC]; omega)
      (show C b < 2 ^ (t + w) by simp only [hC]; omega) h
    simp only [hC] at this
    omega
  have b1 : ((range N).filter (fun V ↦ ¬ A V)).card ≤ K := by
    refine (card_le_of_inj_Ico (f := id) (a := N - K) (b := N) (fun V hV ↦ ?_)
      (fun a _ b _ h ↦ h)).trans (by omega)
    simp only [mem_filter, mem_range, hA, mem_Ico, id] at hV ⊢; omega
  have b2 : ((range N).filter (fun V ↦ ¬ (V % 2 ^ kap + K < 2 ^ kap))).card ≤
      K * 2 ^ (t + w - kap) := by
    refine (card_le_of_inj_window (f := id) (M := t + w) (m := kap)
      (B := Ico (2 ^ kap - K) (2 ^ kap)) hk (fun V hV ↦ ?_) (fun a _ b _ h ↦ h)).trans ?_
    · simp only [mem_filter, mem_range, mem_Ico, id] at hV ⊢
      exact ⟨hV.1, by omega, Nat.mod_lt _ (by positivity)⟩
    · rw [Nat.card_Ico]; exact Nat.mul_le_mul_right _ (by omega)
  have b3 : ((range N).filter (fun V ↦ A V ∧ ¬ C3 V)).card ≤ K * 2 ^ (t + w - kap) := by
    refine (card_le_of_inj_window (f := fun V ↦ wrapS w t X (C V)) (M := t + w) (m := kap)
      (B := Ico (2 ^ kap - K) (2 ^ kap)) hk (fun V hV ↦ ?_) ?_).trans ?_
    · simp only [mem_filter, mem_range, mem_Ico, hC3, not_lt] at hV ⊢
      have := Nat.mod_lt (wrapS w t X (C V)) (show 0 < 2 ^ kap by positivity)
      refine ⟨wrapS_lt, ?_, this⟩
      split_ifs at hV <;> omega
    · exact hCinj.mono fun V hV ↦ by
        simp only [mem_coe, mem_filter] at hV ⊢; exact ⟨hV.1, hV.2.1⟩
    · rw [Nat.card_Ico]; exact Nat.mul_le_mul_right _ (by omega)
  have b4 : ((range N).filter (fun V ↦ A V ∧ C3 V ∧
      ¬ (wrapVal w kap t K X (C V) + K < N))).card ≤ 2 * K := by
    refine (card_le_of_inj_Ico (f := fun V ↦ wrapS w t X (C V)) (a := N - 2 * K) (b := N)
      (fun V hV ↦ ?_) ?_).trans (by omega)
    · simp only [mem_filter, mem_range, mem_Ico, not_lt] at hV ⊢
      have hCl : C V < 2 ^ (t + w) := by simp only [hC, hA] at hV ⊢; omega
      rw [wrapVal_eq_wrapS hCl hV.2.2.1] at hV
      refine ⟨?_, wrapS_lt⟩
      split_ifs at hV <;> omega
    · exact hCinj.mono fun V hV ↦ by
        simp only [mem_coe, mem_filter] at hV ⊢; exact ⟨hV.1, hV.2.1⟩
  have b5 : ((range N).filter (fun V ↦ A V ∧ C3 V ∧
      ¬ (wrapVal w kap t K X (C V) % 2 ^ kap + K < 2 ^ kap))).card ≤
      2 * K * 2 ^ (t + w - kap) := by
    refine (card_le_of_inj_window (f := fun V ↦ wrapS w t X (C V)) (M := t + w) (m := kap)
      (B := Ico (2 ^ kap - 2 * K) (2 ^ kap)) hk (fun V hV ↦ ?_) ?_).trans ?_
    · simp only [mem_filter, mem_range, mem_Ico, not_lt] at hV ⊢
      have hCl : C V < 2 ^ (t + w) := by simp only [hC, hA] at hV ⊢; omega
      have hc3 := hV.2.2.1
      simp only [hC3] at hc3
      rw [wrapVal_eq_wrapS hCl hc3] at hV
      have hm := Nat.mod_lt (wrapS w t X (C V)) (show 0 < 2 ^ kap by positivity)
      have hd := Nat.mod_add_div (wrapS w t X (C V)) (2 ^ kap)
      refine ⟨wrapS_lt, ?_, hm⟩
      have e : (wrapS w t X (C V) + (if wrapC w t X (C V) then K else 0)) % 2 ^ kap =
          wrapS w t X (C V) % 2 ^ kap + (if wrapC w t X (C V) then K else 0) := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show (if wrapC w t X (C V) then K else 0) < 2 ^ kap by
          split_ifs at hc3 ⊢ <;> omega), Nat.mod_eq_of_lt hc3]
      rw [e] at hV
      split_ifs at hV <;> omega
    · exact hCinj.mono fun V hV ↦ by
        simp only [mem_coe, mem_filter] at hV ⊢; exact ⟨hV.1, hV.2.1⟩
    · rw [Nat.card_Ico]; exact Nat.mul_le_mul_right _ (by omega)
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  have u1 := (card_union_le (((range N).filter (fun V ↦ ¬ A V)) ∪ _) _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add b1 b2)) b3)
  have u2 := (card_union_le _ _).trans (Nat.add_le_add b4 b5)
  have := Nat.add_le_add u1 u2
  refine this.trans (le_of_eq ?_)
  ring

/-- **The subtraction from a window fails on at most `K + 3·K·2^(n − kap) + 2·2^(n − rr)` targets**:
its complements, the window's addition carrying out, and a target below the subtracted slice. -/
theorem card_not_localSubExact {n kap K w rr t X : Nat} (hk : kap ≤ n) (hK : K ≤ 2 ^ kap)
    (htw : t + (w + rr) ≤ n) :
    ((range (2 ^ n)).filter (fun V ↦ ¬ LocalSubExact n kap K w rr t X V)).card ≤
      K + 3 * (K * 2 ^ (n - kap)) + 2 * 2 ^ (n - rr) := by
  set N := 2 ^ n with hN
  have hKN : 2 ^ kap ≤ N := Nat.pow_le_pow_right (by norm_num) hk
  have hxs := Nat.mod_lt X (show 0 < 2 ^ w by positivity)
  have htw2 : 2 ^ t * 2 ^ w ≤ 2 ^ (n - rr) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (range N).filter (fun V ↦ ¬ LocalSubExact n kap K w rr t X V) ⊆
      (((range N).filter (fun V ↦ ¬ (V + K < N)) ∪
        (range N).filter (fun V ↦ ¬ (V % 2 ^ kap + K < 2 ^ kap))) ∪
        (range N).filter (fun V ↦ V + K < N ∧
          ¬ ((N - 1 - V - K) / 2 ^ t % 2 ^ (w + rr) + X % 2 ^ w < 2 ^ (w + rr)))) ∪
      ((range N).filter (fun V ↦ ¬ (2 ^ t * (X % 2 ^ w) ≤ V)) ∪
        (range N).filter (fun V ↦ V + K < N ∧
          ¬ ((N - 1 - V - K + 2 ^ t * (X % 2 ^ w)) % 2 ^ kap + K < 2 ^ kap))) := by
    intro V hV
    simp only [mem_filter, mem_range, mem_union, LocalSubExact, not_and_or] at hV ⊢
    rcases hV with ⟨hV, h | h | h | h | h⟩
    · exact Or.inl (Or.inl (Or.inl ⟨hV, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hV, h⟩))
    · by_cases ha : V + K < N
      · exact Or.inl (Or.inr ⟨hV, ha, h⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨hV, ha⟩))
    · exact Or.inr (Or.inl ⟨hV, h⟩)
    · by_cases ha : V + K < N
      · exact Or.inr (Or.inr ⟨hV, ha, h⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨hV, ha⟩))
  have b1 : ((range N).filter (fun V ↦ ¬ (V + K < N))).card ≤ K := by
    refine (card_le_of_inj_Ico (f := id) (a := N - K) (b := N) (fun V hV ↦ ?_)
      (fun a _ b _ h ↦ h)).trans (by omega)
    simp only [mem_filter, mem_range, mem_Ico, id] at hV ⊢; omega
  have b2 : ((range N).filter (fun V ↦ ¬ (V % 2 ^ kap + K < 2 ^ kap))).card ≤
      K * 2 ^ (n - kap) := by
    refine (card_le_of_inj_window (f := id) (M := n) (m := kap) (B := Ico (2 ^ kap - K) (2 ^ kap))
      hk (fun V hV ↦ ?_) (fun a _ b _ h ↦ h)).trans ?_
    · simp only [mem_filter, mem_range, mem_Ico, id] at hV ⊢
      exact ⟨hV.1, by omega, Nat.mod_lt _ (by positivity)⟩
    · rw [Nat.card_Ico]; exact Nat.mul_le_mul_right _ (by omega)
  have b3 : ((range N).filter (fun V ↦ V + K < N ∧
      ¬ ((N - 1 - V - K) / 2 ^ t % 2 ^ (w + rr) + X % 2 ^ w < 2 ^ (w + rr)))).card ≤
      2 ^ (n - rr) := by
    refine (card_le_card_of_injOn (t := (range N).filter (fun W ↦ W / 2 ^ t % 2 ^ (w + rr) ∈
        Ico (2 ^ (w + rr) - 2 ^ w) (2 ^ (w + rr)))) (fun V ↦ N - 1 - V - K) (fun V hV ↦ ?_)
      (fun a ha b hb h ↦ ?_)).trans ((card_window_le n t (w + rr) (by omega) _).trans ?_)
    · simp only [mem_coe, mem_filter, mem_range, mem_Ico, not_lt] at hV ⊢
      have := Nat.mod_lt ((N - 1 - V - K) / 2 ^ t) (show 0 < 2 ^ (w + rr) by positivity)
      have hw : 2 ^ w ≤ 2 ^ (w + rr) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact ⟨by omega, by omega, this⟩
    · simp only [mem_coe, mem_filter, mem_range] at ha hb
      have h' : N - 1 - a - K = N - 1 - b - K := h
      omega
    · rw [Nat.card_Ico, show 2 ^ (w + rr) - (2 ^ (w + rr) - 2 ^ w) = 2 ^ w by
        have : 2 ^ w ≤ 2 ^ (w + rr) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega, ← pow_add]
      exact le_of_eq (by congr 1; omega)
  have b4 : ((range N).filter (fun V ↦ ¬ (2 ^ t * (X % 2 ^ w) ≤ V))).card ≤ 2 ^ (n - rr) := by
    refine (card_le_of_inj_Ico (f := id) (a := 0) (b := 2 ^ t * 2 ^ w) (fun V hV ↦ ?_)
      (fun a _ b _ h ↦ h)).trans (by omega)
    simp only [mem_filter, mem_range, mem_Ico, id, not_le] at hV ⊢
    have := Nat.mul_le_mul_left (2 ^ t) (show X % 2 ^ w ≤ 2 ^ w by omega)
    omega
  have b5 : ((range N).filter (fun V ↦ V + K < N ∧
      ¬ ((N - 1 - V - K + 2 ^ t * (X % 2 ^ w)) % 2 ^ kap + K < 2 ^ kap))).card ≤
      2 * (K * 2 ^ (n - kap)) := by
    refine (card_le_of_inj_window (f := fun V ↦ N - 1 - V - K + 2 ^ t * (X % 2 ^ w)) (M := n + 1)
      (m := kap) (B := Ico (2 ^ kap - K) (2 ^ kap)) (by omega) (fun V hV ↦ ?_)
      (fun a ha b hb h ↦ ?_)).trans ?_
    · simp only [mem_filter, mem_range, mem_Ico, not_lt] at hV ⊢
      have := Nat.mod_lt (N - 1 - V - K + 2 ^ t * (X % 2 ^ w)) (show 0 < 2 ^ kap by positivity)
      have hs : 2 ^ t * (X % 2 ^ w) < N := by
        have : 2 ^ t * (X % 2 ^ w) < 2 ^ t * 2 ^ w := (Nat.mul_lt_mul_left (by positivity)).mpr hxs
        have h2 : 2 ^ (n - rr) ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact ⟨by rw [pow_succ, ← hN]; omega, by omega, this⟩
    · simp only [mem_coe, mem_filter, mem_range] at ha hb
      have h' : N - 1 - a - K + 2 ^ t * (X % 2 ^ w) = N - 1 - b - K + 2 ^ t * (X % 2 ^ w) := h
      omega
    · rw [Nat.card_Ico, show n + 1 - kap = (n - kap) + 1 by omega, pow_succ]
      have : 2 ^ kap - (2 ^ kap - K) ≤ K := by omega
      calc (2 ^ kap - (2 ^ kap - K)) * (2 ^ (n - kap) * 2) ≤ K * (2 ^ (n - kap) * 2) :=
            Nat.mul_le_mul_right _ this
        _ = 2 * (K * 2 ^ (n - kap)) := by ring
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have u1 := (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add b1 b2)) b3)
  have u2 := (card_union_le _ _).trans (Nat.add_le_add b4 b5)
  have := Nat.add_le_add u1 u2
  refine this.trans (le_of_eq ?_)
  ring

/-- **A digit fails on at most `K + 3·K·2^(n − kap) + 2·2^(n − rr)` targets**: an addition into
the window carrying out, or the subtraction's failures. -/
theorem card_not_digitExact {sg n kap K w rr t X : Nat} (hk : kap ≤ n) (hK : K ≤ 2 ^ kap)
    (htw : t + (w + rr) ≤ n) :
    ((range (2 ^ n)).filter (fun V ↦ ¬ DigitExact sg n kap K w rr t X V)).card ≤
      K + 3 * (K * 2 ^ (n - kap)) + 2 * 2 ^ (n - rr) := by
  unfold DigitExact
  by_cases hs : sg = 0
  · simp only [ite_eq_left hs]
    have hxs := Nat.mod_lt X (show 0 < 2 ^ w by positivity)
    refine (card_le_card_of_injOn (t := (range (2 ^ n)).filter (fun W ↦ W / 2 ^ t % 2 ^ (w + rr) ∈
        Ico (2 ^ (w + rr) - 2 ^ w) (2 ^ (w + rr)))) id (fun V hV ↦ ?_)
      (fun a _ b _ h ↦ h)).trans ((card_window_le n t (w + rr) (by omega) _).trans ?_)
    · simp only [mem_coe, mem_filter, mem_range, mem_Ico, not_lt, id] at hV ⊢
      have := Nat.mod_lt (V / 2 ^ t) (show 0 < 2 ^ (w + rr) by positivity)
      exact ⟨hV.1, by omega, this⟩
    · rw [Nat.card_Ico, show 2 ^ (w + rr) - (2 ^ (w + rr) - 2 ^ w) = 2 ^ w by
        have : 2 ^ w ≤ 2 ^ (w + rr) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega, ← pow_add, show w + (n - (w + rr)) = n - rr by omega]
      omega
  · simp only [ite_eq_right hs]
    exact card_not_localSubExact hk hK htw

/-! ## The complement with `K` added into the low bits -/

/-- **The complement with `K` added into the low bits is a bijection of the `n`-bit targets.** -/
theorem complCVal_inj {n kap K T1 T2 : Nat} (hk : kap ≤ n) (h1 : T1 < 2 ^ n) (h2 : T2 < 2 ^ n)
    (h : complCVal n kap K T1 = complCVal n kap K T2) : T1 = T2 := by
  unfold complCVal cmplN at h
  have l1 : setRegN T1 0 kap (K + T1) < 2 ^ n := setRegN_lt h1 (by omega)
  have l2 : setRegN T2 0 kap (K + T2) < 2 ^ n := setRegN_lt h2 (by omega)
  rw [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at h
  have h' : setRegN T1 0 kap (K + T1) = setRegN T2 0 kap (K + T2) := by omega
  rw [setRegN_low, setRegN_low] at h'
  have hm1 := Nat.mod_lt (K + T1) (show 0 < 2 ^ kap by positivity)
  have hm2 := Nat.mod_lt (K + T2) (show 0 < 2 ^ kap by positivity)
  have hhi : T1 / 2 ^ kap = T2 / 2 ^ kap := by
    have e1 := congrArg (· / 2 ^ kap) h'
    rwa [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hm1, Nat.div_eq_of_lt hm2, Nat.zero_add, Nat.zero_add] at e1
  have hlo : (K + T1) % 2 ^ kap = (K + T2) % 2 ^ kap := by rw [hhi] at h'; omega
  have hlo' := Nat.ModEq.add_left_cancel' K hlo
  have e1 := Nat.mod_add_div T1 (2 ^ kap)
  have e2 := Nat.mod_add_div T2 (2 ^ kap)
  unfold Nat.ModEq at hlo'
  rw [hlo', hhi] at e1
  exact e1.symm.trans e2

/-- **The phase comparison at the complemented target fails on at most `2^(t + w − del)`
targets.** -/
theorem card_not_wrapOk_complC {w kap del t K X : Nat} (hdw : del ≤ w) (hk : kap ≤ t + w - del) :
    ((range (2 ^ (t + w))).filter
      (fun V ↦ ¬ wrapOk w kap del t K X (complCVal (t + w) kap K V))).card ≤ 2 ^ (t + w - del) := by
  refine (card_le_card_of_injOn (t := (range (2 ^ (t + w))).filter
      (fun V ↦ ¬ wrapOk w kap del t K X V)) (fun V ↦ complCVal (t + w) kap K V)
    (fun V hV ↦ ?_) (fun a ha b hb h ↦ ?_)).trans (card_not_wrapOk hdw hk le_rfl)
  · simp only [mem_coe, mem_filter, mem_range] at hV ⊢
    exact ⟨complCVal_lt _ _ _ _, hV.2⟩
  · simp only [mem_coe, mem_filter, mem_range] at ha hb
    exact complCVal_inj (by omega) ha.1 hb.1 h

end FormalRV.Audit.IonQ.Failure
