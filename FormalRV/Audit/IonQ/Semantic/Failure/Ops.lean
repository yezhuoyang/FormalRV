import FormalRV.Audit.IonQ.Semantic.Failure.Count
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.SquareArith

/-!
# The failing inputs of each modular operation

For each approximate operation of the point addition, a bound on the inputs on which its exactness
predicate (`Run.ModArith`) or its phase comparison (`Run.Frame.wrapOk`) fails, the other operand
fixed.  These are the paper's counts (arXiv:2609.05625v1, "Approximate modular arithmetic
failures"), stated for the predicates the runs on words use.

* `card_not_compOk`: the complement, `K·2^(n − kap)`;
* `card_not_addOk`: the wrap addition, `K + K·2^(n − kap)`;
* `card_not_subOk`: the modular subtraction, `3·K·2^(n − kap) + K`;
* `wrapVal_top`, `wrapOk_of_ne`, `card_not_wrapOk`: the phase comparison fails only when the
  result's top `del` bits are the addend's, `2^(t + w − del)` targets;
* `complVal_inj`, `complVal_lt`, `card_not_wrapOk_compl`: the subtraction's comparison, at the
  complemented target, `2^(n − del)`;
* `top_of_topAll`, `card_not_negOk`: the negation, `(K − 1)·2^(n − kap) + 2·2^(n − tau)`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Failure

open Finset
open FormalRV.Audit.IonQ.Compilation.Run
open FormalRV.Audit.Shared.WordContract (setRegN testBit_setRegN)
open FormalRV.QParamSpec.BasisCarryTree (carryAtB carryAtB_congr_below carryAtB_iff)
open scoped Classical

/-! ## Bits -/

/-- The low `d` bits of a complement are the complement of the low `d` bits. -/
theorem cmplN_mod {n d T : Nat} (hd : d ≤ n) : cmplN n T % 2 ^ d = cmplN d T := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < d
  · rw [decide_eq_true hi, Bool.true_and, testBit_cmplN (by omega), testBit_cmplN hi]
  · rw [decide_eq_false hi, Bool.false_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (cmplN_lt d T) (Nat.pow_le_pow_right (by norm_num)
        (by omega)))]

/-- The carry out of a `w`-bit addition reads the low `w` bits. -/
theorem carryAtB_mod (u v w : Nat) : carryAtB u v w = decide (2 ^ w ≤ u % 2 ^ w + v % 2 ^ w) := by
  rw [← carryAtB_iff (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))]
  refine (carryAtB_congr_below u v _ _ w (fun i hi ↦ ?_) (fun i hi ↦ ?_) w le_rfl).symm
  · rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  · rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

/-! ## The complement -/

/-- **The complement fails on at most `K·2^(n − kap)` inputs**: those whose low `kap` bits are at
least `2^kap − K`. -/
theorem card_not_compOk {n kap K N : Nat} (hk : kap ≤ n) (hN : N ≤ 2 ^ n) :
    ((range N).filter (fun T ↦ ¬ CompOk n kap K T)).card ≤ K * 2 ^ (n - kap) := by
  refine le_trans (card_le_card fun T hT ↦ ?_) ((card_window_le n 0 kap (by omega)
    (Ico (2 ^ kap - K) (2 ^ kap))).trans ?_)
  · simp only [mem_filter, mem_range, CompOk, not_le] at hT ⊢
    refine ⟨by omega, ?_⟩
    rw [cmplN_mod hk] at hT
    have := Nat.mod_lt T (show 0 < 2 ^ kap by positivity)
    unfold cmplN at hT
    rw [pow_zero, Nat.div_one, mem_Ico]
    omega
  · rw [Nat.card_Ico]
    exact Nat.mul_le_mul_right _ (by omega)

/-! ## The wrap addition at full width -/

/-- **The wrap addition fails on at most `K + K·2^(n − kap)` targets**: the sums in
`[2^n − K, 2^n)` and the carried sums whose low `kap` bits overflow when `K` is added. -/
theorem card_not_addOk {n kap K X N : Nat} (hk : kap ≤ n) (hX : X < 2 ^ n) (hN : N ≤ 2 ^ n) :
    ((range N).filter (fun T ↦ ¬ AddOk n kap K X T)).card ≤ K + K * 2 ^ (n - kap) := by
  have hsub : (range N).filter (fun T ↦ ¬ AddOk n kap K X T) ⊆
      (range N).filter (fun T ↦ 2 ^ n - K ≤ X + T ∧ X + T < 2 ^ n) ∪
      (range N).filter (fun T ↦ 2 ^ n ≤ X + T ∧ 2 ^ kap ≤ (X + T - 2 ^ n) % 2 ^ kap + K) := by
    intro T hT
    simp only [mem_filter, mem_range, AddOk, not_and_or, not_or, not_lt] at hT
    simp only [mem_union, mem_filter, mem_range]
    have hlt : X + T < 2 * 2 ^ n := by omega
    rcases hT with ⟨hT, h | h⟩
    · left; exact ⟨hT, by omega, by omega⟩
    · by_cases hc : 2 ^ n ≤ X + T
      · right
        have e : (X + T) % 2 ^ n = X + T - 2 ^ n := by
          rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left hc, e] at h
        exact ⟨hT, hc, h⟩
      · rw [ite_eq_right hc, Nat.add_zero] at h
        exact absurd h (not_le.mpr (Nat.mod_lt _ (by positivity)))
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · have hA : (range N).filter (fun T ↦ 2 ^ n - K ≤ X + T ∧ X + T < 2 ^ n) ⊆
        Ico (2 ^ n - K - X) (2 ^ n - X) := by
      intro T hT
      simp only [mem_filter, mem_range, mem_Ico] at hT ⊢
      omega
    refine (card_le_card hA).trans ?_
    rw [Nat.card_Ico]
    omega
  · refine (card_le_card_of_injOn (fun T ↦ X + T - 2 ^ n) (fun T hT ↦ ?_)
      (fun a ha b hb h ↦ ?_)).trans ((card_window_le n 0 kap (by omega)
        (Ico (2 ^ kap - K) (2 ^ kap))).trans ?_)
    · simp only [mem_coe, mem_filter, mem_range] at hT
      simp only [mem_coe, mem_filter, mem_range, pow_zero, Nat.div_one, mem_Ico]
      have := Nat.mod_lt (X + T - 2 ^ n) (show 0 < 2 ^ kap by positivity)
      exact ⟨by omega, by omega, this⟩
    · simp only [mem_coe, mem_filter, mem_range] at ha hb
      have h' : X + a - 2 ^ n = X + b - 2 ^ n := h
      omega
    · rw [Nat.card_Ico]
      exact Nat.mul_le_mul_right _ (by omega)

/-! ## The modular subtraction -/

/-- **The modular subtraction fails on at most `3·K·2^(n − kap) + K` reduced targets**: its first
complement, its wrap addition and its second complement, each a bijection of the targets. -/
theorem card_not_subOk {n kap K X : Nat} (hk : kap ≤ n) (hK : K ≤ 2 ^ n) (hX : X < 2 ^ n) :
    ((range (2 ^ n - K)).filter (fun T ↦ ¬ SubOk n kap K X T)).card ≤
      3 * (K * 2 ^ (n - kap)) + K := by
  set p := 2 ^ n - K with hp
  have hsub : (range p).filter (fun T ↦ ¬ SubOk n kap K X T) ⊆
      ((range p).filter (fun T ↦ ¬ CompOk n kap K T) ∪
        (range p).filter (fun T ↦ ¬ AddOk n kap K X (2 ^ n - 1 - T - K))) ∪
      (range p).filter (fun T ↦ ¬ CompOk n kap K ((X + (2 ^ n - 1 - T - K)) % p)) := by
    intro T hT
    simp only [mem_filter, mem_range, SubOk, not_and_or] at hT
    simp only [mem_union, mem_filter, mem_range]
    rcases hT with ⟨hT, h | h | h⟩
    · exact Or.inl (Or.inl ⟨hT, h⟩)
    · exact Or.inl (Or.inr ⟨hT, h⟩)
    · exact Or.inr ⟨hT, h⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 := card_not_compOk (N := p) (K := K) hk (by omega)
  have h2 : ((range p).filter (fun T ↦ ¬ AddOk n kap K X (2 ^ n - 1 - T - K))).card ≤
      K + K * 2 ^ (n - kap) := by
    refine (card_le_card_of_injOn (fun T ↦ 2 ^ n - 1 - T - K) (fun T hT ↦ ?_)
      (fun a ha b hb h ↦ ?_)).trans (card_not_addOk (N := p) hk hX (by omega))
    · simp only [mem_coe, mem_filter, mem_range] at hT ⊢
      exact ⟨by omega, hT.2⟩
    · simp only [mem_coe, mem_filter, mem_range] at ha hb
      have h' : 2 ^ n - 1 - a - K = 2 ^ n - 1 - b - K := h
      omega
  have h3 : ((range p).filter (fun T ↦ ¬ CompOk n kap K ((X + (2 ^ n - 1 - T - K)) % p))).card ≤
      K * 2 ^ (n - kap) := by
    refine (card_le_card_of_injOn (fun T ↦ (X + (2 ^ n - 1 - T - K)) % p) (fun T hT ↦ ?_)
      (fun a ha b hb h ↦ ?_)).trans h1
    · simp only [mem_coe, mem_filter, mem_range] at hT ⊢
      exact ⟨Nat.mod_lt _ (by omega), hT.2⟩
    · simp only [mem_coe, mem_filter, mem_range] at ha hb
      have e : (X + (p - 1 - a)) % p = (X + (p - 1 - b)) % p := by
        rw [show p - 1 - a = 2 ^ n - 1 - a -
          K by omega, show p - 1 - b = 2 ^ n - 1 - b - K by omega]
        exact h
      have e2 := Nat.ModEq.add_left_cancel' X e
      unfold Nat.ModEq at e2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
      omega
  have := Nat.add_le_add (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)
    (le_refl 0)
  omega

/-! ## The phase comparison of a wrap addition -/

/-- **The top `del` bits of the wrap addition's window**: the result's bits `[t + w − del, t + w)`
are the top `del` bits of the window's `w`-bit sum, when `K` is added below them. -/
theorem wrapVal_top {w kap del t K X T : Nat} (hdw : del ≤ w) (hk : kap ≤ t + w - del) :
    wrapVal w kap t K X T >>> (t + w - del) % 2 ^ del =
      (X % 2 ^ w + T >>> t % 2 ^ w) % 2 ^ w / 2 ^ (w - del) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases hi : i < del
  · rw [decide_eq_true hi, Bool.true_and, decide_eq_true (show i + (w - del) < w by omega),
      Bool.true_and]
    unfold wrapVal
    rw [testBit_setRegN, ite_eq_right (by omega), testBit_setRegN, ite_eq_left (by omega),
      show t + w - del + i - t = i + (w - del) by omega]
    have e : (X + T >>> t) % 2 ^ w = (X % 2 ^ w + T >>> t % 2 ^ w) % 2 ^ w := Nat.add_mod _ _ _
    have := congrArg (fun z ↦ z.testBit (i + (w - del))) e
    simp only [Nat.testBit_mod_two_pow, decide_eq_true (show i + (w - del) < w by omega),
      Bool.true_and] at this
    exact this
  · rw [decide_eq_false hi, Bool.false_and,
      decide_eq_false (show ¬ (i + (w - del) < w) by omega), Bool.false_and]

/-- **The phase comparison is exact unless the result's top bits are the addend's**: the carry of
the window is read correctly from the top `del` bits of the addend and of the result, except when
those are equal. -/
theorem wrapOk_of_ne {w kap del t K X T : Nat} (hdw : del ≤ w) (hk : kap ≤ t + w - del)
    (hne : (X % 2 ^ w + T >>> t % 2 ^ w) % 2 ^ w / 2 ^ (w - del) ≠ X % 2 ^ w / 2 ^ (w - del)) :
    wrapOk w kap del t K X T := by
  unfold wrapOk wrapCarry wrapCmp
  rw [carryAtB_mod, carryAtB_mod, Nat.mod_eq_of_lt (cmplN_lt _ _)]
  unfold cmplN
  rw [wrapVal_top hdw hk]
  have hxt : X >>> (w - del) % 2 ^ del = X % 2 ^ w / 2 ^ (w - del) := by
    rw [Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, ← pow_add,
      Nat.sub_add_cancel hdw]
  rw [hxt]
  have hR : (X % 2 ^ w + T >>> t % 2 ^ w) % 2 ^ w / 2 ^ (w - del) < 2 ^ del := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hdw]
    exact Nat.mod_lt _ (by positivity)
  have hx := Nat.mod_lt X (show 0 < 2 ^ w by positivity)
  have hu := Nat.mod_lt (T >>> t) (show 0 < 2 ^ w by positivity)
  generalize X % 2 ^ w = x at *
  generalize T >>> t % 2 ^ w = u at *
  by_cases hc : 2 ^ w ≤ x + u
  · have hR' : (x + u) % 2 ^ w = x + u - 2 ^ w := by
      rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
    rw [hR'] at hne hR ⊢
    have hle : (x + u - 2 ^ w) / 2 ^ (w - del) ≤ x / 2 ^ (w - del) :=
      Nat.div_le_div_right (by omega)
    rw [decide_eq_true hc, decide_eq_true (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)] at hne hR ⊢
    have hle : x / 2 ^ (w - del) ≤ (x + u) / 2 ^ (w - del) := Nat.div_le_div_right (by omega)
    have hxt' : x / 2 ^ (w - del) < 2 ^ del := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hdw]; exact hx
    rw [decide_eq_false hc, decide_eq_false (by omega)]

/-- **The phase comparison fails on at most `2^(t + w − del)` targets** of `t + w` bits. -/
theorem card_not_wrapOk {w kap del t K X N : Nat} (hdw : del ≤ w) (hk : kap ≤ t + w - del)
    (hN : N ≤ 2 ^ (t + w)) :
    ((range N).filter (fun T ↦ ¬ wrapOk w kap del t K X T)).card ≤ 2 ^ (t + w - del) := by
  set B := (range (2 ^ w)).filter
    (fun u ↦ (X % 2 ^ w + u) % 2 ^ w / 2 ^ (w - del) = X % 2 ^ w / 2 ^ (w - del)) with hB
  have hBc : B.card ≤ 2 ^ (w - del) := by
    refine (card_le_card_of_injOn (fun u ↦ (X % 2 ^ w + u) % 2 ^ w) (fun u hu ↦ ?_)
      (fun a ha b hb h ↦ ?_)).trans ((card_window_le w (w - del) del (by omega)
        {X % 2 ^ w / 2 ^ (w - del)}).trans (by rw [card_singleton, one_mul]))
    · simp only [hB, mem_coe, mem_filter, mem_range] at hu
      simp only [mem_coe, mem_filter, mem_range, mem_singleton]
      refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
      rw [Nat.mod_eq_of_lt (by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hdw]
        exact Nat.mod_lt _ (by positivity))]
      exact hu.2
    · simp only [hB, mem_coe, mem_filter, mem_range] at ha hb
      have h' : (X % 2 ^ w + a) % 2 ^ w = (X % 2 ^ w + b) % 2 ^ w := h
      have := Nat.ModEq.add_left_cancel' (X % 2 ^ w) h'
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
  refine (card_le_card fun T hT ↦ ?_).trans ((card_window_le (t + w) t w le_rfl B).trans ?_)
  · simp only [mem_filter, mem_range] at hT ⊢
    refine ⟨by omega, ?_⟩
    simp only [hB, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    by_contra hne
    have hne' : (X % 2 ^ w + T >>> t % 2 ^ w) % 2 ^ w / 2 ^ (w - del) ≠
        X % 2 ^ w / 2 ^ (w - del) := by rw [Nat.shiftRight_eq_div_pow]; exact hne
    exact hT.2 (wrapOk_of_ne hdw hk hne')
  · rw [show t + w - w = t by omega, show t + w - del = (w - del) + t by omega, pow_add]
    exact Nat.mul_le_mul_right _ hBc

/-! ## The complement with the constant -/

/-- **The complement with `K` is a bijection of the `n`-bit targets.** -/
theorem complVal_inj {n kap K T1 T2 : Nat} (h1 : T1 < 2 ^ n) (h2 : T2 < 2 ^ n)
    (h : complVal n kap K T1 = complVal n kap K T2) : T1 = T2 := by
  unfold complVal at h
  rw [setRegN_low, setRegN_low] at h
  have hc1 := Nat.mod_add_div (cmplN n T1) (2 ^ kap)
  have hc2 := Nat.mod_add_div (cmplN n T2) (2 ^ kap)
  have hm1 := Nat.mod_lt ((2 ^ kap - K + cmplN n T1)) (show 0 < 2 ^ kap by positivity)
  have hm2 := Nat.mod_lt ((2 ^ kap - K + cmplN n T2)) (show 0 < 2 ^ kap by positivity)
  have hhi : cmplN n T1 / 2 ^ kap = cmplN n T2 / 2 ^ kap := by
    have e1 := congrArg (· / 2 ^ kap) h
    beta_reduce at e1
    rwa [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hm1, Nat.div_eq_of_lt hm2, Nat.zero_add, Nat.zero_add] at e1
  have hlo : (2 ^ kap - K + cmplN n T1) % 2 ^ kap = (2 ^ kap - K + cmplN n T2) % 2 ^ kap := by
    rw [hhi] at h; omega
  have hlo' : cmplN n T1 % 2 ^ kap = cmplN n T2 % 2 ^ kap := by
    have := Nat.ModEq.add_left_cancel' (2 ^ kap - K) hlo
    exact this
  have hc : cmplN n T1 = cmplN n T2 := by omega
  unfold cmplN at hc
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hc
  omega

/-- The complement with `K` stays below `2^n`. -/
theorem complVal_lt {n kap K T : Nat} (hk : kap ≤ n) : complVal n kap K T < 2 ^ n := by
  unfold complVal
  rw [setRegN_low]
  have hc := cmplN_lt n T
  have hm := Nat.mod_lt ((2 ^ kap - K + cmplN n T)) (show 0 < 2 ^ kap by positivity)
  have hq : cmplN n T / 2 ^ kap < 2 ^ (n - kap) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk]; exact hc
  have : 2 ^ kap * (cmplN n T / 2 ^ kap) + 2 ^ kap ≤ 2 ^ n := by
    calc 2 ^ kap * (cmplN n T / 2 ^ kap) + 2 ^ kap = 2 ^ kap * (cmplN n T / 2 ^ kap + 1) := by ring
      _ ≤ 2 ^ kap * 2 ^ (n - kap) := Nat.mul_le_mul_left _ hq
      _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hk]
  omega

/-- **The subtraction's phase comparison fails on at most `2^(n − del)` targets**: it reads the
complemented target, a bijection. -/
theorem card_not_wrapOk_compl {n kap del K X N : Nat} (hk : kap ≤ n - del) (hd : del ≤ n)
    (hN : N ≤ 2 ^ n) :
    ((range N).filter (fun T ↦ ¬ wrapOk n kap del 0 K X (complVal n kap K T))).card ≤
      2 ^ (n - del) := by
  refine (card_le_card_of_injOn (t := (range (2 ^ n)).filter (fun T ↦ ¬ wrapOk n kap del 0 K X T))
    (fun T ↦ complVal n kap K T) (fun T hT ↦ ?_) (fun a ha b hb h ↦ ?_)).trans ?_
  · simp only [mem_coe, mem_filter, mem_range] at hT ⊢
    exact ⟨complVal_lt (by omega), hT.2⟩
  · simp only [mem_coe, mem_filter, mem_range] at ha hb
    exact complVal_inj (by omega) (by omega) h
  · have := card_not_wrapOk (w := n) (t := 0) (kap := kap) (del := del) (K := K) (X := X)
      (N := 2 ^ n) hd (by omega) (by rw [Nat.zero_add])
    rwa [Nat.zero_add] at this

/-! ## The negation -/

/-- A number below `2^tau` whose bits all equal `b` is `0` or `2^tau − 1`. -/
theorem eq_of_bits_const {tau y : Nat} {b : Bool} (hy : y < 2 ^ tau)
    (h : ∀ i < tau, y.testBit i = b) : y = 0 ∨ y = 2 ^ tau - 1 := by
  cases b
  · left
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < tau
    · exact h i hi
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num)
        (by omega)))
  · right
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < tau
    · rw [h i hi, decide_eq_true hi]
    · rw [decide_eq_false hi, Nat.testBit_lt_two_pow (lt_of_lt_of_le hy
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- **A number of `n` bits whose top `tau` bits equal its low bit**: its top `tau` bits are all
clear or all set. -/
theorem top_of_topAll {n tau V : Nat} (htn : tau ≤ n)
    (h : topAll n tau V = true) :
    V / 2 ^ (n - tau) % 2 ^ tau ∈ ({0, 2 ^ tau - 1} : Finset Nat) := by
  have hl : ∀ k, ladd (fun m ↦ !(xor (V.testBit m) (V.testBit 0))) n k = true →
      ∀ i < k, V.testBit (n - 1 - i) = V.testBit 0 := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi
      simp only [ladd, Bool.and_eq_true] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih hk.1 i hi
      · have := hk.2
        revert this
        cases V.testBit (n - 1 - i) <;> cases V.testBit 0 <;> simp
  have hb := hl tau h
  rw [Finset.mem_insert, Finset.mem_singleton]
  refine eq_of_bits_const (b := V.testBit 0) (Nat.mod_lt _ (by positivity)) fun i hi ↦ ?_
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow,
    show i + (n - tau) = n - 1 - (tau - 1 - i) by omega]
  exact hb _ (by omega)

/-- **The negation fails on at most `(K − 1)·2^(n − kap) + 2·2^(n − tau)` reduced inputs**: its
complement with `K − 1`, and the swap of `0` and `p` firing on a nonzero input. -/
theorem card_not_negOk {n kap tau K : Nat} (hk : kap ≤ n) (htn : tau ≤ n) (hK1 : 1 ≤ K)
    (hK : K ≤ 2 ^ n) :
    ((range (2 ^ n - K)).filter (fun T ↦ ¬ NegOk n kap tau K T)).card ≤
      (K - 1) * 2 ^ (n - kap) + 2 * 2 ^ (n - tau) := by
  have hsub : (range (2 ^ n - K)).filter (fun T ↦ ¬ NegOk n kap tau K T) ⊆
      (range (2 ^ n - K)).filter (fun T ↦ ¬ CompOk n kap (K - 1) T) ∪
      (range (2 ^ n - K)).filter (fun T ↦ T ≠ 0 ∧ topAll n tau (2 ^ n - K - T) = true) := by
    intro T hT
    simp only [mem_filter, mem_range, NegOk, not_and_or, not_or, Bool.not_eq_false] at hT
    simp only [mem_union, mem_filter, mem_range]
    rcases hT with ⟨hT, h | h⟩
    · exact Or.inl ⟨hT, h⟩
    · exact Or.inr ⟨hT, h⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_not_compOk hk (by omega)) ?_))
  refine (card_le_card_of_injOn (fun T ↦ 2 ^ n - K - T) (fun T hT ↦ ?_)
    (fun a ha b hb h ↦ ?_)).trans ((card_window_le n (n - tau) tau (by omega)
      {0, 2 ^ tau - 1}).trans ?_)
  · simp only [mem_coe, mem_filter, mem_range] at hT ⊢
    exact ⟨by omega, top_of_topAll htn hT.2.2⟩
  · simp only [mem_coe, mem_filter, mem_range] at ha hb
    have h' : 2 ^ n - K - a = 2 ^ n - K - b := h
    omega
  · rw [show n - tau = n - tau from rfl]
    exact Nat.mul_le_mul_right _ (card_le_two)

end FormalRV.Audit.IonQ.Failure
