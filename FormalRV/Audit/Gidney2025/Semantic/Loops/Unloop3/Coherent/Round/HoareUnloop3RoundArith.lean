import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeArithmetic
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3Values
import Mathlib.Data.ZMod.Basic

/-!
# Arithmetic of one reverse third-loop round

This module gives the arithmetic of one reverse third-loop round, at the natural numbers. A forward round
multiplies the old residue by `c = g^(x·2^(j·w)) mod p` window by window (`fsum`). The reverse round's first
half adds the windows of the new residue times `c⁻¹ = (g^(p-2))^(x·2^(j·w))` and so recovers the old residue
(`asumA`, `asumA_full`); its second half subtracts the forward terms from the new residue, passing through the
forward partial sums in reverse order, and so clears it (`bsum`, `bsum_eq_fsum`); and each of its trips' wrap
bits is the complement of the matching forward step's (`wrap_complement`). The congruences are computed in
`ZMod p`; every accumulator is an exact residue below `p`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators

/-- Window `k` of `r`, `w` bits wide. -/
def winK (w r k : Nat) : Nat := r / 2 ^ (k * w) % 2 ^ w

/-- One table term: window value `y` at position `k`, times `c`, mod `p`. -/
def term (p c w k y : Nat) : Nat := (y * 2 ^ (k * w) % p * c) % p

/-- The forward partial sums over the windows `0, …, n-1` of `r`. -/
def fsum (p c w r : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (fsum p c w r n + term p c w n (winK w r n)) % p

theorem mod_window_succ (r w n : Nat) :
    r % 2 ^ ((n + 1) * w) = r % 2 ^ (n * w) + winK w r n * 2 ^ (n * w) := by
  unfold winK
  rw [HoareLoop3Values.window_succ]

theorem sum_windows (w r : Nat) : ∀ n,
    ∑ k ∈ Finset.range n, winK w r k * 2 ^ (k * w) = r % 2 ^ (n * w)
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by rw [Finset.sum_range_succ, sum_windows w r n, mod_window_succ]

section zmod
variable (p : Nat)

theorem cast_term (c w k y : Nat) :
    ((term p c w k y : Nat) : ZMod p) = ((y * 2 ^ (k * w) * c : Nat) : ZMod p) := by
  unfold term
  rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ← Nat.cast_mul]

theorem fsum_cast (c w r : Nat) : ∀ n,
    ((fsum p c w r n : Nat) : ZMod p) = ((r % 2 ^ (n * w) * c : Nat) : ZMod p)
  | 0 => by simp [fsum, Nat.mod_one]
  | n + 1 => by
    rw [fsum, ZMod.natCast_mod, Nat.cast_add, fsum_cast c w r n, cast_term, mod_window_succ]
    push_cast; ring

theorem fsum_lt (c w r : Nat) (hp : 0 < p) (n : Nat) : fsum p c w r n < p := by
  cases n with
  | zero => simpa [fsum] using! hp
  | succ n => exact Nat.mod_lt _ hp

/-- A residue below `p` is determined by its class. -/
theorem eq_of_cast (a b : Nat) (ha : a < p) (hb : b < p)
    (h : ((a : Nat) : ZMod p) = ((b : Nat) : ZMod p)) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this

end zmod

/-- `c · c⁻¹ ≡ 1` for `c = g^e` and `c⁻¹ = (g^(p-2))^e`, when `g^(p-1) ≡ 1`. -/
theorem inv_cancel (g p e : Nat) (hp : 2 ≤ p) (hg : g ^ (p - 1) % p = 1) :
    ((g ^ e % p * ((g ^ (p - 2) % p) ^ e % p) : Nat) : ZMod p) = 1 := by
  have h2 : ((g : ZMod p)) ^ (p - 1) = 1 := by
    have h1 : ((g ^ (p - 1) % p : Nat) : ZMod p) = 1 := by rw [hg, Nat.cast_one]
    simpa only [ZMod.natCast_mod, Nat.cast_pow] using! h1
  simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow]
  rw [← pow_mul, ← pow_add,
    show e + (p - 2) * e = (p - 1) * e by
      rw [show p - 1 = (p - 2) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_comm],
    pow_mul, h2, one_pow]

/-! ### The first half: adding the inverse terms from the top window down -/

/-- The first half's accumulator after `n` trips: trip `t` adds window `B-1-t` of `r` times
`ci`. -/
def asumA (p ci w B r : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (asumA p ci w B r n + term p ci w (B - 1 - n) (winK w r (B - 1 - n))) % p

theorem asumA_cast (p ci w B r : Nat) : ∀ n,
    ((asumA p ci w B r n : Nat) : ZMod p) =
      ∑ t ∈ Finset.range n, ((winK w r (B - 1 - t) * 2 ^ ((B - 1 - t) * w) * ci : Nat) : ZMod p)
  | 0 => by simp [asumA]
  | n + 1 => by
    rw [asumA, ZMod.natCast_mod, Nat.cast_add, asumA_cast p ci w B r n, cast_term,
      Finset.sum_range_succ]

theorem asumA_lt (p ci w B r : Nat) (hp : 0 < p) (n : Nat) : asumA p ci w B r n < p := by
  cases n with
  | zero => simpa [asumA] using! hp
  | succ n => exact Nat.mod_lt _ hp

/-- The first half recovers the old residue: after all `B` trips on the new residue
`r = old · c mod p` (with `old < 2^(B·w)`) its accumulator is `old`. -/
theorem asumA_full (p g e w B old : Nat) (hp : 2 ≤ p) (hg : g ^ (p - 1) % p = 1)
    (hold : old < p) (hbits : old < 2 ^ (B * w)) (hpB : p ≤ 2 ^ (B * w)) :
    asumA p ((g ^ (p - 2) % p) ^ e % p) w B (fsum p (g ^ e % p) w old B) B = old := by
  have hr : fsum p (g ^ e % p) w old B < 2 ^ (B * w) := by
    have := fsum_lt p (g ^ e % p) w old (by omega) B
    omega
  apply eq_of_cast p _ _ (asumA_lt _ _ _ _ _ (by omega) _) hold
  rw [asumA_cast]
  rw [← Finset.sum_range_reflect (fun t ↦ ((winK w (fsum p (g ^ e % p) w old B) (B - 1 - t) *
    2 ^ ((B - 1 - t) * w) * ((g ^ (p - 2) % p) ^ e % p) : Nat) : ZMod p)) B]
  have hre : ∀ k ∈ Finset.range B, B - 1 - (B - 1 - k) = k := by
    intro k hk; have := Finset.mem_range.mp hk; omega
  rw [Finset.sum_congr rfl (fun k hk ↦ by rw [hre k hk])]
  simp only [Nat.cast_mul]
  rw [← Finset.sum_mul]
  have hs := sum_windows w (fsum p (g ^ e % p) w old B) B
  rw [Nat.mod_eq_of_lt hr] at hs
  have hs' : ∑ k ∈ Finset.range B,
      ((winK w (fsum p (g ^ e % p) w old B) k : Nat) : ZMod p) * ((2 ^ (k * w) : Nat) : ZMod p) =
        ((fsum p (g ^ e % p) w old B : Nat) : ZMod p) := by
    have := congrArg (fun n : Nat ↦ (n : ZMod p)) hs
    push_cast at this ⊢
    exact this
  rw [hs', fsum_cast, Nat.mod_eq_of_lt hbits]
  have hc := inv_cancel g p e hp hg
  push_cast at hc ⊢
  rw [mul_assoc, hc, mul_one]

/-! ### The second half: subtracting the forward terms from the top window down -/

/-- The second half's accumulator after `n` trips from `a`: trip `t` adds `(p - term) mod p`
for window `B-1-t` of `o`. -/
def bsum (p c w B o a : Nat) : Nat → Nat
  | 0 => a
  | n + 1 => (bsum p c w B o a n + (p - term p c w (B - 1 - n) (winK w o (B - 1 - n))) % p) % p

theorem bsum_cast (p c w B o a : Nat) (hp : 0 < p) : ∀ n,
    ((bsum p c w B o a n : Nat) : ZMod p) = (a : ZMod p) -
      ∑ t ∈ Finset.range n, ((term p c w (B - 1 - t) (winK w o (B - 1 - t)) : Nat) : ZMod p)
  | 0 => by simp [bsum]
  | n + 1 => by
    have hlt : term p c w (B - 1 - n) (winK w o (B - 1 - n)) ≤ p :=
      (Nat.mod_lt _ hp).le
    rw [bsum, ZMod.natCast_mod, Nat.cast_add, bsum_cast p c w B o a hp n, ZMod.natCast_mod,
      Nat.cast_sub hlt, ZMod.natCast_self, Finset.sum_range_succ]
    ring

/-- The second half passes through the forward partial sums: from the new residue
`a = fsum B`, after `n` trips the accumulator is `fsum (B - n)`; at the end it is `0`. -/
theorem bsum_eq_fsum (p c w B o : Nat) (hp : 0 < p) (n : Nat) (hn : n ≤ B) :
    bsum p c w B o (fsum p c w o B) n = fsum p c w o (B - n) := by
  have hb : bsum p c w B o (fsum p c w o B) n < p := by
    cases n with
    | zero => exact fsum_lt p c w o hp B
    | succ n => exact Nat.mod_lt _ hp
  apply eq_of_cast p _ _ hb (fsum_lt p c w o hp _)
  rw [bsum_cast p c w B o _ hp n]
  have hsplit : ∀ m, ((fsum p c w o m : Nat) : ZMod p) =
      ∑ k ∈ Finset.range m, ((term p c w k (winK w o k) : Nat) : ZMod p) := by
    intro m
    induction m with
    | zero => simp [fsum]
    | succ m ih => rw [fsum, ZMod.natCast_mod, Nat.cast_add, ih, Finset.sum_range_succ]
  rw [hsplit, hsplit]
  have hB : B = (B - n) + n := by omega
  conv_lhs => rw [hB, Finset.sum_range_add]
  rw [← hB]
  have hre : ∑ t ∈ Finset.range n, ((term p c w (B - 1 - t) (winK w o (B - 1 - t)) : Nat) :
      ZMod p) = ∑ x ∈ Finset.range n, ((term p c w (B - n + x) (winK w o (B - n + x)) : Nat) :
        ZMod p) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro x hx
    have := Finset.mem_range.mp hx
    rw [show B - 1 - (n - 1 - x) = B - n + x by omega]
  rw [hre]
  ring

/-! ### The wrap bits -/

/-- The wrap bit of the encoded subtraction step. -/
theorem wrap_value (E p a V : Nat) (hp : p ≤ 2 ^ E) (ha : a < p) (hV : V < p) :
    FormalRV.QParamSpec.BasisRail.bitN ((a + (2 ^ (E + 1) - (p - V)) % 2 ^ (E + 1)) %
      2 ^ (E + 1)) E =
      if a < p - V then 1 else 0 := by
  have hpow : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [pow_succ]; omega
  have e1 : (2 ^ (E + 1) - (p - V)) % 2 ^ (E + 1) = 2 ^ (E + 1) - (p - V) :=
    Nat.mod_eq_of_lt (by omega)
  rw [e1]
  unfold FormalRV.QParamSpec.BasisRail.bitN
  by_cases h : a < p - V
  · have e2 : (a + (2 ^ (E + 1) - (p - V))) % 2 ^ (E + 1) = a + (2 ^ (E + 1) - (p - V)) :=
      Nat.mod_eq_of_lt (by omega)
    have hdiv : (a + (2 ^ (E + 1) - (p - V))) / 2 ^ E = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [e2, ite_eq_left h, ite_eq_left]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  · have e2 : (a + (2 ^ (E + 1) - (p - V))) % 2 ^ (E + 1) = a - (p - V) := by
      rw [show a + (2 ^ (E + 1) - (p - V)) = (a - (p - V)) + 2 ^ (E + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e2, ite_eq_right h, ite_eq_right]
    rw [Nat.testBit_eq_false_of_lt (by omega)]
    simp

/-- The second half's wrap bit is the complement of the forward step's: the forward step at
window `k` (accumulator `A = fsum k`) wraps iff `A < (p - L) mod p`; the matching reverse trip
(accumulator `(A + L) mod p`, table value `(p - L) mod p`) wraps iff it does not. -/
theorem wrap_complement (p A L : Nat) (hp : 0 < p) (hA : A < p) (hL : L < p) :
    (if (A + L) % p < p - (p - L) % p then 1 else 0) =
      1 - (if A < (p - L) % p then 1 else 0) := by
  by_cases hz : L = 0
  · subst hz
    simp [Nat.mod_eq_of_lt hA, hA]
  · have e1 : (p - L) % p = p - L := Nat.mod_eq_of_lt (by omega)
    rw [e1, show p - (p - L) = L by omega]
    by_cases hs : A + L < p
    · rw [Nat.mod_eq_of_lt hs, ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [show A + L = (A + L - p) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega)]

#verify_clean fsum_cast
#verify_clean inv_cancel
#verify_clean asumA_full
#verify_clean bsum_eq_fsum
#verify_clean wrap_value
#verify_clean wrap_complement

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
