import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.Loop2Arith
import FormalRV.Verifier.ProofGate

/-!
# The reduction step on a window computes `loop2Step`

`Gidney2025.prog` reduces the discrete-logarithm register by a step on its low `n + 1` qubits,

    addConstNoCarry(n+1, 2^(n+1) - md*2^(n-cl), cb)     conditionalAddPNC(n, 3n+1, md*2^(n-cl), cb+n)

whose function is `loop2StepNat` (`Loop2Arith.loop2Step_is_composite`). `AliceBob.prog` calls that
step at `n = cl`, placed `n - cl` qubits up: the two adders then run on the window of the top
`cl + 1` qubits of those `n + 1` (the paper's exponent reduction),

    addConstNoCarry(cl+1, 2^(cl+1) - md, cb)            conditionalAddPNC(cl, 3cl+1, md, cb+cl)

The constant `md * 2^(n-cl)` has its low `n - cl` bits zero, so adding it to `n + 1` bits is adding
`md` to the window: the two steps are one function of the register. Here the window's two statements
are written on a register value `x = lo + 2^(n-cl) * h`, `lo < 2^(n-cl)`, as they act on the window
`h`, and proved equal to `l2subNat`, `l2fixNat` and their composite `loop2StepNat`
(`window_sub`, `window_fix`, `window_step`); the same for the inverse step and `unloop2StepNat`
(`window_borrow`, `window_add`, `window_unstep`). `step_at_window` and `unstep_at_window` state the
result as the program uses it: the step at `n` is the step at `n = cl` on the window, the low
`n - cl` bits kept.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.WindowArith

open FormalRV.Audit.Gidney2025.Loop2Arith

/-- a value above a low part, reduced modulo the product: the low part and the reduced high part -/
theorem split_mod (S K lo a : Nat) (hS : 0 < S) (hlo : lo < S) :
    (lo + S * a) % (S * K) = lo + S * (a % K) := by
  rw [Nat.mod_mul]
  have h1 : (lo + S * a) % S = lo := by
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hlo
  have h2 : (lo + S * a) / S = a := by
    rw [Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt hlo, Nat.zero_add]
  rw [h1, h2]

/-- the window's adder as it acts on the register: the low `s` bits stay, the window `h` takes the
    adder's function `g` -/
def onWindow (s : Nat) (g : Nat → Nat) (x : Nat) : Nat := x % 2 ^ s + 2 ^ s * g (x / 2 ^ s)

/-- statement one on the window: add `2^(cl+1) - md` to its `cl + 1` bits, no carry out -/
def winSub (cl md : Nat) (h : Nat) : Nat :=
  (h - h % 2 ^ (cl + 1)) + (h % 2 ^ (cl + 1) + (2 ^ (cl + 1) - md)) % 2 ^ (cl + 1)

/-- statement two on the window: add `md` to its `cl` bits when its bit `cl` is set -/
def winFix (cl md : Nat) (h : Nat) : Nat :=
  (h - h % 2 ^ cl) + (h % 2 ^ cl + (if h.testBit cl then md else 0)) % 2 ^ cl

/-- a register value is its low part and its window -/
theorem value_split (s x : Nat) : x = x % 2 ^ s + 2 ^ s * (x / 2 ^ s) :=
  (Nat.mod_add_div x (2 ^ s)).symm

/-- the part of a value above `s + w` bits, read on the window -/
theorem high_split (s w x : Nat) :
    x - x % 2 ^ (s + w) = 2 ^ s * (x / 2 ^ s - x / 2 ^ s % 2 ^ w) := by
  have hS : 0 < 2 ^ s := Nat.two_pow_pos s
  have hlo : x % 2 ^ s < 2 ^ s := Nat.mod_lt _ hS
  have hx := value_split s x
  have hm : x % 2 ^ (s + w) = x % 2 ^ s + 2 ^ s * (x / 2 ^ s % 2 ^ w) := by
    conv_lhs => rw [hx, Nat.pow_add]
    exact split_mod _ _ _ _ hS hlo
  have hle : x / 2 ^ s % 2 ^ w ≤ x / 2 ^ s := Nat.mod_le _ _
  rw [hm, Nat.mul_sub]
  have hmul : 2 ^ s * (x / 2 ^ s % 2 ^ w) ≤ 2 ^ s * (x / 2 ^ s) := Nat.mul_le_mul_left _ hle
  omega

/-- the low `s + w` bits of a value, read on the window -/
theorem low_split (s w x : Nat) :
    x % 2 ^ (s + w) = x % 2 ^ s + 2 ^ s * (x / 2 ^ s % 2 ^ w) := by
  have hS : 0 < 2 ^ s := Nat.two_pow_pos s
  have hlo : x % 2 ^ s < 2 ^ s := Nat.mod_lt _ hS
  conv_lhs => rw [value_split s x, Nat.pow_add]
  exact split_mod _ _ _ _ hS hlo

/-- statement one on the window is `l2sub` on the register -/
theorem window_sub (cl md x n : Nat) (hcl : cl ≤ n) (hmd : md < 2 ^ cl) :
    onWindow (n - cl) (winSub cl md) x = l2subNat cl md x n := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + cl := ⟨n - cl, by omega⟩
  have hs : s + cl - cl = s := by omega
  have hS : 0 < 2 ^ s := Nat.two_pow_pos s
  have hlo : x % 2 ^ s < 2 ^ s := Nat.mod_lt _ hS
  have hK : (2 : Nat) ^ (cl + 1) = 2 * 2 ^ cl := by rw [Nat.pow_succ]; omega
  have hmdK : md ≤ 2 ^ (cl + 1) := by omega
  have hn1 : s + cl + 1 = s + (cl + 1) := by omega
  unfold onWindow winSub l2subNat l2thrNat
  rw [hs, hn1]
  set h := x / 2 ^ s with hh
  set lo := x % 2 ^ s with hlo'
  set K := 2 ^ (cl + 1) with hKdef
  have hhigh : x - x % 2 ^ (s + (cl + 1)) = 2 ^ s * (h - h % K) := high_split s (cl + 1) x
  have hlow : x % 2 ^ (s + (cl + 1)) = lo + 2 ^ s * (h % K) := low_split s (cl + 1) x
  have hM : (2 : Nat) ^ (s + (cl + 1)) = 2 ^ s * K := by rw [Nat.pow_add]
  have hthr : md * 2 ^ s % 2 ^ (s + (cl + 1)) = md * 2 ^ s := by
    apply Nat.mod_eq_of_lt
    rw [hM, Nat.mul_comm md]
    have : 2 ^ s * md < 2 ^ s * K := Nat.mul_lt_mul_of_pos_left (by omega) hS
    exact this
  rw [hhigh, hlow, hthr, hM]
  have hsum : lo + 2 ^ s * (h % K) + 2 ^ s * K - md * 2 ^ s = lo + 2 ^ s * (h % K + (K - md)) := by
    have e1 : 2 ^ s * (h % K + (K - md)) = 2 ^ s * (h % K) + (2 ^ s * K - 2 ^ s * md) := by
      rw [Nat.mul_add, Nat.mul_sub]
    have e2 : 2 ^ s * md ≤ 2 ^ s * K := Nat.mul_le_mul_left _ hmdK
    rw [e1, Nat.mul_comm md]
    omega
  rw [hsum, split_mod _ _ _ _ hS hlo, Nat.mul_add]
  omega

/-- statement two on the window is `l2fix` on the register -/
theorem window_fix (cl md y n : Nat) (hcl : cl ≤ n) :
    onWindow (n - cl) (winFix cl md) y = l2fixNat cl md y n := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + cl := ⟨n - cl, by omega⟩
  have hs : s + cl - cl = s := by omega
  have hS : 0 < 2 ^ s := Nat.two_pow_pos s
  have hlo : y % 2 ^ s < 2 ^ s := Nat.mod_lt _ hS
  have hbit : (y / 2 ^ s).testBit cl = y.testBit (s + cl) := by
    rw [Nat.testBit_div_two_pow, Nat.add_comm]
  unfold onWindow winFix l2fixNat l2thrNat
  rw [hs, hbit]
  set h := y / 2 ^ s with hh
  set lo := y % 2 ^ s with hlo'
  have hhigh : y - y % 2 ^ (s + cl) = 2 ^ s * (h - h % 2 ^ cl) := high_split s cl y
  have hlow : y % 2 ^ (s + cl) = lo + 2 ^ s * (h % 2 ^ cl) := low_split s cl y
  have hM : (2 : Nat) ^ (s + cl) = 2 ^ s * 2 ^ cl := by rw [Nat.pow_add]
  by_cases hb : y.testBit (s + cl)
  · rw [ite_eq_left hb, ite_eq_left hb, hhigh, hlow, hM]
    have hsum : lo + 2 ^ s * (h % 2 ^ cl) + md * 2 ^ s = lo + 2 ^ s * (h % 2 ^ cl + md) := by
      rw [Nat.mul_add, Nat.mul_comm md]; omega
    rw [hsum, split_mod _ _ _ _ hS hlo, Nat.mul_add]
    omega
  · rw [ite_eq_right hb, ite_eq_right hb, Nat.add_zero,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos cl))]
    have hle : h % 2 ^ cl ≤ h := Nat.mod_le _ _
    have : h - h % 2 ^ cl + h % 2 ^ cl = h := by omega
    rw [this]
    exact (value_split s y).symm

/-- the two statements on the window, composed, are `loop2Step` on the register -/
theorem window_step (cl md x n : Nat) (hcl : cl ≤ n) (hmd : md < 2 ^ cl) :
    onWindow (n - cl) (winFix cl md) (onWindow (n - cl) (winSub cl md) x) =
    loop2StepNat cl md x n := by
  rw [window_sub cl md x n hcl hmd, window_fix cl md _ n hcl]
  rfl

/-! ## The inverse step

Each trip of `abUnreduce` calls `gUnloop2Step` at `n = cl`, which runs
`conditionalAddPNC(cl, 3cl+1, 2^cl - md, cb)` and then `addConstNoCarry(cl+1, md, cb + (cl-1))` on
the same window. -/

/-- statement one of the inverse on the window: add `2^cl - md` to its `cl` bits when its bit `cl`
    is set -/
def winBorrow (cl md : Nat) (h : Nat) : Nat :=
  (h - h % 2 ^ cl) + (h % 2 ^ cl + (if h.testBit cl then 2 ^ cl - md else 0)) % 2 ^ cl

/-- statement two of the inverse on the window: add `md` to its `cl + 1` bits, no carry out -/
def winAdd (cl md : Nat) (h : Nat) : Nat :=
  (h - h % 2 ^ (cl + 1)) + (h % 2 ^ (cl + 1) + md) % 2 ^ (cl + 1)

/-- statement one of the inverse on the window is `u2borrow` on the register -/
theorem window_borrow (cl md x n : Nat) (hcl : cl ≤ n) (hmd : md < 2 ^ cl) :
    onWindow (n - cl) (winBorrow cl md) x = u2borrowNat cl md x n := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + cl := ⟨n - cl, by omega⟩
  have hs : s + cl - cl = s := by omega
  have hS : 0 < 2 ^ s := Nat.two_pow_pos s
  have hlo : x % 2 ^ s < 2 ^ s := Nat.mod_lt _ hS
  have hbit : (x / 2 ^ s).testBit cl = x.testBit (s + cl) := by
    rw [Nat.testBit_div_two_pow, Nat.add_comm]
  unfold onWindow winBorrow u2borrowNat l2thrNat
  rw [hs, hbit]
  set h := x / 2 ^ s with hh
  set lo := x % 2 ^ s with hlo'
  set C := 2 ^ cl with hCdef
  have hhigh : x - x % 2 ^ (s + cl) = 2 ^ s * (h - h % C) := high_split s cl x
  have hlow : x % 2 ^ (s + cl) = lo + 2 ^ s * (h % C) := low_split s cl x
  have hM : (2 : Nat) ^ (s + cl) = 2 ^ s * C := by rw [Nat.pow_add]
  by_cases hb : x.testBit (s + cl)
  · rw [ite_eq_left hb, ite_eq_left hb, hhigh, hlow]
    have hthr : md * 2 ^ s % 2 ^ (s + cl) = md * 2 ^ s := by
      apply Nat.mod_eq_of_lt
      rw [hM, Nat.mul_comm md]
      exact Nat.mul_lt_mul_of_pos_left hmd hS
    rw [hthr, hM]
    have hsum : lo + 2 ^ s * (h % C) + 2 ^ s * C - md * 2 ^ s = lo + 2 ^ s *
      (h % C + (C - md)) := by
      have e1 : 2 ^ s * (h % C + (C - md)) = 2 ^ s * (h % C) + (2 ^ s * C - 2 ^ s * md) := by
        rw [Nat.mul_add, Nat.mul_sub]
      have e2 : 2 ^ s * md ≤ 2 ^ s * C := Nat.mul_le_mul_left _ (by omega)
      rw [e1, Nat.mul_comm md]
      omega
    rw [hsum, split_mod _ _ _ _ hS hlo, Nat.mul_add]
    omega
  · rw [ite_eq_right hb, ite_eq_right hb, Nat.add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos cl))]
    have hle : h % C ≤ h := Nat.mod_le _ _
    have : h - h % C + h % C = h := by omega
    rw [this]
    exact (value_split s x).symm

/-- statement two of the inverse on the window is `u2add` on the register -/
theorem window_add (cl md y n : Nat) (hcl : cl ≤ n) :
    onWindow (n - cl) (winAdd cl md) y = u2addNat cl md y n := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + cl := ⟨n - cl, by omega⟩
  have hs : s + cl - cl = s := by omega
  have hS : 0 < 2 ^ s := Nat.two_pow_pos s
  have hlo : y % 2 ^ s < 2 ^ s := Nat.mod_lt _ hS
  have hn1 : s + cl + 1 = s + (cl + 1) := by omega
  unfold onWindow winAdd u2addNat l2thrNat
  rw [hs, hn1]
  set h := y / 2 ^ s with hh
  set lo := y % 2 ^ s with hlo'
  set K := 2 ^ (cl + 1) with hKdef
  have hhigh : y - y % 2 ^ (s + (cl + 1)) = 2 ^ s * (h - h % K) := high_split s (cl + 1) y
  have hlow : y % 2 ^ (s + (cl + 1)) = lo + 2 ^ s * (h % K) := low_split s (cl + 1) y
  have hM : (2 : Nat) ^ (s + (cl + 1)) = 2 ^ s * K := by rw [Nat.pow_add]
  rw [hhigh, hlow, hM]
  have hsum : lo + 2 ^ s * (h % K) + md * 2 ^ s = lo + 2 ^ s * (h % K + md) := by
    rw [Nat.mul_add, Nat.mul_comm md]; omega
  rw [hsum, split_mod _ _ _ _ hS hlo, Nat.mul_add]
  omega

/-- the two statements of the inverse on the window, composed, are `unloop2Step` on the register -/
theorem window_unstep (cl md x n : Nat) (hcl : cl ≤ n) (hmd : md < 2 ^ cl) :
    onWindow (n - cl) (winAdd cl md) (onWindow (n - cl) (winBorrow cl md) x) =
    unloop2StepNat cl md x n := by
  rw [window_borrow cl md x n hcl hmd, window_add cl md _ n hcl]
  rfl

/-! ## The step at `n` is the step at `n = cl` on the window -/

theorem l2thr_self (cl md : Nat) : l2thrNat cl md cl = md := by
  unfold l2thrNat; simp

/-- a function on the window, then another, is their composite on the window -/
theorem onWindow_comp (s : Nat) (f g : Nat → Nat) (x : Nat) :
    onWindow s g (onWindow s f x) = onWindow s (fun h ↦ g (f h)) x := by
  have hS : 0 < 2 ^ s := Nat.two_pow_pos s
  have hlo : x % 2 ^ s < 2 ^ s := Nat.mod_lt _ hS
  unfold onWindow
  have h1 : (x % 2 ^ s + 2 ^ s * f (x / 2 ^ s)) % 2 ^ s = x % 2 ^ s := by
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hlo
  have h2 : (x % 2 ^ s + 2 ^ s * f (x / 2 ^ s)) / 2 ^ s = f (x / 2 ^ s) := by
    rw [Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt hlo, Nat.zero_add]
  rw [h1, h2]

/-- Gidney2025's step at `n = cl` is the window's two statements -/
theorem step_self (cl md h : Nat) (hmd : md < 2 ^ cl) :
    loop2StepNat cl md h cl = winFix cl md (winSub cl md h) := by
  have hc := loop2Step_is_composite cl md h cl (by rw [l2thr_self]; exact hmd)
  rw [l2thr_self] at hc
  exact hc.symm

/-- Gidney2025's inverse step at `n = cl` is the window's two statements -/
theorem unstep_self (cl md h : Nat) (hmd : md < 2 ^ cl) :
    unloop2StepNat cl md h cl = winAdd cl md (winBorrow cl md h) := by
  have hc := unloop2Step_is_composite cl md h cl (by rw [l2thr_self]; exact hmd)
  rw [l2thr_self] at hc
  exact hc.symm

/-- the step at `n` is the step at `n = cl` on the window of the register's bits from `n - cl` up -/
theorem step_at_window (cl md x n : Nat) (hcl : cl ≤ n) (hmd : md < 2 ^ cl) :
    loop2StepNat cl md x n
      = x % 2 ^ (n - cl) + 2 ^ (n - cl) * loop2StepNat cl md (x / 2 ^ (n - cl)) cl := by
  rw [← window_step cl md x n hcl hmd, onWindow_comp, step_self cl md _ hmd]
  rfl

/-- the inverse step at `n` is the inverse step at `n = cl` on the same window -/
theorem unstep_at_window (cl md x n : Nat) (hcl : cl ≤ n) (hmd : md < 2 ^ cl) :
    unloop2StepNat cl md x n
      = x % 2 ^ (n - cl) + 2 ^ (n - cl) * unloop2StepNat cl md (x / 2 ^ (n - cl)) cl := by
  rw [← window_unstep cl md x n hcl hmd, onWindow_comp, unstep_self cl md _ hmd]
  rfl

#verify_clean window_sub
#verify_clean window_fix
#verify_clean window_step
#verify_clean window_borrow
#verify_clean window_add
#verify_clean window_unstep
#verify_clean step_at_window
#verify_clean unstep_at_window

end FormalRV.Audit.AliceBob.Semantic.WindowArith
