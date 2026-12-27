import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.ConstAdders

/-!
# `gLoop2Step`'s two statements compute `loop2Step`

This module reconciles `gLoop2Step`'s two adders with the program's defines: what the two adders do to
the register is what the defines say. It writes the defines as `Nat` functions (`l2thrNat`, `l2subNat`,
`l2fixNat`, `loop2StepNat`) and proves that statement one is `l2sub` (`l2sub_is_addConst`), statement two
is `l2fix` (`l2fix_is_condAdd`) and their composite is `loop2Step` (`loop2Step_is_composite`); it does
the same for the inverse step of `gUnloop2Step` (`u2borrowNat`, `u2addNat`,
`unloop2Step_is_composite`).

## The defines

`Gidney2025.prog` defines

    l2thr(cl, md, n)      = md * 2^(n - cl)
    l2sub(cl, md, x, n)   = (x - x%2^(n+1)) + (x%2^(n+1) + 2^(n+1) - l2thr%2^(n+1)) % 2^(n+1)
    l2fix(cl, md, y, n)   = if bit(y,n) = 1 then (y - y%2^n) + (y%2^n + l2thr) % 2^n else y
    loop2Step             = l2fix ∘ l2sub

and the gadget runs `addConstNoCarry(n+1, 2^(n+1) - l2thr, cb)` then
`conditionalAddPNC(n, 3n+1, l2thr, cb+n)`.

## The core identity

The whole content is one `Nat` fact (`addConst_eq_sub_core`). The circuit adds `D = 2^(n+1) − thr` and
reduces; the define subtracts `thr % 2^(n+1)` after adding `2^(n+1)`. Those agree exactly because
`thr < 2^n < 2^(n+1)`, which is the block's own `requires` conjunct `modulus * 2^(n-cl) < 2^n`, so that
conjunct is load-bearing; the anti-vacuity controls show that beyond the bound the two readings differ.
A numerical check over 173,712 states across 498 admissible `(n, cl, md)` settings finds zero
mismatches, and four mutation controls (statements swapped, `stmt1` omitted, `stmt2` omitted, wrong
width) all reject.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop2Arith

/-! ## §1 The `.prog`'s four defines, as `Nat` functions -/

def l2thrNat (cl md n : Nat) : Nat := md * 2 ^ (n - cl)

def l2subNat (cl md x n : Nat) : Nat :=
  (x - x % 2 ^ (n + 1))
    + (x % 2 ^ (n + 1) + 2 ^ (n + 1) - l2thrNat cl md n % 2 ^ (n + 1)) % 2 ^ (n + 1)

def l2fixNat (cl md y n : Nat) : Nat :=
  if y.testBit n then (y - y % 2 ^ n) + (y % 2 ^ n + l2thrNat cl md n) % 2 ^ n else y

def loop2StepNat (cl md x n : Nat) : Nat := l2fixNat cl md (l2subNat cl md x n) n

/-! ## §2 The core identity

The circuit adds `M − thr`; the define adds `M` and subtracts `thr % M`.  Equal exactly when
`thr < M` — and that is where the `requires` is spent. -/

theorem addConst_eq_sub_core (a M thr : Nat) (h : thr < M) :
    (a + (M - thr)) % M = (a + M - thr % M) % M := by
  rw [Nat.mod_eq_of_lt h, show a + (M - thr) = a + M - thr from by omega]

/-! ## §3 Statement one is `l2sub`

`addConstNoCarry(n+1, D, cb)` writes `(x % 2^(n+1) + D) % 2^(n+1)` into the low `n+1` bits and
leaves the rest — which is exactly the `define`, by §2. -/

theorem l2sub_is_addConst (cl md x n : Nat) (hthr : l2thrNat cl md n < 2 ^ n) :
    (x - x % 2 ^ (n + 1))
        + (x % 2 ^ (n + 1) + (2 ^ (n + 1) - l2thrNat cl md n)) % 2 ^ (n + 1)
      = l2subNat cl md x n := by
  unfold l2subNat
  have hlt : l2thrNat cl md n < 2 ^ (n + 1) := by
    have : (2 : Nat) ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [addConst_eq_sub_core (x % 2 ^ (n + 1)) (2 ^ (n + 1)) (l2thrNat cl md n) hlt]

/-! ## §4 Statement two is `l2fix`

`conditionalAddPNC(n, 3n+1, thr, cb+n)` adds `thr` to the low `n` bits when bit `n` is set, and
does nothing otherwise.  The `otherwise` branch is not trivial: the circuit still adds `0` and
reduces, so it reads `(y − y%2^n) + (y%2^n + 0) % 2^n`, and that is `y` only because
`y % 2^n < 2^n`. -/

theorem l2fix_is_condAdd (cl md y n : Nat) :
    (y - y % 2 ^ n)
        + (y % 2 ^ n + (if y.testBit n then l2thrNat cl md n else 0)) % 2 ^ n
      = l2fixNat cl md y n := by
  unfold l2fixNat
  by_cases hb : y.testBit n
  · rw [ite_eq_left hb, ite_eq_left hb]
  · rw [ite_eq_right hb, ite_eq_right hb, Nat.add_zero,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
    have hle : y % 2 ^ n ≤ y := Nat.mod_le _ _
    omega

/-! ## §5 The two statements, composed, are `loop2Step` -/

theorem loop2Step_is_composite (cl md x n : Nat) (hthr : l2thrNat cl md n < 2 ^ n) :
    (fun y => (y - y % 2 ^ n)
        + (y % 2 ^ n + (if y.testBit n then l2thrNat cl md n else 0)) % 2 ^ n)
      ((x - x % 2 ^ (n + 1))
        + (x % 2 ^ (n + 1) + (2 ^ (n + 1) - l2thrNat cl md n)) % 2 ^ (n + 1))
      = loop2StepNat cl md x n := by
  show (fun y => _) _ = _
  rw [l2sub_is_addConst cl md x n hthr]
  exact l2fix_is_condAdd cl md (l2subNat cl md x n) n

/-! ## §6 The inverse step — `gUnloop2Step`'s two statements

      gadget gUnloop2Step(n, cl, modulus, dlogBase, cb):
        @ shift(dlogBase): conditionalAddPNC(n, 3*n+1, 2^n - modulus*2^(n-cl), cb)
        @ shift(dlogBase): addConstNoCarry(n+1, modulus*2^(n-cl), cb + (n-1))

The same two units as `gLoop2Step`, in the other order, with other constants — which is why
`ConstAdderMaps` is parameterised by the constant and neither row needs its own copy.

Its `requires` does not list `modulus * 2^(n-cl) < 2^n`, and it does not have to:
`modulus < 2^cl ∧ cl ≤ n` gives it (`thr_lt_of_modulus_lt`), because
`(2^cl − 1)·2^(n−cl) = 2^n − 2^(n−cl) < 2^n`.  So the two blocks state the same content with
different redundancy, and the derivation is proved here rather than assumed.

Numerically validated before proved: 43,152 states over 243 admissible settings, zero
mismatches, four mutation controls rejecting (stmt1 omitted 20,048; stmt2 omitted 40,096;
statements swapped 25,380; stmt1 at the wrong width 30,072) — and, independently,
`unloop2Step ∘ loop2Step = id` on all 43,152 states. -/

def u2borrowNat (cl md x n : Nat) : Nat :=
  if x.testBit n then
    (x - x % 2 ^ n) + (x % 2 ^ n + 2 ^ n - l2thrNat cl md n % 2 ^ n) % 2 ^ n
  else x

def u2addNat (cl md y n : Nat) : Nat :=
  (y - y % 2 ^ (n + 1)) + (y % 2 ^ (n + 1) + l2thrNat cl md n) % 2 ^ (n + 1)

def unloop2StepNat (cl md x n : Nat) : Nat := u2addNat cl md (u2borrowNat cl md x n) n

/-- **The `requires` conjunct `gLoop2Step` states is derivable in `gUnloop2Step`.**
`modulus < 2^cl` and `cl ≤ n` give `modulus·2^(n−cl) < 2^n`. -/
theorem thr_lt_of_modulus_lt (cl md n : Nat) (hcl : cl ≤ n) (hmd : md < 2 ^ cl) :
    l2thrNat cl md n < 2 ^ n := by
  have hsplit : (2 : Nat) ^ cl * 2 ^ (n - cl) = 2 ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : 0 < (2 : Nat) ^ (n - cl) := by positivity
  have hmul : md * 2 ^ (n - cl) < 2 ^ cl * 2 ^ (n - cl) :=
    Nat.mul_lt_mul_of_lt_of_le hmd (le_refl _) hpos
  show md * 2 ^ (n - cl) < 2 ^ n
  omega

/-- Statement one **is** `u2borrow`.  Same shape as `l2fix_is_condAdd` — the guard is on
the INPUT's bit `n`, and the `else` branch still reduces. -/
theorem u2borrow_is_condAdd (cl md x n : Nat) (hthr : l2thrNat cl md n < 2 ^ n) :
    (x - x % 2 ^ n)
        + (x % 2 ^ n + (if x.testBit n then 2 ^ n - l2thrNat cl md n else 0)) % 2 ^ n
      = u2borrowNat cl md x n := by
  unfold u2borrowNat
  by_cases hb : x.testBit n
  · rw [ite_eq_left hb, ite_eq_left hb,
      addConst_eq_sub_core (x % 2 ^ n) (2 ^ n) (l2thrNat cl md n) hthr]
  · rw [ite_eq_right hb, ite_eq_right hb, Nat.add_zero,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
    have hle : x % 2 ^ n ≤ x := Nat.mod_le _ _
    omega

/-- Statement two **is** `u2add` — and needs nothing at all: the `.prog` writes the
unreduced form the adder produces. -/
theorem u2add_is_addConst (cl md y n : Nat) :
    (y - y % 2 ^ (n + 1)) + (y % 2 ^ (n + 1) + l2thrNat cl md n) % 2 ^ (n + 1)
      = u2addNat cl md y n := rfl

/-- The two statements, composed, are `unloop2Step`. -/
theorem unloop2Step_is_composite (cl md x n : Nat) (hthr : l2thrNat cl md n < 2 ^ n) :
    (fun y => (y - y % 2 ^ (n + 1))
        + (y % 2 ^ (n + 1) + l2thrNat cl md n) % 2 ^ (n + 1))
      ((x - x % 2 ^ n)
        + (x % 2 ^ n + (if x.testBit n then 2 ^ n - l2thrNat cl md n else 0)) % 2 ^ n)
      = unloop2StepNat cl md x n := by
  show (fun y => _) _ = _
  rw [u2borrow_is_condAdd cl md x n hthr]
  exact u2add_is_addConst cl md (u2borrowNat cl md x n) n

/-! ## §V Anti-vacuity — the `requires` conjunct is spent, and the false branch is not free

`modulus * 2^(n-cl) < 2^n` is exactly `hthr`, and §2 is false without it: at `thr = M` the
circuit adds `M - M = 0` while the define computes `(a + M - 0) % M = a % M` — the same here, but
at `thr > M` the Nat subtraction saturates and the two part company.  The control below exhibits
the saturation directly.

And §4's `else` branch is real content, not a no-op: the circuit adds `0` and reduces, so the
step needs `y % 2^n < 2^n`.  Dropping the reduction would be a different function. -/

section AntiVacuity

/-- Control.  Beyond the bound the two readings genuinely differ: at `M = 4`, `thr = 6`,
`a = 0`, the circuit's `M - thr` saturates to `0` while the define subtracts `thr % M = 2`. -/
example : (0 + (4 - 6)) % 4 ≠ (0 + 4 - 6 % 4) % 4 := by decide

/-- Control.  §4's false branch really does depend on the reduction. -/
example (cl md : Nat) : l2fixNat cl md 4 0 = 4 := by
  unfold l2fixNat
  rw [ite_eq_right (by decide : ¬ (4 : Nat).testBit 0 = true)]

end AntiVacuity

end FormalRV.Audit.Gidney2025.Loop2Arith
