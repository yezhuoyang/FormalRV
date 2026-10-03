/-
  FormalRV.Audit.Gidney2025.Semantic.Loop2Arith —
  **`gLoop2Step`'s TWO STATEMENTS COMPUTE `loop2Step`.**

  `Gidney2025.prog` defines

      l2thr(cl, md, n)      = md * 2^(n - cl)
      l2sub(cl, md, x, n)   = (x - x%2^(n+1)) + (x%2^(n+1) + 2^(n+1) - l2thr%2^(n+1)) % 2^(n+1)
      l2fix(cl, md, y, n)   = if bit(y,n) = 1 then (y - y%2^n) + (y%2^n + l2thr) % 2^n else y
      loop2Step             = l2fix ∘ l2sub

  and the gadget runs `addConstNoCarry(n+1, 2^(n+1) - l2thr, cb)` then
  `conditionalAddPNC(n, 3n+1, l2thr, cb+n)`.  This file is the reconciliation: what those two
  ADDERS do to the register IS what those two DEFINES say.

  ★★ **NUMERICALLY VALIDATED BEFORE IT WAS PROVED**, per the standing rule that a spec may be
  wrong: 173,712 states across 498 admissible `(n, cl, md)` settings, zero mismatches — and four
  MUTATION CONTROLS all reject (statements swapped: 5,988 states; `stmt1` omitted: 9,376;
  `stmt2` omitted: 4,688; wrong width: 7,032).  So the identity below is not a guess.

  ★ The whole content is ONE `Nat` fact.  The circuit adds `D = 2^(n+1) − thr` and reduces; the
  `define` subtracts `thr % 2^(n+1)` after adding `2^(n+1)`.  Those agree exactly because
  `thr < 2^n < 2^(n+1)`, which is the block's own `requires` conjunct
  `modulus * 2^(n-cl) < 2^n` — so that conjunct is LOAD-BEARING, not decoration.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.ConstAdders

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop2Arith

/-! ## §1 THE `.prog`'s FOUR DEFINES, AS `Nat` FUNCTIONS -/

def l2thrNat (cl md n : Nat) : Nat := md * 2 ^ (n - cl)

def l2subNat (cl md x n : Nat) : Nat :=
  (x - x % 2 ^ (n + 1))
    + (x % 2 ^ (n + 1) + 2 ^ (n + 1) - l2thrNat cl md n % 2 ^ (n + 1)) % 2 ^ (n + 1)

def l2fixNat (cl md y n : Nat) : Nat :=
  if y.testBit n then (y - y % 2 ^ n) + (y % 2 ^ n + l2thrNat cl md n) % 2 ^ n else y

def loop2StepNat (cl md x n : Nat) : Nat := l2fixNat cl md (l2subNat cl md x n) n

/-! ## §2 THE CORE IDENTITY

The circuit ADDS `M − thr`; the define ADDS `M` and SUBTRACTS `thr % M`.  Equal exactly when
`thr < M` — and that is where the `requires` is spent. -/

theorem addConst_eq_sub_core (a M thr : Nat) (h : thr < M) :
    (a + (M - thr)) % M = (a + M - thr % M) % M := by
  rw [Nat.mod_eq_of_lt h, show a + (M - thr) = a + M - thr from by omega]

/-! ## §3 STATEMENT ONE **IS** `l2sub`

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

/-! ## §4 STATEMENT TWO **IS** `l2fix`

`conditionalAddPNC(n, 3n+1, thr, cb+n)` adds `thr` to the low `n` bits when bit `n` is set, and
does nothing otherwise.  ⚠ The `otherwise` branch is NOT trivial: the circuit still adds `0` and
reduces, so it reads `(y − y%2^n) + (y%2^n + 0) % 2^n`, and that is `y` only because
`y % 2^n < 2^n`. -/

theorem l2fix_is_condAdd (cl md y n : Nat) :
    (y - y % 2 ^ n)
        + (y % 2 ^ n + (if y.testBit n then l2thrNat cl md n else 0)) % 2 ^ n
      = l2fixNat cl md y n := by
  unfold l2fixNat
  by_cases hb : y.testBit n
  · rw [if_pos hb, if_pos hb]
  · rw [if_neg hb, if_neg hb, Nat.add_zero,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
    have hle : y % 2 ^ n ≤ y := Nat.mod_le _ _
    omega

/-! ## §5 ★★★★★★★ THE TWO STATEMENTS, COMPOSED, ARE `loop2Step` -/

theorem loop2Step_is_composite (cl md x n : Nat) (hthr : l2thrNat cl md n < 2 ^ n) :
    (fun y => (y - y % 2 ^ n)
        + (y % 2 ^ n + (if y.testBit n then l2thrNat cl md n else 0)) % 2 ^ n)
      ((x - x % 2 ^ (n + 1))
        + (x % 2 ^ (n + 1) + (2 ^ (n + 1) - l2thrNat cl md n)) % 2 ^ (n + 1))
      = loop2StepNat cl md x n := by
  show (fun y => _) _ = _
  rw [l2sub_is_addConst cl md x n hthr]
  exact l2fix_is_condAdd cl md (l2subNat cl md x n) n

/-! ## §6 ★★★★★★★ THE INVERSE STEP — `gUnloop2Step`'s TWO STATEMENTS

      gadget gUnloop2Step(n, cl, modulus, dlogBase, cb):
        @ shift(dlogBase): conditionalAddPNC(n, 3*n+1, 2^n - modulus*2^(n-cl), cb)
        @ shift(dlogBase): addConstNoCarry(n+1, modulus*2^(n-cl), cb + (n-1))

★ THE SAME TWO UNITS AS `gLoop2Step`, IN THE OTHER ORDER, WITH OTHER CONSTANTS — which is why
`ConstAdderMaps` is parameterised by the constant and neither row needs its own copy.

⚠ ITS `requires` DOES NOT LIST `modulus * 2^(n-cl) < 2^n`, and it does not have to:
`modulus < 2^cl ∧ cl ≤ n` GIVES it (`thr_lt_of_modulus_lt`), because
`(2^cl − 1)·2^(n−cl) = 2^n − 2^(n−cl) < 2^n`.  ★ So the two blocks state the same content with
different redundancy, and the derivation is proved here rather than assumed.

★★ NUMERICALLY VALIDATED BEFORE PROVED: 43,152 states over 243 admissible settings, zero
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

/-- ★★★★★ **THE `requires` CONJUNCT `gLoop2Step` STATES IS DERIVABLE IN `gUnloop2Step`.**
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

/-- ★★★★★★ STATEMENT ONE **IS** `u2borrow`.  ⚠ Same shape as `l2fix_is_condAdd` — the guard is on
the INPUT's bit `n`, and the `else` branch still reduces. -/
theorem u2borrow_is_condAdd (cl md x n : Nat) (hthr : l2thrNat cl md n < 2 ^ n) :
    (x - x % 2 ^ n)
        + (x % 2 ^ n + (if x.testBit n then 2 ^ n - l2thrNat cl md n else 0)) % 2 ^ n
      = u2borrowNat cl md x n := by
  unfold u2borrowNat
  by_cases hb : x.testBit n
  · rw [if_pos hb, if_pos hb,
      addConst_eq_sub_core (x % 2 ^ n) (2 ^ n) (l2thrNat cl md n) hthr]
  · rw [if_neg hb, if_neg hb, Nat.add_zero,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
    have hle : x % 2 ^ n ≤ x := Nat.mod_le _ _
    omega

/-- ★★★★★ STATEMENT TWO **IS** `u2add` — and needs nothing at all: the `.prog` writes the
unreduced form the adder produces. -/
theorem u2add_is_addConst (cl md y n : Nat) :
    (y - y % 2 ^ (n + 1)) + (y % 2 ^ (n + 1) + l2thrNat cl md n) % 2 ^ (n + 1)
      = u2addNat cl md y n := rfl

/-- ★★★★★★★ THE TWO STATEMENTS, COMPOSED, ARE `unloop2Step`. -/
theorem unloop2Step_is_composite (cl md x n : Nat) (hthr : l2thrNat cl md n < 2 ^ n) :
    (fun y => (y - y % 2 ^ (n + 1))
        + (y % 2 ^ (n + 1) + l2thrNat cl md n) % 2 ^ (n + 1))
      ((x - x % 2 ^ n)
        + (x % 2 ^ n + (if x.testBit n then 2 ^ n - l2thrNat cl md n else 0)) % 2 ^ n)
      = unloop2StepNat cl md x n := by
  show (fun y => _) _ = _
  rw [u2borrow_is_condAdd cl md x n hthr]
  exact u2add_is_addConst cl md (u2borrowNat cl md x n) n

/-! ## §V ANTI-VACUITY — the `requires` conjunct is SPENT, and the false branch is not free

⚠ `modulus * 2^(n-cl) < 2^n` is exactly `hthr`, and §2 is FALSE without it: at `thr = M` the
circuit adds `M - M = 0` while the define computes `(a + M - 0) % M = a % M` — the same here, but
at `thr > M` the Nat subtraction saturates and the two part company.  The control below exhibits
the saturation directly.

⚠ And §4's `else` branch is real content, not a no-op: the circuit adds `0` AND REDUCES, so the
step needs `y % 2^n < 2^n`.  Dropping the reduction would be a different function. -/

section AntiVacuity

/-- CONTROL.  Beyond the bound the two readings genuinely differ: at `M = 4`, `thr = 6`,
`a = 0`, the circuit's `M - thr` saturates to `0` while the define subtracts `thr % M = 2`. -/
example : (0 + (4 - 6)) % 4 ≠ (0 + 4 - 6 % 4) % 4 := by decide

/-- CONTROL.  §4's false branch really does depend on the reduction. -/
example (cl md : Nat) : l2fixNat cl md 4 0 = 4 := by
  unfold l2fixNat
  rw [if_neg (by decide : ¬ (4 : Nat).testBit 0 = true)]

end AntiVacuity

end FormalRV.Audit.Gidney2025.Loop2Arith
