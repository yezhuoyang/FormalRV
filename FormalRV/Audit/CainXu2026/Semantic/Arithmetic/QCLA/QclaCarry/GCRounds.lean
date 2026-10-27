import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCarry.PRounds

/-!
# Draper's carry-lookahead tree: the G and C rounds

One G level lowered and what it computes (`gLevel_one_value`, `gLevel_up_value`), the G rounds
lowered (`qclaGRounds_lower`) and their invariant: after `m` levels every multiple of `2^m` holds
its width-`2^m` generate. One C level lowered and what it computes, both arms being
`gSpan_C_step`; the ν-bridge, after any `M ≥ e` G levels an odd multiple of `2^e` still holds its
width-`2^e` generate; and the C rounds, the first descending loop (`qclaCRounds_lower`,
`applyNat_cRun_succ`), with their invariant: every multiple of `2^s` holds `cPG`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open Matrix FormalRV.Arithmetic

/-! ## §8 ONE G LEVEL, LOWERED

`qclaGLevel` has the same two-branch shape as `qclaPLevel` and the same `F + 4`, but **its loop
starts at `r = 0`, not `r = 1`** — so cell `k` is trip `r = k` and none of §4's `+1` shifts apply.
Level `s` targets `qz + 2^s (r+1)`, i.e. exactly the multiples of `2^s` in `(0, n]`. -/

abbrev qcCallGLevel (n qb st qz qx s : Nat) : Circ := Circ.call "qclaGLevel"
  [GExpr.lit n, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx, GExpr.lit s]
  (MapExpr.gen (GExpr.var "#i"))

/-- level `1`: control the `qz` band's ODD wire, read `p` from `qb`, write the EVEN wire above. -/
theorem qclaGLevel_lower_one (dim n qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 4) env (qcCallGLevel n qb st qz qx 1)).toBaseCom [] dim venv 0
      = some (gateCom dim
          (ccxLevel (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (n / 2))) := by
  have hel : elabAt cxGadgets [] (F + 4) env (qcCallGLevel n qb st qz qx 1)
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CCX (GExpr.lit (qz + 2 * (0 + k) + 1))
                   (GExpr.lit (qb + st * (2 * (0 + k) + 1)))
                   (GExpr.lit (qz + 2 * (0 + k) + 2)))
          (n / 2 ^ 1 - 0) := rfl
  rw [hel, show n / 2 ^ 1 - 0 = n / 2 from by norm_num]
  refine toBaseCom_ccxLevel [] venv 0 _ (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (fun k => ?_) _
  rw [show qz + 2 * (0 + k) + 1 = qz + 1 + 2 * k from by ring,
    show qb + st * (2 * (0 + k) + 1) = qb + st + 2 * st * k from by ring,
    show qz + 2 * (0 + k) + 2 = qz + 2 + 2 * k from by ring]
  show some (Com.embedU (BaseUCom.CCX (0 + (qz + 1 + 2 * k)) (0 + (qb + st + 2 * st * k))
      (0 + (qz + 2 + 2 * k)))) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  rfl

/-- level `t + 2`: control the `qz` wire one HALF-BLOCK down, read the propagate the P tree left in
`qx`, write the wire a FULL block up. -/
theorem qclaGLevel_lower_up (dim n qb st qz qx t F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 4) env (qcCallGLevel n qb st qz qx (t + 2))).toBaseCom
        [] dim venv 0
      = some (gateCom dim
          (ccxLevel (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
            (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (n / 2 ^ (t + 2)))) := by
  have hd0 : n / 2 ^ t ≤ n := Nat.div_le_self n (2 ^ t)
  have hel : elabAt cxGadgets [] (F + 4) env (qcCallGLevel n qb st qz qx (t + 2))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CCX (GExpr.lit (qz + 2 ^ (t + 2) * (0 + k) + 2 ^ (t + 2 - 1)))
                   (GExpr.lit (qx + n - n / 2 ^ (t + 2 - 2) + 2 * (0 + k) + 1))
                   (GExpr.lit (qz + 2 ^ (t + 2) * ((0 + k) + 1))))
          (n / 2 ^ (t + 2) - 0) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_ccxLevel [] venv 0 _ (qz + 2 ^ (t + 1)) (2 ^ (t + 2))
    (qx + pBase n t + 1) 2 (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (fun k => ?_) _
  rw [pBase,
    show qz + 2 ^ (t + 2) * (0 + k) + 2 ^ (t + 2 - 1)
        = qz + 2 ^ (t + 1) + 2 ^ (t + 2) * k from by
      rw [show t + 2 - 1 = t + 1 from by omega]; ring,
    show qx + n - n / 2 ^ (t + 2 - 2) + 2 * (0 + k) + 1
        = qx + (n - n / 2 ^ t) + 1 + 2 * k from by
      rw [show t + 2 - 2 = t from by omega]; omega,
    show qz + 2 ^ (t + 2) * ((0 + k) + 1) = qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k from by ring]
  show some (Com.embedU (BaseUCom.CCX (0 + (qz + 2 ^ (t + 1) + 2 ^ (t + 2) * k))
      (0 + (qx + (n - n / 2 ^ t) + 1 + 2 * k))
      (0 + (qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k)))) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  rfl

/-! ## §9 WHAT ONE G LEVEL COMPUTES

⭐ §9's `up` arm is `gSpan_G_step` VERBATIM — the merge, the operand order and the widths all come
from `CarryTreeBasis`, and everything here is about WHICH WIRE holds what. -/

/-- **LEVEL 1 MERGES ADJACENT BITS.**  The `qz` band starts holding `|2g⟩`, so wire `j` holds
`g_(j−1)` = `gSpan p g (j−1) 1`; level 1 turns each even wire into a width-2 generate. -/
theorem gLevel_one_value (n qb st qz p g : Nat) (hst : 0 < st) (f : BasisFn)
    (hzg : ∀ j, 1 ≤ j → j ≤ n → f (qz + j) = Nat.testBit g (j - 1))
    (hbits : ∀ i, i < n → f (qb + st * i) = Nat.testBit p i)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (k : Nat) (hk : k < n / 2) :
    Gate.applyNat (ccxLevel (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (n / 2)) f (qz + 2 + 2 * k)
      = gSpan p g (2 * (k + 1) - 2 ^ 1) (2 ^ 1) := by
  have hmul : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
  have hb2 : 2 * (k + 1) ≤ n := by omega
  rw [ccxLevel_at (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (by omega) f (n / 2)
      (fun i _ j _ => by omega)
      (fun i hi j hj => by
        rw [show qb + st + 2 * st * i = qb + st * (2 * i + 1) from by ring,
          show qz + 2 + 2 * j = qz + (2 * j + 2) from by ring]
        exact hqbz (2 * i + 1) (by omega) (2 * j + 2) (by omega))
      k hk,
    show qz + 2 + 2 * k = qz + (2 * k + 2) from by ring,
    show qz + 1 + 2 * k = qz + (2 * k + 1) from by ring,
    show qb + st + 2 * st * k = qb + st * (2 * k + 1) from by ring,
    hzg (2 * k + 2) (by omega) (by omega), hzg (2 * k + 1) (by omega) (by omega),
    hbits (2 * k + 1) (by omega),
    show 2 * (k + 1) - 2 ^ 1 = 2 * k from by omega,
    show (2 : Nat) ^ 1 = 1 + 1 from by norm_num,
    gSpan_split p g (2 * k) 1 1, gSpan_one, gSpan_one, pSpan_one,
    show 2 * k + 1 - 1 = 2 * k from by omega, show 2 * k + 2 - 1 = 2 * k + 1 from by omega]
  -- `ccxLevel_at` returns `target ^^ (control₁ && control₂)` in the CIRCUIT's order; §2 states
  --   the law with the PROPAGATE first.  Same value, and this is the one `Bool` step that says so.
  cases Nat.testBit g (2 * k + 1) <;> cases Nat.testBit g (2 * k) <;>
    cases Nat.testBit p (2 * k + 1) <;> rfl

/-- **LEVEL `t+2` IS `gSpan_G_step`.**  The target holds the UPPER half's generate, the
`qz` control the LOWER half's, and the `qx` control the upper half's propagate.

Every bound here is staged through `Nat.mul_le_mul_left` / `Nat.div_mul_le_self` before `omega`
sees it: omega cannot divide by a SYMBOLIC `2^(t+1)`, nor multiply two atoms, so asking it to do
either directly fails with a counterexample that looks like a real gap and is not one. -/
theorem gLevel_up_value (n qx qz p g t : Nat) (f : BasisFn)
    (hzprev : ∀ u, 1 ≤ u → 2 ^ (t + 1) * u ≤ n →
      f (qz + 2 ^ (t + 1) * u) = gSpan p g (2 ^ (t + 1) * u - 2 ^ (t + 1)) (2 ^ (t + 1)))
    (hxblk : ∀ r, 1 ≤ r → r < n / 2 ^ (t + 1) →
      f (qx + pBase n t + r) = pSpan p (2 ^ (t + 1) * r) (2 ^ (t + 1)))
    (hqxz : ∀ r, r < n / 2 ^ (t + 1) → ∀ u, 2 ^ (t + 1) * u ≤ n →
      qx + pBase n t + r ≠ qz + 2 ^ (t + 1) * u)
    (k : Nat) (hk : k < n / 2 ^ (t + 2)) :
    Gate.applyNat (ccxLevel (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
        (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (n / 2 ^ (t + 2))) f (qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k)
      = gSpan p g (2 ^ (t + 2) * (k + 1) - 2 ^ (t + 2)) (2 ^ (t + 2)) := by
  have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
  have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
  have hhalf : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
    rw [show t + 2 = (t + 1) + 1 from by omega, pow_succ, Nat.div_div_eq_div_mul]
  -- the block index bound, in the ONE form omega can chain
  have hA2 : 2 * (k + 1) ≤ n / 2 ^ (t + 1) := by
    have h1 : k + 1 ≤ n / 2 ^ (t + 2) := hk
    rw [hhalf] at h1
    omega
  -- `j ≤ n` for every wire this cell touches
  have hfitAll : ∀ c, c ≤ 2 * (k + 1) → 2 ^ (t + 1) * c ≤ n := by
    intro c hc
    have h1 : 2 ^ (t + 1) * c ≤ 2 ^ (t + 1) * (n / 2 ^ (t + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ (t + 1) * (n / 2 ^ (t + 1)) ≤ n := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ (t + 1))
    omega
  -- `A * (x + 1) - A = A * x`, three times
  have hsub1 : 2 ^ (t + 1) * (2 * (k + 1)) - 2 ^ (t + 1) = 2 ^ (t + 1) * (2 * k + 1) := by
    rw [show 2 ^ (t + 1) * (2 * (k + 1)) = 2 ^ (t + 1) * (2 * k + 1) + 2 ^ (t + 1) from by ring]
    exact Nat.add_sub_cancel _ _
  have hsub2 : 2 ^ (t + 1) * (2 * k + 1) - 2 ^ (t + 1) = 2 ^ (t + 2) * k := by
    rw [show 2 ^ (t + 1) * (2 * k + 1) = 2 ^ (t + 2) * k + 2 ^ (t + 1) from by rw [hpow]; ring]
    exact Nat.add_sub_cancel _ _
  have hsub3 : 2 ^ (t + 2) * (k + 1) - 2 ^ (t + 2) = 2 ^ (t + 2) * k := by
    rw [show 2 ^ (t + 2) * (k + 1) = 2 ^ (t + 2) * k + 2 ^ (t + 2) from by ring]
    exact Nat.add_sub_cancel _ _
  rw [ccxLevel_at (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
      (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (by omega) f (n / 2 ^ (t + 2))
      (fun i _ j _ => by
        -- NOT `omega` on `he` directly: after `hpow` the equation contains `2^(t+1) * 2 * i`,
        --   an atom times a VARIABLE, which omega cannot see through.  Re-associating BOTH sides
        --   into `2^(t+1) * _` first turns it into one cancellation.
        intro he
        have e1 : qz + 2 ^ (t + 1) + 2 ^ (t + 2) * i = qz + 2 ^ (t + 1) * (2 * i + 1) := by
          rw [hpow]; ring
        have e2 : qz + 2 ^ (t + 2) + 2 ^ (t + 2) * j = qz + 2 ^ (t + 1) * (2 * (j + 1)) := by
          rw [hpow]; ring
        rw [e1, e2] at he
        have := Nat.eq_of_mul_eq_mul_left hpos (by omega : 2 ^ (t + 1) * (2 * i + 1)
          = 2 ^ (t + 1) * (2 * (j + 1)))
        omega)
      (fun i hi j hj => by
        have hj2 : 2 * (j + 1) ≤ n / 2 ^ (t + 1) := by
          have h1 : j + 1 ≤ n / 2 ^ (t + 2) := hj
          rw [hhalf] at h1
          omega
        have hjfit : 2 ^ (t + 1) * (2 * (j + 1)) ≤ n := by
          have h1 : 2 ^ (t + 1) * (2 * (j + 1)) ≤ 2 ^ (t + 1) * (n / 2 ^ (t + 1)) :=
            Nat.mul_le_mul_left _ hj2
          have h2 : 2 ^ (t + 1) * (n / 2 ^ (t + 1)) ≤ n := by
            rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ (t + 1))
          omega
        have hi2 : 2 * (i + 1) ≤ n / 2 ^ (t + 1) := by
          have h1 : i + 1 ≤ n / 2 ^ (t + 2) := hi
          rw [hhalf] at h1
          omega
        rw [show qx + pBase n t + 1 + 2 * i = qx + pBase n t + (2 * i + 1) from by ring,
          show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * j = qz + 2 ^ (t + 1) * (2 * (j + 1)) from by
            rw [hpow]; ring]
        exact hqxz (2 * i + 1) (by omega) (2 * (j + 1)) hjfit)
      k hk,
    show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k = qz + 2 ^ (t + 1) * (2 * (k + 1)) from by
      rw [hpow]; ring,
    show qz + 2 ^ (t + 1) + 2 ^ (t + 2) * k = qz + 2 ^ (t + 1) * (2 * k + 1) from by
      rw [hpow]; ring,
    show qx + pBase n t + 1 + 2 * k = qx + pBase n t + (2 * k + 1) from by ring,
    hzprev (2 * (k + 1)) (by omega) (hfitAll _ (by omega)),
    hzprev (2 * k + 1) (by omega) (hfitAll _ (by omega)),
    hxblk (2 * k + 1) (by omega) (by omega), hsub1, hsub2, hsub3,
    Bool.and_comm (gSpan p g (2 ^ (t + 2) * k) (2 ^ (t + 1)))
      (pSpan p (2 ^ (t + 1) * (2 * k + 1)) (2 ^ (t + 1)))]
  exact gSpan_G_step p g (t + 1) k

/-! ### §9b ANTI-VACUITY — the G level really PROPAGATES a carry

`n = 8`, `qb = 0`, `st = 2`, `qz = 100`, `g = 1` (a carry born at position 0), and the propagate
word switched between `p = 2` (`p₁ = 1`) and `p = 0`.

    gSpan p g 0 2  =  g₁ ⊕ (p₁ && g₀)  =  0 ⊕ (p₁ && 1)

so the merged wire is `true` exactly when `p₁` is set: at `p = 2` the carry travels through
position 1, at `p = 0` it dies there.  A level that dropped the `&&`, or read the wrong `qb`
wire, would give the same answer to both. -/

/-! ## §10 THE G ROUNDS, LOWERED

`qclaGRounds` is `for 1 ≤ s < lg + 1`, so it runs `lg` levels and its cell at index `k` is level
`s = k + 1` — same indexing convention as §6. -/

noncomputable def gLevelGate (n qb st qz qx : Nat) : Nat → Gate
  | 0     => ccxLevel (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (n / 2)
  | t + 1 => ccxLevel (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
               (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (n / 2 ^ (t + 2))

theorem qclaGRounds_lower (dim n lg qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 6) env
        (Circ.call "qclaGRounds"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (gLevelGate n qb st qz qx) lg)) := by
  have hel : elabAt cxGadgets [] (F + 6) env
      (Circ.call "qclaGRounds"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          elabAt cxGadgets [] (F + 4)
            (("s", 1 + k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
              :: ("qx", qx) :: env)
            (qcCallGLevel n qb st qz qx (1 + k)))
          (lg + 1 - 1) := rfl
  rw [hel, show lg + 1 - 1 = lg from by omega]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (gLevelGate n qb st qz qx) (fun k => ?_) _
  cases k with
  | zero =>
      rw [show 1 + 0 = 1 from rfl, qclaGLevel_lower_one dim n qb st qz qx F _ venv]
      rfl
  | succ t =>
      rw [show 1 + (t + 1) = t + 2 from by omega,
        qclaGLevel_lower_up dim n qb st qz qx t F _ venv]
      rfl

/-! ## §11 WHAT THE G ROUNDS COMPUTE

⭐⭐ **THE INVARIANT IS SIMPLER THAN THE MEASUREMENT SUGGESTED.**  `qcla_levels.py` reports the
state after level `s` as `Z[j] = gSpan p g (j − 2^e) (2^e)` with `e = min(ν j, s)` — indexed by the
2-ADIC VALUATION of the wire.  But the only clause the NEXT level ever reads is the one at
`ν j ≥ s`, so the inductive statement can be just

    after `m` levels, EVERY MULTIPLE OF `2^m` holds its width-`2^m` generate.

That is exactly `gLevel_up_value`'s `hzprev`, and it is exactly what level `m` re-establishes at
`m + 1` — the wires with `ν j < m` are along for the ride and never consulted.  Carrying `ν`
through the induction would have been a second, harder proof about the same circuit. -/

/-- one G level touches only the multiples of `2^(m+1)`. -/
theorem gLevelGate_off (n qb st qz qx m : Nat) (f : BasisFn) (w : Nat)
    (hw : ∀ k, k < n / 2 ^ (m + 1) → w ≠ qz + 2 ^ (m + 1) * (k + 1)) :
    Gate.applyNat (gLevelGate n qb st qz qx m) f w = f w := by
  cases m with
  | zero =>
      refine ccxLevel_off _ _ _ _ _ _ f w _ (fun k hk => ?_)
      rw [show qz + 2 + 2 * k = qz + 2 ^ (0 + 1) * (k + 1) from by norm_num; ring]
      exact hw k (by simpa using hk)
  | succ t =>
      refine ccxLevel_off _ _ _ _ _ _ f w _ (fun k hk => ?_)
      rw [show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k = qz + 2 ^ (t + 1 + 1) * (k + 1) from by ring]
      exact hw k hk

theorem gRounds_off (n qb st qz qx : Nat) (f : BasisFn) (w : Nat) :
    ∀ m, (∀ t, t < m → ∀ k, k < n / 2 ^ (t + 1) → w ≠ qz + 2 ^ (t + 1) * (k + 1)) →
      Gate.applyNat (ascGate (gLevelGate n qb st qz qx) m) f w = f w := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ M ih =>
      intro hw
      rw [applyNat_ascGate_succ,
        gLevelGate_off n qb st qz qx M _ w (fun k hk => hw M (by omega) k hk),
        ih (fun t ht k hk => hw t (by omega) k hk)]

/-! ### §11b ANTI-VACUITY — a carry really travels the WHOLE tree

`n = 4`, `qb = 0`, `st = 2`, `qz = 100`, `qx = 20`, `g = 1` (a carry born at position 0), two G
levels.  Wire `qz + 4` then holds the carry OUT of `[0, 4)`, and switching one propagate bit
switches it:

    p = 0b1110   c₁=1, c₂=1, c₃=1, c₄=1   the carry crosses all four positions
    p = 0b1010   c₁=1, c₂=1, c₃=0, c₄=0   it dies at position 2, where p₂ = 0

This is the FULL round induction, not one level: the answer at `qz + 4` is produced by level 2
reading what level 1 left at `qz + 2`, and by the P tree's block at `qx + 1`. -/

/-! ## §12 ONE C LEVEL, LOWERED

THE THIRD SET OF INDEX CONVENTIONS IN ONE GADGET.  `qclaCLevel`'s `if` tests `s = 0` (not
`s − 1 = 0` as the P and G levels do), its loop starts at `r = 1`, and its trip count is
`(n/2^s + 1)/2 − 1` — a CEILING half, not a floor.  Level `s` targets `qz + 2^s (2r+1)`: the wires
whose 2-adic valuation is EXACTLY `s`, which is precisely the set the G rounds left half-finished.

Both branches are `F + 4` again, and both were read off a concrete elaboration first
(`s = 0, 1, 2` at `n = 8`; at `s = 2` the trip count is already `0` and the level is `skip`). -/

abbrev qcCallCLevel (n qb st qz qx s : Nat) : Circ := Circ.call "qclaCLevel"
  [GExpr.lit n, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx, GExpr.lit s]
  (MapExpr.gen (GExpr.var "#i"))

/-- level `0`: the finished EVEN wire and `p` itself decide the ODD wire above it. -/
theorem qclaCLevel_lower_zero (dim n qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 4) env (qcCallCLevel n qb st qz qx 0)).toBaseCom [] dim venv 0
      = some (gateCom dim
          (ccxLevel (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2 ((n + 1) / 2 - 1))) := by
  have hel : elabAt cxGadgets [] (F + 4) env (qcCallCLevel n qb st qz qx 0)
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CCX (GExpr.lit (qz + 2 * (1 + k)))
                   (GExpr.lit (qb + st * (2 * (1 + k))))
                   (GExpr.lit (qz + 2 * (1 + k) + 1)))
          ((n / 2 ^ 0 + 1) / 2 - 1) := rfl
  rw [hel, show (n / 2 ^ 0 + 1) / 2 - 1 = (n + 1) / 2 - 1 from by norm_num]
  refine toBaseCom_ccxLevel [] venv 0 _ (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2
    (fun k => ?_) _
  rw [show qz + 2 * (1 + k) = qz + 2 + 2 * k from by ring,
    show qb + st * (2 * (1 + k)) = qb + 2 * st + 2 * st * k from by ring,
    show qz + 2 + 2 * k + 1 = qz + 3 + 2 * k from by ring]
  show some (Com.embedU (BaseUCom.CCX (0 + (qz + 2 + 2 * k)) (0 + (qb + 2 * st + 2 * st * k))
      (0 + (qz + 3 + 2 * k)))) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  rfl

/-- level `t + 1`: the finished wire a FULL block down, and the P tree's block, decide the wire at
valuation exactly `t + 1`. -/
theorem qclaCLevel_lower_up (dim n qb st qz qx t F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 4) env (qcCallCLevel n qb st qz qx (t + 1))).toBaseCom
        [] dim venv 0
      = some (gateCom dim
          (ccxLevel (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
            (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) ((n / 2 ^ (t + 1) + 1) / 2 - 1))) := by
  have hd0 : n / 2 ^ t ≤ n := Nat.div_le_self n (2 ^ t)
  have hel : elabAt cxGadgets [] (F + 4) env (qcCallCLevel n qb st qz qx (t + 1))
      = FormalRV.QParam.unrollAsc (fun k =>
          Circ.CCX (GExpr.lit (qz + 2 ^ (t + 1 + 1) * (1 + k)))
                   (GExpr.lit (qx + n - n / 2 ^ (t + 1 - 1) + 2 * (1 + k)))
                   (GExpr.lit (qz + 2 ^ (t + 1) * (2 * (1 + k) + 1))))
          ((n / 2 ^ (t + 1) + 1) / 2 - 1) := rfl
  rw [hel]
  refine toBaseCom_ccxLevel [] venv 0 _ (qz + 2 ^ (t + 2)) (2 ^ (t + 2))
    (qx + pBase n t + 2) 2 (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) (fun k => ?_) _
  rw [pBase,
    show qz + 2 ^ (t + 1 + 1) * (1 + k) = qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k from by ring,
    show qx + n - n / 2 ^ (t + 1 - 1) + 2 * (1 + k) = qx + (n - n / 2 ^ t) + 2 + 2 * k from by
      rw [show t + 1 - 1 = t from by omega]; omega,
    show qz + 2 ^ (t + 1) * (2 * (1 + k) + 1) = qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k from by
      rw [show (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 from by ring]; ring]
  show some (Com.embedU (BaseUCom.CCX (0 + (qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k))
      (0 + (qx + (n - n / 2 ^ t) + 2 + 2 * k))
      (0 + (qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k)))) = _
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  rfl

/-! ## §13 WHAT ONE C LEVEL COMPUTES — both arms are `gSpan_C_step`

A C level merges a FINISHED PREFIX `[0, 2^(s+1) r)` with the block `[2^(s+1) r, 2^s(2r+1))` its
target already holds.  That is §3's third step, and both arms cite it unchanged. -/

/-- **LEVEL 0.**  The `qb` band supplies the one-bit propagate; the even wire below supplies
the finished carry. -/
theorem cLevel_zero_value (n qb st qz p g : Nat) (hst : 0 < st) (f : BasisFn)
    (hzodd : ∀ r, 1 ≤ r → 2 * r + 1 ≤ n → f (qz + (2 * r + 1)) = gSpan p g (2 * r) 1)
    (hzdone : ∀ r, 1 ≤ r → 2 * r ≤ n → f (qz + 2 * r) = gSpan p g 0 (2 * r))
    (hbits : ∀ i, i < n → f (qb + st * i) = Nat.testBit p i)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (k : Nat) (hk : k < (n + 1) / 2 - 1) :
    Gate.applyNat (ccxLevel (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2 ((n + 1) / 2 - 1)) f
        (qz + 3 + 2 * k)
      = gSpan p g 0 (2 ^ 0 * (2 * (1 + k) + 1)) := by
  have hb : 2 * (1 + k) + 1 ≤ n := by omega
  rw [ccxLevel_at (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2 (by omega) f ((n + 1) / 2 - 1)
      (fun i _ j _ => by omega)
      (fun i hi j hj => by
        rw [show qb + 2 * st + 2 * st * i = qb + st * (2 * (1 + i)) from by ring,
          show qz + 3 + 2 * j = qz + (2 * (1 + j) + 1) from by ring]
        exact hqbz (2 * (1 + i)) (by omega) (2 * (1 + j) + 1) (by omega))
      k hk,
    show qz + 3 + 2 * k = qz + (2 * (1 + k) + 1) from by ring,
    show qz + 2 + 2 * k = qz + 2 * (1 + k) from by ring,
    show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring,
    hzodd (1 + k) (by omega) (by omega), hzdone (1 + k) (by omega) (by omega),
    hbits (2 * (1 + k)) (by omega), Bool.and_comm]
  exact gSpan_C_step p g 0 (1 + k)

/-- **LEVEL `t+1` IS `gSpan_C_step`.**  Same three reads, one block up.

Every cell is fitted from its OWN index (`hfitc`).  An earlier draft bounded cell `j`'s wire by
cell `k`'s — but `j` and `k` are INDEPENDENT indices of the same level and there is no `j ≤ k`.
`omega` refused it, and it was right to. -/
theorem cLevel_up_value (n qx qz p g t : Nat) (f : BasisFn)
    (hztgt : ∀ r, 1 ≤ r → 2 ^ (t + 1) * (2 * r + 1) ≤ n →
      f (qz + 2 ^ (t + 1) * (2 * r + 1)) = gSpan p g (2 ^ (t + 2) * r) (2 ^ (t + 1)))
    (hzdone : ∀ r, 1 ≤ r → 2 ^ (t + 2) * r ≤ n →
      f (qz + 2 ^ (t + 2) * r) = gSpan p g 0 (2 ^ (t + 2) * r))
    (hxblk : ∀ r, 1 ≤ r → r < n / 2 ^ (t + 1) →
      f (qx + pBase n t + r) = pSpan p (2 ^ (t + 1) * r) (2 ^ (t + 1)))
    (hqxz : ∀ r, r < n / 2 ^ (t + 1) → ∀ j, j ≤ n → qx + pBase n t + r ≠ qz + j)
    (k : Nat) (hk : k < (n / 2 ^ (t + 1) + 1) / 2 - 1) :
    Gate.applyNat (ccxLevel (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
        (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) ((n / 2 ^ (t + 1) + 1) / 2 - 1)) f
        (qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k)
      = gSpan p g 0 (2 ^ (t + 1) * (2 * (1 + k) + 1)) := by
  have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
  have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
  have hdml : 2 ^ (t + 1) * (n / 2 ^ (t + 1)) ≤ n := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ (t + 1))
  -- omega cannot divide by a symbolic `2^(t+1)`; `generalize` makes the quotient a variable.
  have hcell : ∀ i, i < (n / 2 ^ (t + 1) + 1) / 2 - 1 → 2 * (1 + i) < n / 2 ^ (t + 1) := by
    intro i hi
    generalize hA : n / 2 ^ (t + 1) = A at hi ⊢
    omega
  have hfitc : ∀ i, i < (n / 2 ^ (t + 1) + 1) / 2 - 1 →
      2 ^ (t + 1) * (2 * (1 + i) + 1) ≤ n := by
    intro i hi
    have h1 : 2 * (1 + i) + 1 ≤ n / 2 ^ (t + 1) := by have := hcell i hi; omega
    have h2 : 2 ^ (t + 1) * (2 * (1 + i) + 1) ≤ 2 ^ (t + 1) * (n / 2 ^ (t + 1)) :=
      Nat.mul_le_mul_left _ h1
    omega
  have hfitEven : ∀ i, i < (n / 2 ^ (t + 1) + 1) / 2 - 1 →
      2 ^ (t + 2) * (1 + i) ≤ n := by
    intro i hi
    have h := hfitc i hi
    calc 2 ^ (t + 2) * (1 + i) = 2 ^ (t + 1) * (2 * (1 + i)) := by rw [hpow]; ring
      _ ≤ 2 ^ (t + 1) * (2 * (1 + i) + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n := h
  rw [ccxLevel_at (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
      (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) (by omega) f ((n / 2 ^ (t + 1) + 1) / 2 - 1)
      (fun i _ j _ => by
        intro he
        have e1 : qz + 2 ^ (t + 2) + 2 ^ (t + 2) * i = qz + 2 ^ (t + 1) * (2 * (1 + i)) := by
          rw [hpow]; ring
        have e2 : qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * j
            = qz + 2 ^ (t + 1) * (2 * (1 + j) + 1) := by rw [hpow]; ring
        rw [e1, e2] at he
        have := Nat.eq_of_mul_eq_mul_left hpos
          (by omega : 2 ^ (t + 1) * (2 * (1 + i)) = 2 ^ (t + 1) * (2 * (1 + j) + 1))
        omega)
      (fun i hi j hj => by
        rw [show qx + pBase n t + 2 + 2 * i = qx + pBase n t + (2 * (1 + i)) from by ring,
          show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * j
              = qz + 2 ^ (t + 1) * (2 * (1 + j) + 1) from by rw [hpow]; ring]
        exact hqxz (2 * (1 + i)) (hcell i hi) (2 ^ (t + 1) * (2 * (1 + j) + 1)) (hfitc j hj))
      k hk,
    show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k = qz + 2 ^ (t + 1) * (2 * (1 + k) + 1) from by
      rw [hpow]; ring,
    show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k = qz + 2 ^ (t + 2) * (1 + k) from by ring,
    show qx + pBase n t + 2 + 2 * k = qx + pBase n t + (2 * (1 + k)) from by ring,
    hztgt (1 + k) (by omega) (hfitc k hk),
    hzdone (1 + k) (by omega) (hfitEven k hk),
    hxblk (2 * (1 + k)) (by omega) (hcell k hk),
    show (2 : Nat) ^ (t + 1) * (2 * (1 + k)) = 2 ^ (t + 1 + 1) * (1 + k) from by
      rw [pow_succ]; ring,
    Bool.and_comm]
  exact gSpan_C_step p g (t + 1) (1 + k)

/-! ## §14 THE ν-BRIDGE — what the G rounds leave at a wire of valuation EXACTLY `e`

**§11 IS NOT ENOUGH FOR §13, AND THIS IS THE GAP.**  §11 says: after `m` levels, every multiple
of `2^m` holds its width-`2^m` generate.  A C level at `s = e` reads the wire `qz + 2^e u` with `u`
ODD — whose valuation is exactly `e` — and asks what it holds after ALL `lg` G levels, not after
`e` of them.

THE ANSWER IS THAT NOTHING ABOVE LEVEL `e` TOUCHES IT.  G level `t` writes only multiples of
`2^(t+1)`, and an odd multiple of `2^e` is not one of those once `t ≥ e`.  So the value is still
what §11 established at `m = e`, and this section is that argument. -/

/-! ## §15 THE C ROUNDS, LOWERED — the FIRST DESCENDING loop in this file

`qclaCRounds` is `for lg > s ≥ 0`, which elaborates through `unrollDown`, NOT `unrollAsc`.  The
tree it builds is `downGate`, whose recursion changes the **SEED** rather than the tail
(`Rail` §12b: *"a THIRD distinct induction … `Elab.lean` says outright that the descending shape
has no seed-independent peel rule"*).  So §6/§10 are not the template here, and the seed has to be
generalised — `toBaseCom_downFrom_gate` already does that, which is why this section is short.

The binder carries NO `lo` offset: `forRangeDown` binds `("s", k)` directly, where the ascending
loops bind `("s", lo + k)`.  Cell `k` is therefore level `s = k` exactly, and `cLevelGate`'s arms
are indexed `0` and `t + 1` to match the artifact's own `if s = 0`. -/

noncomputable def cLevelGate (n qb st qz qx : Nat) : Nat → Gate
  | 0     => ccxLevel (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2 ((n + 1) / 2 - 1)
  | t + 1 => ccxLevel (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
               (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) ((n / 2 ^ (t + 1) + 1) / 2 - 1)

theorem qclaCRounds_lower (dim n lg qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 6) env
        (Circ.call "qclaCRounds"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (downGate (cLevelGate n qb st qz qx) Gate.I lg)) := by
  have hcell : ∀ k, (elabAt cxGadgets [] (F + 4)
      (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
        :: ("qx", qx) :: env)
      (qcCallCLevel n qb st qz qx k)).toBaseCom [] dim venv 0
      = some (gateCom dim (cLevelGate n qb st qz qx k)) := by
    intro k
    cases k with
    | zero => rw [qclaCLevel_lower_zero dim n qb st qz qx F _ venv]; rfl
    | succ t => rw [qclaCLevel_lower_up dim n qb st qz qx t F _ venv]; rfl
  have hel : elabAt cxGadgets [] (F + 6) env
      (Circ.call "qclaCRounds"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollDown (fun k =>
          elabAt cxGadgets [] (F + 4)
            (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
              :: ("qx", qx) :: env)
            (qcCallCLevel n qb st qz qx k))
          lg := rfl
  rw [hel]
  exact toBaseCom_downFrom_gate [] venv 0 _ (cLevelGate n qb st qz qx) hcell lg
    Circ.skip Gate.I rfl

/-- the descending tree, peeled at the OUTSIDE: level `0` runs LAST.  This is the recursion the
C-rounds induction will run on — `downGate_succ_outer` shifts the FAMILY, not the trip count, so
the invariant has to be stated over an arbitrary starting level. -/
theorem applyNat_cRun_succ (n qb st qz qx : Nat) (f : BasisFn) (s d : Nat) :
    Gate.applyNat (downGate (fun k => cLevelGate n qb st qz qx (k + s)) Gate.I (d + 1)) f
      = Gate.applyNat (cLevelGate n qb st qz qx s)
          (Gate.applyNat (downGate (fun k => cLevelGate n qb st qz qx (k + (s + 1))) Gate.I d) f)
      := by
  have hfam : (fun k => cLevelGate n qb st qz qx (k + 1 + s))
      = (fun k => cLevelGate n qb st qz qx (k + (s + 1))) := by
    funext k
    rw [show k + 1 + s = k + (s + 1) from by omega]
  rw [downGate_succ_outer (fun k => cLevelGate n qb st qz qx (k + s)) d Gate.I]
  show Gate.applyNat (cLevelGate n qb st qz qx (0 + s)) _ = _
  rw [Nat.zero_add, hfam]

/-! ## §16 WHAT THE C ROUNDS COMPUTE

THE INVARIANT: after the levels `s+d−1 … s` have run, EVERY MULTIPLE OF `2^s` holds `cPG`.

Three cases at the step, and only one of them is the circuit doing work:
  - `u` EVEN — the wire is a multiple of `2^(s+1)`, level `s` never targets it, and the IH has it;
  - `u = 1` — never targeted either (the loop starts at `r = 1`), and it is ALREADY `cPG` because
    the G rounds left `gSpan p g (2^s − 2^s) (2^s) = gSpan p g 0 (2^s)` there;
  - `u = 2r+1`, `r ≥ 1` — level `s`'s own cell, which is §13.

THE `u = 1` CASE IS WHY `qclaCLevel` CAN START ITS LOOP AT `r = 1`: the tree's leftmost wire at
every level is already finished the moment the G rounds end.  A reader who assumed the loop was
`0`-based would be looking for a gate that does not exist. -/

/-- one C level touches only the ODD multiples of `2^e` strictly above `2^e` itself.

THE `≤ n` CLAUSE IS CARRIED, not dropped: the transports below need it (`hqbz`/`hqxz` are stated
for wire indices inside the register), and it is available because a cell's index is bounded by the
level's own trip count. -/
theorem cLevelGate_off (n qb st qz qx e : Nat) (f : BasisFn) (w : Nat)
    (hw : ∀ r, 1 ≤ r → 2 ^ e * (2 * r + 1) ≤ n → w ≠ qz + 2 ^ e * (2 * r + 1)) :
    Gate.applyNat (cLevelGate n qb st qz qx e) f w = f w := by
  have hfitcell : ∀ (E k : Nat), k < (n / 2 ^ E + 1) / 2 - 1 →
      2 ^ E * (2 * (1 + k) + 1) ≤ n := by
    intro E k hk
    have h1 : 2 * (1 + k) + 1 ≤ n / 2 ^ E := by
      generalize hA : n / 2 ^ E = A at hk ⊢
      omega
    have h2 : 2 ^ E * (2 * (1 + k) + 1) ≤ 2 ^ E * (n / 2 ^ E) := Nat.mul_le_mul_left _ h1
    have h3 : 2 ^ E * (n / 2 ^ E) ≤ n := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ E)
    omega
  cases e with
  | zero =>
      refine ccxLevel_off _ _ _ _ _ _ f w _ (fun k hk => ?_)
      rw [show qz + 3 + 2 * k = qz + 2 ^ 0 * (2 * (1 + k) + 1) from by norm_num; ring]
      exact hw (1 + k) (by omega) (hfitcell 0 k (by simpa using hk))
  | succ t =>
      refine ccxLevel_off _ _ _ _ _ _ f w _ (fun k hk => ?_)
      rw [show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k
          = qz + 2 ^ (t + 1) * (2 * (1 + k) + 1) from by
        rw [show (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 from by ring]; ring]
      exact hw (1 + k) (by omega) (hfitcell (t + 1) k hk)

theorem cRun_off (n qb st qz qx : Nat) (f : BasisFn) (w : Nat) :
    ∀ d s, (∀ e, s ≤ e → e < s + d → ∀ r, 1 ≤ r → 2 ^ e * (2 * r + 1) ≤ n →
              w ≠ qz + 2 ^ e * (2 * r + 1)) →
      Gate.applyNat (downGate (fun k => cLevelGate n qb st qz qx (k + s)) Gate.I d) f w
        = f w := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ D ih =>
      intro s hw
      rw [applyNat_cRun_succ n qb st qz qx f s D,
        cLevelGate_off n qb st qz qx s _ w
          (fun r hr hfit => hw s (by omega) (by omega) r hr hfit),
        ih (s + 1) (fun e h1 h2 r hr hfit => hw e (by omega) (by omega) r hr hfit)]

end FormalRV.Audit.CainXu2026.SemanticProof
