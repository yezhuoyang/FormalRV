import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCarry
import FormalRV.QParamSpec.GateLocality

/-!
# Window of the QCLA carry tree: per-level locality

This module proves that each level gate of the Cain–Xu carry-lookahead tree touches only its bands:
`pLevelGate_gIn`, `gLevelGate_gIn` and `cLevelGate_gIn` are the `gIn` twins of the `*_wellTyped` lemmas of
`QclaCarry`, the same walk with an arbitrary predicate in place of `· < dim` and the same band-fit
hypotheses `hbf`/`hzf`/`hxf`. `WindowLocal.ofGIn` (`GateLocality`) turns any `gIn` into both halves of
`WindowLocal`. The whole-tree, composite and `qclaInPlace` windows and the anti-vacuity check (§1, §3-§4)
are not proved in this module.

## Why the window matters

`qclaComputeInv` is `qclaCarryInv ⨾ qclaInitP ⨾ qclaInitG`, and its `assumes` names a fourth band, `qa`,
that `qclaCarryInv`'s own row never mentions. Reading the caller's state through the callee's row
(`CellStep.ofRow`) needs that band to ride, and the chain rule's locality hypothesis says exactly that the
carry tree neither reads nor writes it. `carryGate_off` is only the frame half of this, at a hand-rolled
index condition, and cannot serve as that hypothesis.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Arithmetic
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParamSpec.CallFrame

/-! ## §1  THE THREE BANDS AS A WINDOW

`qcWin n qb st qz qx` is the union of the carry tree's three bands, written per wire because they
are three STRIDED/CONTIGUOUS ranges at unrelated bases and not one interval.  The `qz` band runs
to `n` INCLUSIVE (it is `n+1` wires wide: the carry word has a top bit); the other two are strict.
That off-by-one is the artifact's, and `qcEnc`/`qcZBand` both carry it. -/

/-! ## §2  ONE LEVEL AT A TIME — the `gIn` twin of each `*_wellTyped` -/

/-- the P level touches `qb` (its controls, at level 0) and `qx` (everything else). -/
theorem pLevelGate_gIn (P : Nat → Prop) (n qb st qx m : Nat)
    (hbf : ∀ i, i < n → P (qb + st * i)) (hxf : ∀ w, w < n → P (qx + w)) :
    gIn P (pLevelGate n qb st qx m) := by
  cases m with
  | zero =>
      show gIn P (ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
        (qx + pBase n 0 + 1) 1 (n / 2 ^ 1 - 1))
      rw [pBase_zero, show n / 2 ^ 1 - 1 = n / 2 - 1 from by norm_num]
      refine gIn_ccxLevel P _ _ _ _ _ _ _ (fun k hk => ?_)
      have h2 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      have hk2 : 2 * (1 + k) + 1 < n := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring]
        exact hbf _ (by omega)
      · rw [show qb + 3 * st + 2 * st * k = qb + st * (2 * (1 + k) + 1) from by ring]
        exact hbf _ (by omega)
      · rw [show qx + 0 + 1 + 1 * k = qx + (1 + k) from by ring]; exact hxf _ (by omega)
  | succ t =>
      show gIn P (ccxLevel (qx + pBase n t + 2) 2 (qx + pBase n t + 3) 2
        (qx + pBase n (t + 1) + 1) 1 (n / 2 ^ (t + 2) - 1))
      refine gIn_ccxLevel P _ _ _ _ _ _ _ (fun k hk => ?_)
      have hbridge : n / 2 ^ (t + 1 + 1) = n / 2 ^ (t + 2) := rfl
      have hhalf2 : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
        rw [show (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 from by ring, Nat.div_div_eq_div_mul]
      have hc : 2 * (1 + k) + 1 < n / 2 ^ (t + 1) := by
        generalize hA : n / 2 ^ (t + 1) = A at hhalf2 ⊢
        omega
      have hb1 : pBase n t + (2 * (1 + k)) < n := pBlock_lt_n n t _ (by omega)
      have hb2 : pBase n t + (2 * (1 + k) + 1) < n := pBlock_lt_n n t _ hc
      have hb3 : pBase n (t + 1) + (1 + k) < n :=
        pBlock_lt_n n (t + 1) _ (by rw [hbridge]; omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [show qx + pBase n t + 2 + 2 * k = qx + (pBase n t + 2 * (1 + k)) from by ring]
        exact hxf _ hb1
      · rw [show qx + pBase n t + 3 + 2 * k
            = qx + (pBase n t + (2 * (1 + k) + 1)) from by ring]
        exact hxf _ hb2
      · rw [show qx + pBase n (t + 1) + 1 + 1 * k
            = qx + (pBase n (t + 1) + (1 + k)) from by ring]
        exact hxf _ hb3

/-- the G level touches `qz` (controls and targets), `qb` (level 0's second control) and `qx`. -/
theorem gLevelGate_gIn (P : Nat → Prop) (n qb st qz qx m : Nat)
    (hbf : ∀ i, i < n → P (qb + st * i)) (hzf : ∀ j, j ≤ n → P (qz + j))
    (hxf : ∀ w, w < n → P (qx + w)) :
    gIn P (gLevelGate n qb st qz qx m) := by
  cases m with
  | zero =>
      show gIn P (ccxLevel (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (n / 2))
      refine gIn_ccxLevel P _ _ _ _ _ _ _ (fun k hk => ?_)
      have h2 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      have hk2 : 2 * k + 2 ≤ n := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [show qz + 1 + 2 * k = qz + (2 * k + 1) from by ring]; exact hzf _ (by omega)
      · rw [show qb + st + 2 * st * k = qb + st * (2 * k + 1) from by ring]
        exact hbf _ (by omega)
      · rw [show qz + 2 + 2 * k = qz + (2 * k + 2) from by ring]; exact hzf _ (by omega)
  | succ t =>
      show gIn P (ccxLevel (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
        (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (n / 2 ^ (t + 2)))
      refine gIn_ccxLevel P _ _ _ _ _ _ _ (fun k hk => ?_)
      have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
      have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
      have hhalf2 : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
        rw [hpow, Nat.div_div_eq_div_mul]
      have hfit : 2 ^ (t + 2) * (k + 1) ≤ n := qz_target_fits n (t + 1) k hk
      have hodd : 2 ^ (t + 1) * (2 * k + 1) ≤ n := by
        have h1 : 2 ^ (t + 1) * (2 * k + 1) ≤ 2 ^ (t + 1) * (2 * (k + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : (2 : Nat) ^ (t + 1) * (2 * (k + 1)) = 2 ^ (t + 2) * (k + 1) := by
          rw [hpow]; ring
        omega
      have hxfit : pBase n t + (2 * k + 1) < n := by
        refine pBlock_lt_n n t _ ?_
        generalize hA : n / 2 ^ (t + 1) = A at hhalf2 ⊢
        omega
      refine ⟨?_, ?_, ?_⟩
      · rw [show qz + 2 ^ (t + 1) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 1) * (2 * k + 1) from by rw [hpow]; ring]
        exact hzf _ hodd
      · rw [show qx + pBase n t + 1 + 2 * k = qx + (pBase n t + (2 * k + 1)) from by ring]
        exact hxf _ hxfit
      · rw [show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 2) * (k + 1) from by ring]
        exact hzf _ hfit

/-- the C level touches `qz`, `qb` (level 0's second control) and `qx`. -/
theorem cLevelGate_gIn (P : Nat → Prop) (n qb st qz qx m : Nat)
    (hbf : ∀ i, i < n → P (qb + st * i)) (hzf : ∀ j, j ≤ n → P (qz + j))
    (hxf : ∀ w, w < n → P (qx + w)) :
    gIn P (cLevelGate n qb st qz qx m) := by
  have hdml : ∀ e, 2 ^ e * (n / 2 ^ e) ≤ n := by
    intro e; rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ e)
  cases m with
  | zero =>
      show gIn P (ccxLevel (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2 ((n + 1) / 2 - 1))
      refine gIn_ccxLevel P _ _ _ _ _ _ _ (fun k hk => ?_)
      have hk2 : 2 * (1 + k) + 1 ≤ n := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [show qz + 2 + 2 * k = qz + (2 * (1 + k)) from by ring]; exact hzf _ (by omega)
      · rw [show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring]
        exact hbf _ (by omega)
      · rw [show qz + 3 + 2 * k = qz + (2 * (1 + k) + 1) from by ring]; exact hzf _ (by omega)
  | succ t =>
      show gIn P (ccxLevel (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
        (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) ((n / 2 ^ (t + 1) + 1) / 2 - 1))
      refine gIn_ccxLevel P _ _ _ _ _ _ _ (fun k hk => ?_)
      have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
      have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
      have hcell : 2 * (1 + k) + 1 ≤ n / 2 ^ (t + 1) := by
        generalize hA : n / 2 ^ (t + 1) = A at hk ⊢
        omega
      have hodd : 2 ^ (t + 1) * (2 * (1 + k) + 1) ≤ n := by
        have h1 : 2 ^ (t + 1) * (2 * (1 + k) + 1) ≤ 2 ^ (t + 1) * (n / 2 ^ (t + 1)) :=
          Nat.mul_le_mul_left _ hcell
        have h2 := hdml (t + 1)
        omega
      have heven : 2 ^ (t + 2) * (1 + k) ≤ n := by
        have h1 : 2 ^ (t + 1) * (2 * (1 + k)) ≤ 2 ^ (t + 1) * (2 * (1 + k) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : (2 : Nat) ^ (t + 2) * (1 + k) = 2 ^ (t + 1) * (2 * (1 + k)) := by
          rw [hpow]; ring
        omega
      have hxfit : pBase n t + (2 * (1 + k)) < n := pBlock_lt_n n t _ (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 2) * (1 + k) from by ring]
        exact hzf _ heven
      · rw [show qx + pBase n t + 2 + 2 * k = qx + (pBase n t + 2 * (1 + k)) from by ring]
        exact hxf _ hxfit
      · rw [show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 1) * (2 * (1 + k) + 1) from by rw [hpow]; ring]
        exact hzf _ hodd

/-! ## §3  THE WHOLE TREE — four families, one `∧`-tuple each way -/

/-! ## §3b  THE COMPOSITES — `qclaCompute` / `qclaComputeInv` add the `qa` band to the window

`computeGate` / `computeInvGate` are `carry ⨾ cxLevel ⨾ ccxLevel`, and the two `Level` stages read
`qa`.  So their window is `qcWin` PLUS the `qa` band — which is what `qclaInPlace` (CX-2) needs in
order to let its own extra wires ride. -/

/-! ## §3c  `qclaInPlace` — eight stages, the same four bands

Every stage is a level family or a composite already covered above, and every one of them runs at
width `n` or `n − 1`, so the window is again `cmpWin`.  This is what CX-3 (`qclaPieceAddC`) needs:
there the callee's four bands EXACTLY cover the caller's three, so the window is everything the
caller names and nothing rides — but `hloc` is still required, and this is it. -/

/-! ## §4  ANTI-VACUITY — the window is not everything

If `qcWin` were `True` the locality lemma would say nothing.  It is not: with `n = 2`, `qb = 0`,
`st = 1`, `qz = 10`, `qx = 20` the wire `5` is in no band. -/

#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.pLevelGate_gIn
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.gLevelGate_gIn
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.cLevelGate_gIn

end FormalRV.Audit.CainXu2026.SemanticProof
