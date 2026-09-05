/-
  FormalRV.Audit.CainXu2026.Semantic.QclaLocality —
  ★★★★★★ **THE CARRY TREE'S WINDOW: `qclaCarry` / `qclaCarryInv` TOUCH ONLY `qb ∪ qz ∪ qx`.**

  ── WHY THIS FILE EXISTS ─────────────────────────────────────────────────────
  `qclaComputeInv` is `qclaCarryInv ⨾ qclaInitP ⨾ qclaInitG`, and its `assumes` names a FOURTH
  band — `qa` — that `qclaCarryInv`'s own row never mentions.  To read the caller's state through
  the callee's row (`CellStep.ofRow`) the `qa` band must RIDE: the chain rule's `hloc` is exactly
  the statement that the carry tree neither reads nor writes it.

  ── WHAT IS NEW, AND WHAT IS NOT ─────────────────────────────────────────────
  ⚠ NOT the index arithmetic.  Every bound below is the SAME bound `*_wellTyped` (§25 of
  `QclaCarry`) already established — `pBlock_lt_n`, `qz_target_fits`, the `2^(t+2) = 2^(t+1)·2`
  bridge.  `Gate.WellTyped dim g` says every wire is `< dim`; `gIn P g` says every wire satisfies
  `P`.  The proofs are the same walk with `P` in place of `· < dim`, minus the distinctness
  bullets, which is why each lemma here takes exactly the three "band-fits" hypotheses
  `hbf`/`hzf`/`hxf` its `_wellTyped` twin takes.

  ★ WHAT IS NEW is that the walk is now available at an ARBITRARY predicate, which is what a
  window is.  `WindowLocal.ofGIn` (`QParamSpec/GateLocality.lean` §1) turns any `gIn` into BOTH
  halves of `WindowLocal` — the congruence half and the frame half — in one step, so the whole of
  the carry tree's locality is `carryInvGate_gIn` plus that one general lemma.

  ⚠ `carryGate_off` (§25) is the FRAME half only, and at a hand-rolled index condition; it cannot
  serve as `hloc`.  Nothing here replaces it — §25's cancellation proof still uses it.

  Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.CainXu2026.Semantic.QclaLocality`

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.QclaCarry
import FormalRV.QParamSpec.GateLocality

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParamSpec.CallFrame

/-! ## §1  THE THREE BANDS AS A WINDOW

`qcWin n qb st qz qx` is the union of the carry tree's three bands, written per wire because they
are three STRIDED/CONTIGUOUS ranges at unrelated bases and not one interval.  ⚠ The `qz` band runs
to `n` INCLUSIVE (it is `n+1` wires wide: the carry word has a top bit); the other two are strict.
That off-by-one is the artifact's, and `qcEnc`/`qcZBand` both carry it. -/

/-- the wires `qclaCarry` / `qclaCarryInv` are allowed to touch. -/
def qcWin (n qb st qz qx : Nat) (q : Nat) : Prop :=
  (∃ i, i < n ∧ q = qb + st * i) ∨ (∃ j, j ≤ n ∧ q = qz + j) ∨ (∃ w, w < n ∧ q = qx + w)

theorem qcWin_qb (n qb st qz qx i : Nat) (hi : i < n) : qcWin n qb st qz qx (qb + st * i) :=
  Or.inl ⟨i, hi, rfl⟩

theorem qcWin_qz (n qb st qz qx j : Nat) (hj : j ≤ n) : qcWin n qb st qz qx (qz + j) :=
  Or.inr (Or.inl ⟨j, hj, rfl⟩)

theorem qcWin_qx (n qb st qz qx w : Nat) (hw : w < n) : qcWin n qb st qz qx (qx + w) :=
  Or.inr (Or.inr ⟨w, hw, rfl⟩)

/-! ## §2  ONE LEVEL AT A TIME — the `gIn` twin of each `*_wellTyped` -/

/-- ★ the P level touches `qb` (its controls, at level 0) and `qx` (everything else). -/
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

/-- ★ the G level touches `qz` (controls and targets), `qb` (level 0's second control) and `qx`. -/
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

/-- ★ the C level touches `qz`, `qb` (level 0's second control) and `qx`. -/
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

/-- the inverse families are the forward ones re-indexed by one, with `Gate.I` at zero. -/
theorem pInvLevelGate_gIn (P : Nat → Prop) (n qb st qx m : Nat)
    (hbf : ∀ i, i < n → P (qb + st * i)) (hxf : ∀ w, w < n → P (qx + w)) :
    gIn P (pInvLevelGate n qb st qx m) := by
  cases m with
  | zero => trivial
  | succ k => exact pLevelGate_gIn P n qb st qx k hbf hxf

theorem gInvLevelGate_gIn (P : Nat → Prop) (n qb st qz qx m : Nat)
    (hbf : ∀ i, i < n → P (qb + st * i)) (hzf : ∀ j, j ≤ n → P (qz + j))
    (hxf : ∀ w, w < n → P (qx + w)) :
    gIn P (gInvLevelGate n qb st qz qx m) := by
  cases m with
  | zero => trivial
  | succ k => exact gLevelGate_gIn P n qb st qz qx k hbf hzf hxf

/-! ## §3  ★★★★★★ THE WHOLE TREE — four families, one `∧`-tuple each way -/

theorem carryGate_gIn (P : Nat → Prop) (n lg qb st qz qx : Nat)
    (hbf : ∀ i, i < n → P (qb + st * i)) (hzf : ∀ j, j ≤ n → P (qz + j))
    (hxf : ∀ w, w < n → P (qx + w)) :
    gIn P (carryGate n lg qb st qz qx) :=
  ⟨gIn_ascGate P _ _ (fun k _ => pLevelGate_gIn P n qb st qx k hbf hxf),
   gIn_ascGate P _ _ (fun k _ => gLevelGate_gIn P n qb st qz qx k hbf hzf hxf),
   gIn_downGate P _ _ Gate.I trivial (fun k _ => cLevelGate_gIn P n qb st qz qx k hbf hzf hxf),
   gIn_downGate P _ _ Gate.I trivial (fun k _ => pInvLevelGate_gIn P n qb st qx k hbf hxf)⟩

/-- ★★★★★★ **THE CARRY UNCOMPUTE TOUCHES NOTHING OUTSIDE `qb ∪ qz ∪ qx`** — which is exactly
    what lets `qclaComputeInv`'s `qa` band ride across it. -/
theorem carryInvGate_gIn (P : Nat → Prop) (n lg qb st qz qx : Nat)
    (hbf : ∀ i, i < n → P (qb + st * i)) (hzf : ∀ j, j ≤ n → P (qz + j))
    (hxf : ∀ w, w < n → P (qx + w)) :
    gIn P (carryInvGate n lg qb st qz qx) :=
  ⟨gIn_ascGate P _ _ (fun k _ => pLevelGate_gIn P n qb st qx k hbf hxf),
   gIn_ascGate P _ _ (fun k _ => cLevelGate_gIn P n qb st qz qx k hbf hzf hxf),
   gIn_downGate P _ _ Gate.I trivial (fun k _ => gInvLevelGate_gIn P n qb st qz qx k hbf hzf hxf),
   gIn_downGate P _ _ Gate.I trivial (fun k _ => pInvLevelGate_gIn P n qb st qx k hbf hxf)⟩

/-- ★★★★★ …and therefore it is `WindowLocal` at that window: BOTH halves, from one `gIn`. -/
theorem carryInvGate_local (n lg qb st qz qx : Nat) :
    WindowLocal (qcWin n qb st qz qx) (Gate.applyNat (carryInvGate n lg qb st qz qx)) :=
  WindowLocal.ofGIn _ _
    (carryInvGate_gIn (qcWin n qb st qz qx) n lg qb st qz qx
      (fun i hi => qcWin_qb n qb st qz qx i hi)
      (fun j hj => qcWin_qz n qb st qz qx j hj)
      (fun w hw => qcWin_qx n qb st qz qx w hw))

theorem carryGate_local (n lg qb st qz qx : Nat) :
    WindowLocal (qcWin n qb st qz qx) (Gate.applyNat (carryGate n lg qb st qz qx)) :=
  WindowLocal.ofGIn _ _
    (carryGate_gIn (qcWin n qb st qz qx) n lg qb st qz qx
      (fun i hi => qcWin_qb n qb st qz qx i hi)
      (fun j hj => qcWin_qz n qb st qz qx j hj)
      (fun w hw => qcWin_qx n qb st qz qx w hw))

/-! ## §3b  THE COMPOSITES — `qclaCompute` / `qclaComputeInv` add the `qa` band to the window

`computeGate` / `computeInvGate` are `carry ⨾ cxLevel ⨾ ccxLevel`, and the two `Level` stages read
`qa`.  So their window is `qcWin` PLUS the `qa` band — which is what `qclaInPlace` (CX-2) needs in
order to let its own extra wires ride. -/

/-- the wires `qclaCompute` / `qclaComputeInv` are allowed to touch: all four bands. -/
def cmpWin (n qa qb st qz qx : Nat) (q : Nat) : Prop :=
  (∃ i, i < n ∧ q = qa + st * i) ∨ qcWin n qb st qz qx q

theorem cmpWin_qa (n qa qb st qz qx i : Nat) (hi : i < n) :
    cmpWin n qa qb st qz qx (qa + st * i) := Or.inl ⟨i, hi, rfl⟩

theorem cmpWin_qb (n qa qb st qz qx i : Nat) (hi : i < n) :
    cmpWin n qa qb st qz qx (qb + st * i) := Or.inr (qcWin_qb n qb st qz qx i hi)

theorem cmpWin_qz (n qa qb st qz qx j : Nat) (hj : j ≤ n) :
    cmpWin n qa qb st qz qx (qz + j) := Or.inr (qcWin_qz n qb st qz qx j hj)

theorem cmpWin_qx (n qa qb st qz qx w : Nat) (hw : w < n) :
    cmpWin n qa qb st qz qx (qx + w) := Or.inr (qcWin_qx n qb st qz qx w hw)

/-- ★ the two `Level` stages sit at base `+st` and width `n-1`: index `k` there is index `k+1`
    here.  ⚠ `omega` cannot do this (a product of two variables) — it is `ring`. -/
theorem cmp_shift_pair (P : Nat → Prop) (n qa qb st : Nat)
    (haf : ∀ i, i < n → P (qa + st * i)) (hbf : ∀ i, i < n → P (qb + st * i)) :
    ∀ k, k < n - 1 → P (qa + st + st * k) ∧ P (qb + st + st * k) := by
  intro k hk
  rw [show qa + st + st * k = qa + st * (k + 1) from by ring,
    show qb + st + st * k = qb + st * (k + 1) from by ring]
  exact ⟨haf _ (by omega), hbf _ (by omega)⟩

/-- ★ …and the `ccxLevel` stage writes `q[qz+1, qz+n+1)`. -/
theorem cmp_shift_z (P : Nat → Prop) (n qz : Nat) (hzf : ∀ j, j ≤ n → P (qz + j)) :
    ∀ k, k < n → P (qz + 1 + 1 * k) := by
  intro k hk
  rw [show qz + 1 + 1 * k = qz + (k + 1) from by omega]
  exact hzf _ (by omega)

theorem computeInvGate_gIn (P : Nat → Prop) (n lg qa qb st qz qx : Nat)
    (haf : ∀ i, i < n → P (qa + st * i)) (hbf : ∀ i, i < n → P (qb + st * i))
    (hzf : ∀ j, j ≤ n → P (qz + j)) (hxf : ∀ w, w < n → P (qx + w)) :
    gIn P (computeInvGate n lg qa qb st qz qx) :=
  ⟨carryInvGate_gIn P n lg qb st qz qx hbf hzf hxf,
   gIn_cxLevel P (qa + st) st (qb + st) st (n - 1) (cmp_shift_pair P n qa qb st haf hbf),
   gIn_ccxLevel P qa st qb st (qz + 1) 1 n
     (fun k hk => ⟨haf k hk, hbf k hk, cmp_shift_z P n qz hzf k hk⟩)⟩

theorem computeGate_gIn (P : Nat → Prop) (n lg qa qb st qz qx : Nat)
    (haf : ∀ i, i < n → P (qa + st * i)) (hbf : ∀ i, i < n → P (qb + st * i))
    (hzf : ∀ j, j ≤ n → P (qz + j)) (hxf : ∀ w, w < n → P (qx + w)) :
    gIn P (computeGate n lg qa qb st qz qx) :=
  ⟨gIn_ccxLevel P qa st qb st (qz + 1) 1 n
     (fun k hk => ⟨haf k hk, hbf k hk, cmp_shift_z P n qz hzf k hk⟩),
   gIn_cxLevel P (qa + st) st (qb + st) st (n - 1) (cmp_shift_pair P n qa qb st haf hbf),
   carryGate_gIn P n lg qb st qz qx hbf hzf hxf⟩

theorem computeInvGate_local (n lg qa qb st qz qx : Nat) :
    WindowLocal (cmpWin n qa qb st qz qx)
      (Gate.applyNat (computeInvGate n lg qa qb st qz qx)) :=
  WindowLocal.ofGIn _ _
    (computeInvGate_gIn (cmpWin n qa qb st qz qx) n lg qa qb st qz qx
      (fun i hi => cmpWin_qa n qa qb st qz qx i hi)
      (fun i hi => cmpWin_qb n qa qb st qz qx i hi)
      (fun j hj => cmpWin_qz n qa qb st qz qx j hj)
      (fun w hw => cmpWin_qx n qa qb st qz qx w hw))

theorem computeGate_local (n lg qa qb st qz qx : Nat) :
    WindowLocal (cmpWin n qa qb st qz qx) (Gate.applyNat (computeGate n lg qa qb st qz qx)) :=
  WindowLocal.ofGIn _ _
    (computeGate_gIn (cmpWin n qa qb st qz qx) n lg qa qb st qz qx
      (fun i hi => cmpWin_qa n qa qb st qz qx i hi)
      (fun i hi => cmpWin_qb n qa qb st qz qx i hi)
      (fun j hj => cmpWin_qz n qa qb st qz qx j hj)
      (fun w hw => cmpWin_qx n qa qb st qz qx w hw))

/-! ## §3c  `qclaInPlace` — eight stages, the same four bands

Every stage is a level family or a composite already covered above, and every one of them runs at
width `n` or `n − 1`, so the window is again `cmpWin`.  ⚠ This is what CX-3 (`qclaPieceAddC`) needs:
there the callee's four bands EXACTLY cover the caller's three, so the window is everything the
caller names and nothing rides — but `hloc` is still required, and this is it. -/

theorem inPlaceGate_gIn (P : Nat → Prop) (n lg qa qb st qz qx : Nat)
    (haf : ∀ i, i < n → P (qa + st * i)) (hbf : ∀ i, i < n → P (qb + st * i))
    (hzf : ∀ j, j ≤ n → P (qz + j)) (hxf : ∀ w, w < n → P (qx + w)) :
    gIn P (inPlaceGate n lg qa qb st qz qx) := by
  have haf' : ∀ i, i < n - 1 → P (qa + st * i) := fun i hi => haf i (by omega)
  have hbf' : ∀ i, i < n - 1 → P (qb + st * i) := fun i hi => hbf i (by omega)
  have hzf' : ∀ j, j ≤ n - 1 → P (qz + j) := fun j hj => hzf j (by omega)
  have hxf' : ∀ w, w < n - 1 → P (qx + w) := fun w hw => hxf w (by omega)
  have hshift := cmp_shift_pair P n qa qb st haf hbf
  exact ⟨gIn_ccxLevel P qa st qb st (qz + 1) 1 (n - 1)
      (fun k hk => ⟨haf' k hk, hbf' k hk, cmp_shift_z P n qz hzf k (by omega)⟩),
    gIn_cxLevel P qa st qb st n (fun k hk => ⟨haf k hk, hbf k hk⟩),
    carryGate_gIn P (n - 1) (lgIn n lg) qb st qz qx hbf' hzf' hxf',
    gIn_cxLevel P (qz + 1) 1 (qb + st) st (n - 1)
      (fun k hk => ⟨cmp_shift_z P n qz hzf k (by omega), (hshift k hk).2⟩),
    gIn_xLevel P qb st (n - 1) (fun k hk => hbf' k hk),
    gIn_cxLevel P (qa + st) st (qb + st) st (n - 2)
      (fun k hk => ⟨(hshift k (by omega)).1, (hshift k (by omega)).2⟩),
    computeInvGate_gIn P (n - 1) (lgIn n lg) qa qb st qz qx haf' hbf' hzf' hxf',
    gIn_xLevel P qb st (n - 1) (fun k hk => hbf' k hk)⟩

theorem inPlaceGate_local (n lg qa qb st qz qx : Nat) :
    WindowLocal (cmpWin n qa qb st qz qx) (Gate.applyNat (inPlaceGate n lg qa qb st qz qx)) :=
  WindowLocal.ofGIn _ _
    (inPlaceGate_gIn (cmpWin n qa qb st qz qx) n lg qa qb st qz qx
      (fun i hi => cmpWin_qa n qa qb st qz qx i hi)
      (fun i hi => cmpWin_qb n qa qb st qz qx i hi)
      (fun j hj => cmpWin_qz n qa qb st qz qx j hj)
      (fun w hw => cmpWin_qx n qa qb st qz qx w hw))

/-! ## §4  ⚠ ANTI-VACUITY — the window is not everything

If `qcWin` were `True` the locality lemma would say nothing.  It is not: with `n = 2`, `qb = 0`,
`st = 1`, `qz = 10`, `qx = 20` the wire `5` is in no band. -/

theorem qcWin_is_refutable : ¬ qcWin 2 0 1 10 20 5 := by
  rintro (⟨i, hi, he⟩ | ⟨j, hj, he⟩ | ⟨w, hw, he⟩) <;> omega

theorem qcWin_is_satisfiable : qcWin 2 0 1 10 20 11 := qcWin_qz 2 0 1 10 20 1 (by omega)

#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.pLevelGate_gIn
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.gLevelGate_gIn
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.cLevelGate_gIn
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.pInvLevelGate_gIn
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.gInvLevelGate_gIn
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.carryGate_gIn
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.carryInvGate_gIn
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.carryInvGate_local
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.carryGate_local
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.cmp_shift_pair
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.cmp_shift_z
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.computeInvGate_gIn
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.computeGate_gIn
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.computeInvGate_local
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.computeGate_local
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_gIn
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_local
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.qcWin_is_refutable

end FormalRV.Audit.CainXu2026.SemanticProof
