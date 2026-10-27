import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaPLevelRow

/-!
# Context for the QCLA propagate rounds rows

This module serves the parsed `qclaPRounds` / `qclaPRoundsInv` rows, the propagate levels `1 … lg-1` run up
(`|0⟩ → pRoundsWord(lg, n, p)`) and down, each to be proved by consuming the parsed `qclaPLevel` row once
per level. It defines `zeroWriter`, `pRoundsWordBody`, the context `RoundsCtx` and layout `RoundsLayout`
with their `level` projections, proves `zero_cells`, and gives `CellStep.downGate`, the descending-loop twin
of `CellStep.range`. The level step and the two rows (§2, §5-§7) are not proved in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FormalRV.Audit.CainXu2026.QclaPRoundsRow

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (pLevelGate pInvLevelGate qclaPRounds_lower
  qclaPRoundsInv_lower cxGadgets)
open FormalRV.Audit.CainXu2026.QclaTreeWords
open FormalRV.Audit.CainXu2026.QclaPLevelRow

/-! ## §0 The bindings and the parse pins -/

def zeroWriter : Writer := .tensor (.ketE (.var "p") pBand) (.ketConst false xBand)
/-- the parsed body of
`define pRoundsWord(lg, n, p) = if lg = 0 then 0 else pTreeWord(lg-1, n, p)` -/
abbrev pRoundsWordBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "lg") (.lit 0) (.lit 0)
    (SExpr.app "pTreeWord" [SExpr.sub (.var "lg") (.lit 1), .var "n", .var "p"])

/-! ## §1 Context and layout -/

structure RoundsCtx (c : Ctx) (dim n lg st qb qx : Nat) : Prop where
  dim : c.lookupVar "dim" = (dim : ℂ)
  n : c.lookupVar "n" = (n : ℂ)
  lg : c.lookupVar "lg" = (lg : ℂ)
  st : c.lookupVar "st" = (st : ℂ)
  qb : c.lookupVar "qb" = (qb : ℂ)
  qx : c.lookupVar "qx" = (qx : ℂ)

theorem RoundsCtx.bind {c : Ctx} {dim n lg st qb qx : Nat} (h : RoundsCtx c dim n lg st qb qx)
    (name : String) (hn : name ∉ ["dim", "n", "lg", "st", "qb", "qx"]) (z : ℂ) :
    RoundsCtx (c.withVar name z) dim n lg st qb qx := by
  have hne : ∀ x ∈ ["dim", "n", "lg", "st", "qb", "qx"], name ≠ x :=
    fun x hx he => hn (he ▸ hx)
  exact ⟨by rw [lookupVar_withVar_ne' _ _ _ _ (hne "dim" (by simp))]; exact h.dim,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "n" (by simp))]; exact h.n,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "lg" (by simp))]; exact h.lg,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "st" (by simp))]; exact h.st,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "qb" (by simp))]; exact h.qb,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "qx" (by simp))]; exact h.qx⟩

/-- the level row's context at level `s`: bind `s` on top -/
theorem RoundsCtx.level {c : Ctx} {dim n lg st qb qx : Nat} (h : RoundsCtx c dim n lg st qb qx)
    (s : Nat) : RowCtx (c.withVar "s" (s : ℂ)) dim n st qb qx s :=
  ⟨by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact h.dim,
    by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact h.n,
    by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact h.st,
    by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact h.qb,
    by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact h.qx,
    lookupVar_withVar_shadows _ _ _⟩

structure RoundsLayout (dim n st qb qx : Nat) : Prop where
  positive : 0 < n
  stride : 0 < st
  bx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w
  bBound : qb + st * n ≤ dim
  xBound : qx + n ≤ dim

theorem RoundsLayout.level {dim n st qb qx : Nat} (R : RoundsLayout dim n st qb qx) (s : Nat)
    (hs : 1 ≤ s) : Layout dim n st qb qx s :=
  ⟨hs, R.positive, R.stride, R.bx, R.bBound, R.xBound⟩

/-! ## §2 `pRoundsWord(lg, n, p)` is `pTreeWordN (lg - 1) n p` — total, by the `if lg = 0`
guard -/

/-! ## §3 The two writers' cells -/

theorem zero_cells (Fc : Nat) (cc : Ctx) (n qb st qx pv : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = (n : ℂ)) (hqb : cc.lookupVar "qb" = (qb : ℂ))
    (hs : cc.lookupVar "st" = (st : ℂ)) (hqx : cc.lookupVar "qx" = (qx : ℂ))
    (hp : cc.lookupVar "p" = (pv : ℂ)) :
    writerCells de Fc cc zeroWriter = pxCells n qb st qx pv (pTreeWordN 0 n pv) := by
  show writerCells de Fc cc (.tensor (.ketE (.var "p") pBand) (.ketConst false xBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride de _ cc _ _ qb st n pv (px_wires_P _ cc qb st n hst hqb hs hn)
        (valN_toN (valN_var _ _ _ _ _ hp)),
    cellsEq_ketConst_stride de _ cc false _ qx 1 n (px_wires_X _ cc qx n hqx hn), pTreeWordN_zero]
  unfold pxCells
  simp only [Nat.zero_testBit]

/-! ## §4 A descending loop of cell steps — the `downGate` twin of `CellStep.range` -/

theorem CellStep.downGate {dim : Nat} (gt : Nat → Gate) (L : Nat → List (Nat × Bool)) :
    ∀ (m : Nat) (seed : Gate) (L0 : List (Nat × Bool)),
      CellStep dim (gateCom dim seed) L0 (L m) →
      (∀ k, k < m → CellStep dim (gateCom dim (gt k)) (L (k + 1)) (L k)) →
      CellStep dim (gateCom dim (downGate gt seed m)) L0 (L 0)
  | 0, _, _, hseed, _ => hseed
  | m + 1, seed, L0, hseed, h =>
      CellStep.downGate gt L m (Gate.seq seed (gt m)) L0
        (CellStep.seq hseed (h m (Nat.lt_succ_self m))) (fun k hk => h k (by omega))

/-! ## §5 One level of the loop IS the parsed `qclaPLevel` row -/

/-! ## §6 The two rows -/

/-! ## §7 Bound to the parsed calls -/

end FormalRV.Audit.CainXu2026.QclaPRoundsRow
