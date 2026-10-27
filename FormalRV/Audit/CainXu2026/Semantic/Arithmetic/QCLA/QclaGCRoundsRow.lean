import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCLevelRow
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaPRoundsRow

/-!
# Context for the QCLA generate and carry rounds rows

This module serves the parsed `qclaGRounds`, `qclaGRoundsInv`, `qclaCRounds` and `qclaCRoundsInv` rows: the
generate levels `1 … lg` run up (`|2g⟩ → gTreeWord(lg)`) and down, and the carry levels `lg-1 … 0` run down
(`cTreeWord(lg) → cTreeWord(0)`) and up, each by consuming the parsed `qclaGLevel` / `qclaCLevel` row once
per level. It defines the rounds context `RGCtx` with `RGCtx.bind` and `RGCtx.level`. The values, cells,
loops and the four rows (§2-§5) are not proved in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FormalRV.Audit.CainXu2026.QclaGCRoundsRow

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (gLevelGate gInvLevelGate cLevelGate
  qclaGRounds_lower qclaGRoundsInv_lower qclaCRounds_lower qclaCRoundsInv_lower cxGadgets)
open FormalRV.Audit.CainXu2026.QclaTreeWords
open FormalRV.Audit.CainXu2026.QclaPLevelRow
open FormalRV.Audit.CainXu2026.QclaPRoundsRow (CellStep.downGate)
open FormalRV.Audit.CainXu2026.QclaGLevelRow (pzxWin GRowCtx gTreeBitB_wire0 gTreeBitB_init)

/-! ## §0 The bindings and the parse pins -/

/-! ## §1 Layout and contexts -/

/-- the gadget parameters, as the rounds rows read them -/
structure RGCtx (c : Ctx) (dim n lg st qb qz qx : Nat) : Prop where
  dim : c.lookupVar "dim" = (dim : ℂ)
  n : c.lookupVar "n" = (n : ℂ)
  lg : c.lookupVar "lg" = (lg : ℂ)
  st : c.lookupVar "st" = (st : ℂ)
  qb : c.lookupVar "qb" = (qb : ℂ)
  qz : c.lookupVar "qz" = (qz : ℂ)
  qx : c.lookupVar "qx" = (qx : ℂ)

theorem RGCtx.bind {c : Ctx} {dim n lg st qb qz qx : Nat} (h : RGCtx c dim n lg st qb qz qx)
    (name : String) (hn : name ∉ ["dim", "n", "lg", "st", "qb", "qz", "qx"]) (z : ℂ) :
    RGCtx (c.withVar name z) dim n lg st qb qz qx := by
  have hne : ∀ x ∈ ["dim", "n", "lg", "st", "qb", "qz", "qx"], name ≠ x :=
    fun x hx he => hn (he ▸ hx)
  exact ⟨by rw [lookupVar_withVar_ne' _ _ _ _ (hne "dim" (by simp))]; exact h.dim,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "n" (by simp))]; exact h.n,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "lg" (by simp))]; exact h.lg,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "st" (by simp))]; exact h.st,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "qb" (by simp))]; exact h.qb,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "qz" (by simp))]; exact h.qz,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "qx" (by simp))]; exact h.qx⟩

/-- the level rows' context at level `s`: bind `s` on top -/
theorem RGCtx.level {c : Ctx} {dim n lg st qb qz qx : Nat} (h : RGCtx c dim n lg st qb qz qx)
    (s : Nat) : GRowCtx (c.withVar "s" (s : ℂ)) dim n st qb qz qx s :=
  ⟨by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact h.dim,
    by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact h.n,
    by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact h.st,
    by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact h.qb,
    by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact h.qz,
    by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact h.qx,
    lookupVar_withVar_shadows _ _ _⟩

/-! ## §2 Values and cells (rounds fuel `F + 2n + lg + 5`) -/

/-! ## §3 One level of a loop IS the parsed level row -/

/-! ## §4 The four loops as cell steps -/

/-! ## §5 The four rows and their parsed calls -/

end FormalRV.Audit.CainXu2026.QclaGCRoundsRow
