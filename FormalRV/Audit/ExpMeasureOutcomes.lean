/-
  FormalRV.Audit.ExpMeasureOutcomes —
  ★★★★★★★★ **THE `cxExpMeasure` / `gExpAllMeasure` BORN COLUMN, PROVED ONCE FOR BOTH PAPERS.**

  `Corpus/MeasBasis.lean` §5 proves the `ensures` column of these two blocks once, over an
  ARBITRARY `SpecBlock`, because `80_CainXu2026.prog`'s `cxExpMeasure` and `60_GE2021.prog`'s
  `gExpAllMeasure` are BYTE-IDENTICAL — body and spec.  Their `outcomes` lines are byte-identical
  too:

      outcomes  Pr[ c[cb, cb + numMults*wExp) = e ]  =  1

  so this file does the same for the Born column: one generic theorem, two instantiations.

  ── WHAT IT COSTS, AND WHAT IT REUSES ────────────────────────────────────────
  Nothing new about the circuit.  `MeasBasis.emLoop_basis` already gives the loop's channel on a
  basis state and `MeasBasis.emFold_bands` already gives the value on all THREE bands — including
  the RECORD band, which the `ensures` column never reads.  What is added is only the Born
  endgame: the record band's projector stabilises the final state one-sidedly, so the read
  collapses to the trace, which is `1`.

  ⚠ ACROSS THE THREE PAPERS ONLY NINE BLOCKS CARRY A NON-`none` `outcomes` LINE (every other block
  discharges the column vacuously — `outcomesHolds .none = True`).  This closes two of the nine.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout
-- ★ 2026-09-04 — REGISTRATION ONLY.  `60_GE2021.prog`'s top `outcomes` row, assembled from its
--   gadgets' parsed rows (`FormalRV/Audit/GidneyEkera2021/Semantic/OutcomesChain.lean`).  The
--   lakefile has no glob, so an unimported module is never compiled
--   (`unreachable-lean-files-are-never-compiled`), and this file is the nearest module that is
--   itself registered in `FormalRV.lean` and already reaches the GE2021 semantic lane.
import FormalRV.Audit.GidneyEkera2021.Semantic.OutcomesChain
import FormalRV.Audit.CainXu2026.ProgramProof
import FormalRV.QParamSpec.QParamBridge
import FormalRV.Audit.DeterministicOutcomes
import FormalRV.QParamSpec.Basis.MeasBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.ExpMeasureOutcomes

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail (pureOf valN_add valN_toN)
open FormalRV.QParamSpec.BasisMeasBasis (emNE emCellCom emFold emFold_bands emLoop_basis)
open Matrix

/-! ## §1  THE TWO GENERIC PIECES. -/

/-- the parsed RECORD band, as wires.  ⚠ `Band.wires` adds `Ctx.recBase` for a `c`-space band,
while the gadget's own `cb` is already an ABSOLUTE slot index, so the two line up exactly when
`recBase = 0`. -/
theorem em_c_wires (de : DefEnv) (F : Nat) (c : Ctx) (N CB : Nat)
    (hNE : SExpr.evalF de F c emNE = ((N : Nat) : ℂ))
    (hCB : SExpr.evalF de F c (SExpr.var "cb") = ((CB : Nat) : ℂ))
    (hRec : c.recBase = 0) :
    (Band.range Space.c (SExpr.var "cb") ((SExpr.var "cb").add emNE)).wires de F c
      = FormalRV.QParamSpec.QParamSpec.Bridge.recWires CB N := by
  have hhi : SExpr.evalF de F c ((SExpr.var "cb").add emNE) = ((CB + N : Nat) : ℂ) :=
    valN_add de F c _ _ CB N hCB hNE
  simp only [Band.wires, FormalRV.QParamSpec.QParamSpec.Bridge.recWires, hRec,
    beq_self_eq_true, if_pos, valN_toN hCB, valN_toN hhi, Nat.add_sub_cancel_left,
    Nat.zero_add]

/-! ## §2  ★★★★★★★★ THE BORN COLUMN, AT AN ARBITRARY BLOCK. -/

/-- ★★★★★★★★ **THE RECORD BAND READS `e` WITH PROBABILITY `1`.**

Stated over an arbitrary `SpecBlock` whose `outcomes` line is the shared one, exactly as
`MeasBasis.specTriple_of_expMeasure` is stated for the `ensures` column — so the two papers pay
for it once between them.

Every hypothesis is a conjunct of the shared `requires` (`expWire + N ≤ recBase`,
`recBase + N ≤ dim`, and the two `cb`-disjointness clauses) or a band fact about the input state
that the `assumes` supplies. -/
theorem specOutcomes_of_expMeasure (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx)
    (dim EW CB RB N e : Nat) (f : BasisFn)
    (hout : b.outcomes
      = Outcomes.prCmp (Band.range Space.c (SExpr.var "cb") ((SExpr.var "cb").add emNE))
          (SExpr.var "e") CmpOp.eq (SExpr.lit 1))
    (hCBv : SExpr.evalF de F c (SExpr.var "cb") = ((CB : Nat) : ℂ))
    (hNEv : SExpr.evalF de F c emNE = ((N : Nat) : ℂ))
    (hev : toN (SExpr.evalF de F c (SExpr.var "e")) = e)
    (hRec : c.recBase = 0)
    (hEd : ∀ k : Nat, k < N → EW + k < dim)
    (hCd : ∀ k : Nat, k < N → CB + k < dim)
    (hRd : ∀ k : Nat, k < N → RB + k < dim)
    (hEC : ∀ a b : Nat, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b : Nat, a < N → b < N → RB + a ≠ CB + b)
    (hER : ∀ a b : Nat, a < N → b < N → EW + a ≠ RB + b)
    (hE : ∀ i : Nat, i < N → f (EW + i) = Nat.testBit e i)
    (hR : ∀ i : Nat, i < N → f (RB + i) = false)
    (hC : ∀ i : Nat, i < N → f (CB + i) = false) :
    specOutcomes b de F c dim
      (c_eval ((List.range N).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip)
        (pureOf dim f)) := by
  have hchan : c_eval ((List.range N).foldl
      (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip)
      (pureOf dim f) = pureOf dim (emFold EW CB RB N f) :=
    emLoop_basis dim EW CB RB N hEd hCd hRd (fun k hk => hER k k hk hk) f
  have hval : ∀ i : Nat, i < N → emFold EW CB RB N f (CB + i) = Nat.testBit e i := by
    intro i hi
    have h := (emFold_bands EW CB RB N e f hEC hRC hER hE hR hC N (le_refl N) i hi).2.2
    rwa [if_pos hi] at h
  -- ★ the shared endgame, cited rather than re-derived.
  exact FormalRV.Audit.DeterministicOutcomes.specOutcomes_deterministic
    b de F c dim CB N e
    (Band.range Space.c (SExpr.var "cb") ((SExpr.var "cb").add emNE)) (SExpr.var "e")
    _ (emFold EW CB RB N f) hout (em_c_wires de F c N CB hNEv hCBv hRec) hev hCd hchan hval

/-! ## §3  THE TWO INSTANCES — and the `rfl`s that pin them to the two files. -/

/-- ★★★★★ **`60_GE2021.prog`'s `gExpAllMeasure` DECLARES THE SHARED `outcomes` LINE.** -/
theorem geEM_outcomes_pin :
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geEMReq.outcomes
      = Outcomes.prCmp (Band.range Space.c (SExpr.var "cb") ((SExpr.var "cb").add emNE))
          (SExpr.var "e") CmpOp.eq (SExpr.lit 1) := rfl

/-- ★★★★★ **…AND SO DOES `80_CainXu2026.prog`'s `cxExpMeasure` — the SAME term.**  If either
paper's text drifts, one of these two `rfl`s breaks. -/
theorem cxEM_outcomes_pin :
    FormalRV.Audit.CainXu2026.ProgramProof.cxExpMeasureReq.outcomes
      = Outcomes.prCmp (Band.range Space.c (SExpr.var "cb") ((SExpr.var "cb").add emNE))
          (SExpr.var "e") CmpOp.eq (SExpr.lit 1) := rfl

/-- ★ the two `outcomes` columns are literally the same object. -/
theorem the_two_outcomes_lines_are_identical :
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geEMReq.outcomes
      = FormalRV.Audit.CainXu2026.ProgramProof.cxExpMeasureReq.outcomes := rfl

#verify_clean FormalRV.Audit.ExpMeasureOutcomes.em_c_wires
#verify_clean FormalRV.Audit.ExpMeasureOutcomes.specOutcomes_of_expMeasure
#verify_clean FormalRV.Audit.ExpMeasureOutcomes.geEM_outcomes_pin
#verify_clean FormalRV.Audit.ExpMeasureOutcomes.cxEM_outcomes_pin
#verify_clean FormalRV.Audit.ExpMeasureOutcomes.the_two_outcomes_lines_are_identical

end FormalRV.Audit.ExpMeasureOutcomes
