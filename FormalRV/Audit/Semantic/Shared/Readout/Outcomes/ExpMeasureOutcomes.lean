import FormalRV.QParamSpec.OutcomesBornBound
import FormalRV.QParamSpec.Hoare.PreparedComposition
import FormalRV.QParamSpec.Basis.AncillaFreshness
import FormalRV.QParamSpec.QParam.QParamBridge
import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.DeterministicOutcomes
import FormalRV.QParamSpec.Basis.MeasBasis

/-!
# Born column of the measure-and-copy loop, at an arbitrary block

`MeasBasis.specTriple_of_expMeasure` proves the `ensures` column of the measure-and-copy loop (a record
band written by `CX`, then the exponent wire reset) over an arbitrary `SpecBlock`. This module does the
same for the Born column of the `outcomes` line `Pr[ c[cb, cb + numMults*wExp) = e ] = 1`:
`specOutcomes_of_expMeasure` shows the record band reads `e` with probability `1`, with every hypothesis a
conjunct of the shared `requires` or a band fact the `assumes` supplies. `em_c_wires` identifies the parsed
record band with the slot list `recWires`; `Band.wires` adds `Ctx.recBase` for a `c`-space band, so the two
line up exactly when `recBase = 0`. `CainXu2026.prog`'s `cxExpMeasure` runs this loop; `GE2021.prog`'s
`gExpAllMeasure` measures and resets without a record band, and its row is proved in
`GidneyEkera2021/Semantic/FullState/Readout/ExpMeasureSemantic.lean`.

## What it reuses

Nothing new is proved about the circuit: `MeasBasis.emLoop_basis` gives the loop's channel on a basis
state and `MeasBasis.emFold_bands` the value on all three bands, including the record band, which the
`ensures` column never reads. What is added is only the Born endgame: the record band's projector
stabilises the final state one-sidedly, so the read collapses to the trace, which is `1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.ExpMeasureOutcomes

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail (pureOf valN_toN)
open FormalRV.QParamSpec.BasisMeasBasis (emNE emCellCom emFold emFold_bands emLoop_basis)
open Matrix

/-! ## §1  The two generic pieces. -/

/-- the parsed record band, as wires.  ⚠ `Band.wires` adds `Ctx.recBase` for a `c`-space band,
while the gadget's own `cb` is already an absolute slot index, so the two line up exactly when
`recBase = 0`. -/
theorem em_c_wires (de : DefEnv) (F : Nat) (c : Ctx) (N CB : Nat)
    (hNE : SExpr.evalF de F c emNE = ((N : Nat) : ℂ))
    (hCB : SExpr.evalF de F c (SExpr.var "cb") = ((CB : Nat) : ℂ))
    (hRec : c.recBase = 0) :
    (Band.range Space.c (SExpr.var "cb") ((SExpr.var "cb").add emNE)).wires de F c
      = FormalRV.QParamSpec.QParamSpec.Bridge.recWires CB N := by
  have hhi : SExpr.evalF de F c ((SExpr.var "cb").add emNE) = ((CB + N : Nat) : ℂ) :=
    evalF_add_nat de F c _ _ CB N hCB hNE
  simp only [Band.wires, FormalRV.QParamSpec.QParamSpec.Bridge.recWires, hRec,
    beq_self_eq_true, ite_eq_left, valN_toN hCB, valN_toN hhi, Nat.add_sub_cancel_left,
    Nat.zero_add]

/-! ## §2  ★★★★★★★★ the Born column, at an arbitrary block. -/

/-- ★★★★★★★★ **the record band reads `e` with probability `1`.**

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
    rwa [ite_eq_left hi] at h
  -- ★ the shared endgame, cited rather than re-derived.
  exact FormalRV.Audit.DeterministicOutcomes.specOutcomes_deterministic
    b de F c dim CB N e
    (Band.range Space.c (SExpr.var "cb") ((SExpr.var "cb").add emNE)) (SExpr.var "e")
    _ (emFold EW CB RB N f) hout (em_c_wires de F c N CB hNEv hCBv hRec) hev hCd hchan hval

#verify_clean FormalRV.Audit.ExpMeasureOutcomes.em_c_wires
#verify_clean FormalRV.Audit.ExpMeasureOutcomes.specOutcomes_of_expMeasure

end FormalRV.Audit.ExpMeasureOutcomes
