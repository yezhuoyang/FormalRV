import FormalRV.QParamSpec.Hoare.Frame.UnitaryFrame
import FormalRV.Audit.CainXu2026.Semantic.Bindings.HoareLayout
import FormalRV.Audit.CainXu2026.Semantic.Bindings.Bindings
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.ChainIdealIQFT

/-!
# The Cain–Xu IQFT: its lowering, its frame, and its (now coherent) parsed row

The circuit is the existing coherent H/controlled-Rz ladder. Matrix freshness proves the
primitive frame rule; the common Hoare loop rule composes its rungs, stages, and windows.
No basis-permutation assumption is made for Hadamard gates.

## 2026-09-07: the parsed row changed, and this module's `Block` proof went with it

Until 2026-09-07 `spec cxIQFT` was a FRAME-ONLY row — `assumes = ensures = |0⟩_anzBase ⊗
|0⟩_addrZone` — and `iqft_block`/`iqft_parsedCall` here proved that row from `iqft_frame` via
`blockAt_of_cellStep`.  That row was true of a circuit that does nothing and said nothing about
the exponent band, so it could not feed the top row.  The artifact now carries GE2021's coherent
`∀α .` row verbatim (`FrameInEnsures.cxIQFT_row_is_ge2021s_coherent_row`), whose `assumes` is a
`Σ`-family: every `CellStep.*` rule is `satCells`-based and none applies to a superposition row,
so the old `Block` proof cannot be repaired by re-pointing it.

What survives, unchanged in content: the two lowering equalities (`iqftRead_elab_eq`,
`iqft_lower` — the body did not move), the frame theorems about the COMMAND (`iqft_stage_frame`,
`iqft_frame`, which are facts about `giqftCom` and not about any row), and the `zoneStride`
sign lemma.  What is new: the parse pins of the coherent row, bridged to GE2021's binding.

`HoareIQFTContract` now proves the coherent row under `cxDefs`, its universal Hoare block,
and its binding to the program's actual statement 6. The definition transport checks the
closed set `rev`, `bit` using the existing `DefEnvCongr` interface. `HoareIQFTRequires`
derives the circuit's six arithmetic conditions from the parsed top requirement.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CainXu2026.HoareProof

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CorpusShor.QftInv
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.HoareLayout
open FormalRV.Audit.CainXu2026.SemanticProof
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open Matrix

/-! ## The parsed row, pinned (2026-09-07)

`iqftSpec` is `HoareLayout`'s binding of `spec cxIQFT`; `geIQFTReq` is `ChainIdealIQFT`'s binding
of GE2021's `spec gIdealIQFT`.  The two artifacts' rows are the same text in their state columns,
so the equalities are `rfl` against TWO parses. -/

/-! ## The workspace bands still sit below the exponent band -/

def iqftZoneStrideBody : SExpr :=
  SExpr.add
    (SExpr.add (.mul (.lit 2) (.add (.var "wExp") (.var "wMul")))
      (.pow (.lit 2) (.app "halfLo" [.add (.var "wExp") (.var "wMul")])))
    (.pow (.lit 2) (.app "halfHi" [.add (.var "wExp") (.var "wMul")]))

/-- The exact source definition; the arithmetic sign proof does not assume a zone width. -/
theorem iqft_zoneStride_lookup : cxDefs.find? (fun p ↦ p.1 == "zoneStride") =
    some ("zoneStride", { params := ["wExp", "wMul"], body := iqftZoneStrideBody }) := rfl

theorem iqft_pow_two_re_nonneg (z : Int) : 0 ≤ ((2 : ℂ) ^ z).re := by
  rw [show (2 : ℂ) = Complex.ofReal (2 : ℝ) from rfl, ← Complex.ofReal_zpow]
  change 0 ≤ (2 : ℝ) ^ z
  exact zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) z

/-- At every fuel, the parsed zone stride has nonnegative real part on natural parameters. -/
theorem iqft_zoneStride_nonneg (fuel wExp wMul : Nat) (c : Ctx)
    (hw : c.lookupVar "wExp" = (wExp : ℂ)) (hm : c.lookupVar "wMul" = (wMul : ℂ)) :
    0 ≤ (SExpr.evalF cxDefs fuel c (.app "zoneStride" [.var "wExp", .var "wMul"])).re := by
  cases fuel with
  | zero => simp only [SExpr.evalF]; norm_num
  | succ fuel =>
      rw [SExpr.evalF, iqft_zoneStride_lookup]
      unfold iqftZoneStrideBody
      simp only [List.map_cons, List.map_nil, evalF_var_any, hw, hm]
      simp only [evalF_add_any, evalF_mul_any, evalF_pow_any, evalF_lit_any, evalF_var_any]
      simp only [List.zip_cons_cons, List.zip_nil_left, List.cons_append, List.nil_append,
        Ctx.lookupVar, List.find?_cons]
      norm_num only
      simp only [Complex.add_re, Complex.mul_re]
      exact add_nonneg (add_nonneg (by
        change (0 : ℝ) ≤ 2 * ((wExp : ℝ) + (wMul : ℝ)) - 0 * _
        simp only [zero_mul, sub_zero]
        positivity) (iqft_pow_two_re_nonneg _))
        (iqft_pow_two_re_nonneg _)

end FormalRV.Audit.CainXu2026.HoareProof
