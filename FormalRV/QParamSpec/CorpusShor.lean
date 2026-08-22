/-
  FormalRV.QParamSpec.CorpusShor — ★★★★★ **`50_Shor.prog`, BOUND TO LEAN.**

  ★ The corpus's largest file: 25 gadgets, 26 spec blocks, and — measured by the corpus survey on
  2026-08-22 — **24 of 26 are `basis → basis`**, i.e. in scope for
  `CorpusRail.specTriple_of_basis_relabel`.

  ⚠ This file could not be bound until 2026-08-22: `parseChecked` refused it with "`define ` calls
  `BasicSetting(…)`, which is declared LATER" — of a `define` sitting FIFTY-THREE LINES ABOVE its
  use.  The reader skips `define` bodies by design, so its `DefCtx.defs` was always empty and every
  call from a `requires` landed in the forward-reference branch.  Fixed in `Parser.lean`; the
  program half parses now, which is what makes `prog_env` below possible.

  ⚠⚠ Shor's `resource` line is REFUTED and must NOT be ported —
  `shor-corpus-resource-line-is-refuted-do-not-port`.  This file binds the STATE columns.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.CorpusRail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail

/-! ## §1 THE PROGRAM AND SPEC HALVES, FROM THE FILE -/

prog_env shGadgets from "FormalRV/QParamSpec/QParam/50_Shor.prog"
qparmspec_defs shDefs from "FormalRV/QParamSpec/QParam/50_Shor.prog"

/-! ## §2 THE TWENTY-SIX BLOCKS -/

qparmspec_def shShorReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "shor"
qparmspec_def shNparHReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "nparH"
qparmspec_def shModMulMCPReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "modMulMCP"
qparmspec_def shModMulInPlaceReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "modMulInPlace"
qparmspec_def shModMulConstReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "modMulConst"
qparmspec_def shCAddModNReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "cAddModN"
qparmspec_def shCondAddReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "condAdd"
qparmspec_def shAdderReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "adder"
qparmspec_def shMajChainReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "majChain"
qparmspec_def shMAJReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "MAJ"
qparmspec_def shUmaChainRevReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "umaChainRev"
qparmspec_def shUMAReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "UMA"
qparmspec_def shCompareConstReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "compareConst"
qparmspec_def shCondSubReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "condSub"
qparmspec_def shCtrlCompareReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "ctrlCompare"
qparmspec_def shQftInvReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "qftInv"
qparmspec_def shSwapWReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "swapW"
qparmspec_def shMeasurePhaseReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "measurePhase"
qparmspec_def shQubitSwapReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "qubitSwap"
qparmspec_def shRevRegSwapReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "revRegSwap"
qparmspec_def shEncodeAdapterReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "encodeAdapter"
qparmspec_def shPrepMaskedReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "prepMasked"
qparmspec_def shPrepConstReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "prepConst"
qparmspec_def shSwapAccMultReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "swapAccMult"
qparmspec_def shMajChainInvReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "majChainInv"
qparmspec_def shMAJinvReq from "FormalRV/QParamSpec/QParam/50_Shor.prog" for "MAJinv"

/-! ## §3 ★★★ THE PINS -/

theorem shGadgets_count : shGadgets.length = 25 := rfl

theorem shShorReq_present : (shShorReq.assumes.isSome && shShorReq.ensures.isSome) = true := rfl
theorem shNparHReq_present : (shNparHReq.assumes.isSome && shNparHReq.ensures.isSome) = true := rfl
theorem shModMulMCPReq_present : (shModMulMCPReq.assumes.isSome && shModMulMCPReq.ensures.isSome) = true := rfl
theorem shModMulInPlaceReq_present : (shModMulInPlaceReq.assumes.isSome && shModMulInPlaceReq.ensures.isSome) = true := rfl
theorem shModMulConstReq_present : (shModMulConstReq.assumes.isSome && shModMulConstReq.ensures.isSome) = true := rfl
theorem shCAddModNReq_present : (shCAddModNReq.assumes.isSome && shCAddModNReq.ensures.isSome) = true := rfl
theorem shCondAddReq_present : (shCondAddReq.assumes.isSome && shCondAddReq.ensures.isSome) = true := rfl
theorem shAdderReq_present : (shAdderReq.assumes.isSome && shAdderReq.ensures.isSome) = true := rfl
theorem shMajChainReq_present : (shMajChainReq.assumes.isSome && shMajChainReq.ensures.isSome) = true := rfl
theorem shMAJReq_present : (shMAJReq.assumes.isSome && shMAJReq.ensures.isSome) = true := rfl
theorem shUmaChainRevReq_present : (shUmaChainRevReq.assumes.isSome && shUmaChainRevReq.ensures.isSome) = true := rfl
theorem shUMAReq_present : (shUMAReq.assumes.isSome && shUMAReq.ensures.isSome) = true := rfl
theorem shCompareConstReq_present : (shCompareConstReq.assumes.isSome && shCompareConstReq.ensures.isSome) = true := rfl
theorem shCondSubReq_present : (shCondSubReq.assumes.isSome && shCondSubReq.ensures.isSome) = true := rfl
theorem shCtrlCompareReq_present : (shCtrlCompareReq.assumes.isSome && shCtrlCompareReq.ensures.isSome) = true := rfl
theorem shQftInvReq_present : (shQftInvReq.assumes.isSome && shQftInvReq.ensures.isSome) = true := rfl
theorem shSwapWReq_present : (shSwapWReq.assumes.isSome && shSwapWReq.ensures.isSome) = true := rfl
theorem shMeasurePhaseReq_present : (shMeasurePhaseReq.assumes.isSome && shMeasurePhaseReq.ensures.isSome) = true := rfl
theorem shQubitSwapReq_present : (shQubitSwapReq.assumes.isSome && shQubitSwapReq.ensures.isSome) = true := rfl
theorem shRevRegSwapReq_present : (shRevRegSwapReq.assumes.isSome && shRevRegSwapReq.ensures.isSome) = true := rfl
theorem shEncodeAdapterReq_present : (shEncodeAdapterReq.assumes.isSome && shEncodeAdapterReq.ensures.isSome) = true := rfl
theorem shPrepMaskedReq_present : (shPrepMaskedReq.assumes.isSome && shPrepMaskedReq.ensures.isSome) = true := rfl
theorem shPrepConstReq_present : (shPrepConstReq.assumes.isSome && shPrepConstReq.ensures.isSome) = true := rfl
theorem shSwapAccMultReq_present : (shSwapAccMultReq.assumes.isSome && shSwapAccMultReq.ensures.isSome) = true := rfl
theorem shMajChainInvReq_present : (shMajChainInvReq.assumes.isSome && shMajChainInvReq.ensures.isSome) = true := rfl
theorem shMAJinvReq_present : (shMAJinvReq.assumes.isSome && shMAJinvReq.ensures.isSome) = true := rfl

end FormalRV.QParamSpec.CorpusShor
