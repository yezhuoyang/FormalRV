/-

  FormalRV.QParamSpec.CorpusMeasAdder — ★★★★ **`30_MeasAdder.prog`, BOUND TO LEAN.**



  ★ The corpus's largest uniform block: 12 gadgets, 13 spec blocks, and — measured by the corpus

  survey on 2026-08-22 — **13 of 13 are `basis → basis`**, i.e. every one of them is in scope for

  `CorpusRail.specTriple_of_basis_relabel`.  No phase, no Σ, no `|±⟩`.



  ⚠ This file is BINDINGS ONLY until a row is discharged below.  A corpus of `qparmspec_def`s with

  no theorem about them is `a-green-module-can-be-dead-only-a-consumer-reveals-it` — the parse is

  not the proof.  The pins are `rfl`, so they at least fail loudly if the `.prog` drifts.



  ⚠⚠ The `define` table here is DEEP — `flip`/`xorInto`/`cxV` call each other, and `.app` is the

  only fuel-consuming arm, so any row mentioning them must carry `fuel + k` for `k` at least the

  call depth (`recursive-defines-are-fuel-bounded`).  Read them through `CorpusRail` §3.



  No `sorry`, no `axiom`, no `native_decide`.

-/

import FormalRV.QParamSpec.CorpusRail

import FormalRV.QParamSpec.QParamFromProg

import FormalRV.QParamSpec.FromProg



namespace FormalRV.QParamSpec.CorpusMeasAdder



open FormalRV.QParamSpec.QParamSpec

open FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.Shor.Program.GateLang

open FormalRV.Framework

open FormalRV.QParamSpec.CorpusRail



/-! ## §1 THE PROGRAM AND SPEC HALVES, FROM THE FILE -/



-- ⚠⚠ **NO `prog_env` YET — `parseChecked` REFUSES THIS FILE**, and the refusal is REAL:
--   "`measAdder`: record origin c[0] is not in this unit's own record band, which starts at `3·n`".
--   The program hands its callee `gidneyAddMeasured(n, 0)`, i.e. record base 0, which is what the
--   SEMANTICS wants — `Ctx.rbase` is the declared `q:` width and `c[j]` is wire `rbase + j`, so
--   records are 0-BASED (`records-are-zero-based-and-private-per-gadget`). The CHECKER instead
--   demands the origin be based at `3*n`. One of the two is wrong and it changes what a shipped
--   program MEANS, so it is not being changed unilaterally.
--   ★ The SPEC half parses fine, so the blocks below are real and pinned.

qparmspec_defs maDefs from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog"



/-! ## §2 THE THIRTEEN BLOCKS -/



qparmspec_def maMeasAdderReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "measAdder"

qparmspec_def maGidneyAddMeasuredReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyAddMeasured"

qparmspec_def maGidneyForwardReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyForward"

qparmspec_def maGidneyForwardPropReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyForwardProp"

qparmspec_def maGidneyInteriorReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyInterior"

qparmspec_def maGidneyFirstReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyFirst"

qparmspec_def maGidneyLastReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyLast"

qparmspec_def maFinalCxCascadeReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "finalCxCascade"

qparmspec_def maGidneyMeasReverseReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyMeasReverse"

qparmspec_def maGidneyMeasLastRevReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyMeasLastRev"

qparmspec_def maGidneyMeasInteriorRevReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyMeasInteriorRev"

qparmspec_def maGidneyMeasFirstRevReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyMeasFirstRev"

qparmspec_def maMeasANDNReleaseReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "measANDNRelease"



/-! ## §3 ★★★ THE PINS — every block is really present, and every gadget parsed



⚠ `isSome`, not a shape: a `qparmspec_def` that found nothing would still elaborate.  These are the

cheapest facts that go RED if a block is renamed or deleted in the `.prog`. -/




theorem maDefs_nonempty : maDefs ≠ [] := by decide



theorem maMeasAdderReq_present : (maMeasAdderReq.assumes.isSome && maMeasAdderReq.ensures.isSome) = true := rfl

theorem maGidneyAddMeasuredReq_present : (maGidneyAddMeasuredReq.assumes.isSome && maGidneyAddMeasuredReq.ensures.isSome) = true := rfl

theorem maGidneyForwardReq_present : (maGidneyForwardReq.assumes.isSome && maGidneyForwardReq.ensures.isSome) = true := rfl

theorem maGidneyForwardPropReq_present : (maGidneyForwardPropReq.assumes.isSome && maGidneyForwardPropReq.ensures.isSome) = true := rfl

theorem maGidneyInteriorReq_present : (maGidneyInteriorReq.assumes.isSome && maGidneyInteriorReq.ensures.isSome) = true := rfl

theorem maGidneyFirstReq_present : (maGidneyFirstReq.assumes.isSome && maGidneyFirstReq.ensures.isSome) = true := rfl

theorem maGidneyLastReq_present : (maGidneyLastReq.assumes.isSome && maGidneyLastReq.ensures.isSome) = true := rfl

theorem maFinalCxCascadeReq_present : (maFinalCxCascadeReq.assumes.isSome && maFinalCxCascadeReq.ensures.isSome) = true := rfl

theorem maGidneyMeasReverseReq_present : (maGidneyMeasReverseReq.assumes.isSome && maGidneyMeasReverseReq.ensures.isSome) = true := rfl

theorem maGidneyMeasLastRevReq_present : (maGidneyMeasLastRevReq.assumes.isSome && maGidneyMeasLastRevReq.ensures.isSome) = true := rfl

theorem maGidneyMeasInteriorRevReq_present : (maGidneyMeasInteriorRevReq.assumes.isSome && maGidneyMeasInteriorRevReq.ensures.isSome) = true := rfl

theorem maGidneyMeasFirstRevReq_present : (maGidneyMeasFirstRevReq.assumes.isSome && maGidneyMeasFirstRevReq.ensures.isSome) = true := rfl

theorem maMeasANDNReleaseReq_present : (maMeasANDNReleaseReq.assumes.isSome && maMeasANDNReleaseReq.ensures.isSome) = true := rfl



end FormalRV.QParamSpec.CorpusMeasAdder

