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



-- ★★★★★ UNBLOCKED 2026-08-22 by `bea24fc0` (`Circ.rebaseRecArgs`): a program-level record-base
-- ARGUMENT is a SURFACE offset, and the elaborator adds the caller's surface base.  The checker had
-- implemented the legacy absolute reading and refused this file; `parseChecked` is now 6/6.
prog_env maGadgets from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog"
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




theorem maGadgets_count : maGadgets.length = 12 := rfl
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



/-! ## §4 ★★★ THE `define` TABLE, PINNED — the integer model of the gates

⚠⚠ These six `define`s ARE the specification of what this file's gadgets do.  `vFirst` is literally
the body of `gidneyFirst` (`CCX(0,1,2); CX(2,3); CX(2,4)`) written as arithmetic on the register-as-
a-number.  So a row here is proved by showing the CIRCUIT's basis action equals the DEFINE's value —
and `CorpusRail` §7 (`flip_eq_xor`) is the bridge that makes the two comparable at all.

★ `rfl`, so these pin the FILE's bodies.  If a `define` drifts, these break before any row does.
⚠ An unresolved `define` evaluates to `0` silently, so a row must be stated against `maDefs` — the
`qparmspec_defs` parse of this same file — never against `[]`.

★ Reduced through `flip_eq_xor`, the model is exactly the gates:
      `cxV(u,w,x)     = if testBit x u then x ^^^ 2^w else x`
      `ccxV(u,v,w,x)  = if testBit x u && testBit x v then x ^^^ 2^w else x` -/

theorem bit_lookup : maDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem flip_lookup : maDefs.find? (fun p => p.1 == "flip")
    = some ("flip", { params := ["x","k"],
                      body := SExpr.iteCmp CmpOp.eq (SExpr.app "bit" [.var "x", .var "k"]) (.lit 1)
                                (SExpr.sub (.var "x") (SExpr.pow (.lit 2) (.var "k")))
                                (SExpr.add (.var "x") (SExpr.pow (.lit 2) (.var "k"))) }) := rfl

theorem xorInto_lookup : maDefs.find? (fun p => p.1 == "xorInto")
    = some ("xorInto", { params := ["x","k","v"],
                         body := SExpr.iteCmp CmpOp.eq (.var "v") (.lit 1)
                                   (SExpr.app "flip" [.var "x", .var "k"]) (.var "x") }) := rfl

theorem cxV_lookup : maDefs.find? (fun p => p.1 == "cxV")
    = some ("cxV", { params := ["u","w","x"],
                     body := SExpr.app "xorInto"
                               [.var "x", .var "w", SExpr.app "bit" [.var "x", .var "u"]] }) := rfl

theorem ccxV_lookup : maDefs.find? (fun p => p.1 == "ccxV")
    = some ("ccxV", { params := ["u","v","w","x"],
                      body := SExpr.app "xorInto"
                                [.var "x", .var "w",
                                 SExpr.mul (SExpr.app "bit" [.var "x", .var "u"])
                                           (SExpr.app "bit" [.var "x", .var "v"])] }) := rfl

theorem vFirst_lookup : maDefs.find? (fun p => p.1 == "vFirst")
    = some ("vFirst", { params := ["x"],
                        body := SExpr.app "cxV" [.lit 2, .lit 4,
                                  SExpr.app "cxV" [.lit 2, .lit 3,
                                    SExpr.app "ccxV" [.lit 0, .lit 1, .lit 2, .var "x"]]] }) := rfl

end FormalRV.QParamSpec.CorpusMeasAdder

