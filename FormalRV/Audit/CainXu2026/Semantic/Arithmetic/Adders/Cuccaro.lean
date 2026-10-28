import FormalRV.Audit.CainXu2026.Semantic.Bindings.Bindings

/-!
# Cain–Xu Cuccaro cells: parsed `cuccaroMAJ` and `cuccaroUMA` blocks

This module binds the parsed `cuccaroMAJ` and `cuccaroUMA` blocks of `CainXu2026.prog` as `cxMAJReq` and
`cxUMAReq`. It proves no row: its section notes (§2-§3d) describe how the three-wire cells are read — `maj3`
through the parsed `cxDefs` (a `define` that does not resolve evaluates silently to `0`), the straight-line
circuits at fuel `F+4`, the `assumes` assignment as three one-wire bands, and the block's binder prefix.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def cxMAJReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cuccaroMAJ"
qparmspec_def cxUMAReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cuccaroUMA"

/-! ## §2 Reading `maj3` (Rail §3's recipe, at this file's `DefEnv`)

A `define` that does not resolve evaluates to `0` silently (`SExpr.evalF`'s `.app` arm returns
`0` both when the name is missing and when the fuel runs out), so a row proved against `de = []`
would be a claim about the constant `0`.  Rows therefore read `maj3` through the parsed `cxDefs`,
pinned by a `rfl` lookup. -/

/-! ## §3 The three-wire Cuccaro cells — `cuccaroMAJ` and `cuccaroUMA`

Both blocks, as parsed:

    gadget cuccaroMAJ[q: max(a, max(b, cin)) + 1](a, b, cin):
      CX(cin, b) ; CX(cin, a) ; CCX(a, b, cin)
    gadget cuccaroUMA[…](a, b, cin):
      CCX(a, b, cin) ; CX(cin, a) ; CX(a, b)

These are the two straight-line blocks in the three papers: three gates, no loop, no call, three
one-wire bands, three `∀ · < 2` binders.  Everything harder reuses this skeleton.

THE FUEL IS `F+4` AND IT IS ARITHMETIC, NOT TASTE: a `.call` costs one, each `.seq` costs one,
and the leaf costs one.  `CorpusArithCuccaro.ccMajCell_lower` states the identical body at the
identical `F+4`. -/

/-! ### §3c The `assumes` assignment: three one-wire bands, read off the parse

`basisOf` of a `tensor` is the right writer applied to the left's result, so the three
`writeBits_one` rewrites come out in `.prog` order and the outermost write is the last factor. -/

/-! ### §3d The binder prefix

The block's `∀` prefix is part of the claim.  `specTriple` applies `underBinders` to
`b.binders`, and both blocks here open with `∀ u < 2 . ∀ v < 2 . ∀ z < 2 .`.  Reading the
assertions in the caller's `Ctx` instead would leave `u`/`v`/`z` unbound, and an unbound name
evaluates to `0`, so the row would mean only its `u = v = z = 0` instance. -/

end FormalRV.Audit.CainXu2026.SemanticProof
