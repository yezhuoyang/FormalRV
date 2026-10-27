import FormalRV.Audit.CainXu2026.Semantic.Bindings.Bindings

/-!
# Cain–Xu Cuccaro cells: parsed `cuccaroMAJ` and `cuccaroUMA` blocks

This module binds the parsed `cuccaroMAJ` and `cuccaroUMA` blocks of `CainXu2026.prog` as `cxMAJReq` and
`cxUMAReq`. It proves no row: its section notes (§2-§3f) describe how the three-wire cells are read — `maj3`
through the parsed `cxDefs` (a `define` that does not resolve evaluates silently to `0`), the straight-line
circuits at fuel `F+4`, the `assumes` assignment as three one-wire bands, the block's binder prefix, and the
weld that ties a row to what the parsed call lowers to.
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

/-! ## §2 READING `maj3` — the ONE way (Rail §3's recipe, at THIS file's `DefEnv`)

A `define` THAT DOES NOT RESOLVE EVALUATES TO `0`, SILENTLY (`SExpr.evalF`'s `.app` arm returns
`0` both when the name is missing and when the fuel runs out).  A row proved against `de = []`
would be a claim about the constant `0` and would still be green.  Hence: the parsed `cxDefs`, and
a `rfl` lookup pin. -/

/-! ## §3 THE THREE-WIRE CUCCARO CELLS — `cuccaroMAJ` and `cuccaroUMA`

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

/-! ### §3a THE CIRCUIT -/

/-! ### §3b THE CHANNEL — §13's `c_eval_useq_basis` over §2's three gate corollaries -/

/-! ### §3c THE `assumes` ASSIGNMENT — three one-wire bands, read off the parse

`basisOf` of a `tensor` is the RIGHT writer applied to the LEFT's result, so the three
`writeBits_one` rewrites come out in `.prog` order and the outermost write is the LAST factor. -/

/-! ### §3d THE BINDER PREFIX, DISCHARGED ONCE

**THE BLOCK'S `∀` PREFIX IS PART OF THE CLAIM.**  `specTriple` applies `underBinders` to
`b.binders`, and both blocks here open with `∀ u < 2 . ∀ v < 2 . ∀ z < 2 .`.  Reading the
assertions in the CALLER's `Ctx` instead would leave `u`/`v`/`z` unbound — and an unbound name
evaluates to `0`, i.e. the row would silently mean only its `u = v = z = 0` instance. -/

/-! ### §3e THE ROWS -/

/-! ### §3f THE WELD — the row is about what the parsed CALL lowers to

Stated separately and deliberately: `cuccaroMAJ_correct` alone is a claim about a `BaseCom` that
nothing connects to `CainXu2026.prog`.  This is the line that makes it an AUDIT. -/

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
