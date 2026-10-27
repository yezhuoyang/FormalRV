import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaBands
-- the two constant-mask preps, shared with `GE2021.prog`.
import FormalRV.QParamSpec.Basis.Arithmetic.ConstPrepBasis

/-!
# Cain–Xu `if`-celled rows: `cPrepConst` and `cPrepMasked` lowerings

This module binds the parsed `cPrepConst` and `cPrepMasked` blocks of `CainXu2026.prog` as `cxPrepConstReq`
and `cxPrepMaskedReq`, the rows whose cell is an `if` (with a control wire in `cPrepMasked`), and proves
their lowerings at `cxGadgets`: `cPrepConst_lower` and `cPrepMasked_lower`, each the shared theorem plus an
`rfl` that checks the gadget's body. The `if` must be split before `elab_ite`. The rows themselves (§6b,
§7b) are not proved in this module.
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
open FormalRV.QParamSpec.BasisConstPrep
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def cxPrepConstReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cPrepConst"
qparmspec_def cxPrepMaskedReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cPrepMasked"

/-! ## §6 `cPrepConst` — THE FIRST ROW WHOSE CELL IS AN `if`

    gadget cPrepConst[q: addBase + n](addBase, cst, n):
      for 0 ≤ i < n:
        if (cst >> i) % 2 = 1:
          X(addBase + i)

    spec cPrepConst:
      ∀ y < 2^n .
        requires  addBase + n ≤ dim
        assumes   {{ |y⟩_q[addBase, addBase + n) }}
        ensures   {{ |xorN(n, y, cst)⟩_q[addBase, addBase + n) }}

**THE PREVIOUS DESIGN ALREADY SOLVED THE HARD PART OF THIS ROW, AND IT IS THE `if`.**
`FormalRV/Arithmetic/Corpus/CorpusArithCuccaro.ccPcCell_lower` is the same cell over
`cuccaro.prog`'s `ccPrepareConstRead`, and its docstring states the trap outright:

  `(if p then a else b).toBaseCom` is NOT `rfl`-equal to `if p then a.toBaseCom else b.toBaseCom`
    at a symbolic `p` — do the `by_cases` FIRST, then `elab_ite`.

That is quoted, not rediscovered.  The two `ensures` are also the same shape — `xorN(bits, u, cst)`
there, `xorN(n, y, cst)` here — which is the tell that `CainXu2026.prog` was transcribed from the
same family.

WHAT IS **NOT** REUSABLE: `ccPrepareConstRead`'s row goes through §12c's `gateCom` TRANSPLANT
because a `cuccaro_prepareConstRead` GATE exists to transplant from.  Cain–Xu's `cPrepConst` has no
`Gate`-level twin (`FormalRV/Shor/Program/QCLA.lean` validates by `#guard`, not by theorem), so this
row goes through §4 + §5 directly.  The `if` handling transfers; the transplant does not. -/

-- `constFlip_fold_eq` MOVED TO `Corpus.ConstPrepBasis` (2026-08-26): `cPrepConst` is
--   BYTE-IDENTICAL in `GE2021.prog`, and both papers' `mulInPlaceConst` reaches this
--   family.  Resolved below through this file's `open ... BasisConstPrep`.

/-! ### §6a THE CIRCUIT — the `if` must be split BEFORE `elab_ite`

FUEL `F+4`: `.call` (1) + `elab_forRange` (1) + the `ite` (1) + the leaf (1).  One more level
than `qclaNotB` and for exactly one reason — the conditional is a term the elaborator must step
through. -/

/-- `cPrepConst`'s lowering AT `cxGadgets`.  The shared theorem does all the work; the one
`rfl` is the check that `CainXu2026.prog` really defines this gadget with this body. -/
theorem cPrepConst_lower (dim addBase cst n F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+4) env
        (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit n]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (if Nat.testBit cst k then Com.embedU (BaseUCom.X (addBase + k))
                   else Com.cskip)) Com.cskip) :=
  cPrepConst_lower_gen cxGadgets dim addBase cst n F env venv rfl

/-! ### §6b THE ROW -/

/-! ## §7 `cPrepMasked` — the `if` CELL, NOW WITH A CONTROL WIRE

    gadget cPrepMasked[q: addBase + n](ctrlIdx, addBase, cst, n):
      for 0 ≤ i < n:
        if (cst >> i) % 2 = 1:
          CX(ctrlIdx, addBase + i)

    spec cPrepMasked:
      ∀ y < 2^n . ∀ f < 2 .
        requires  (∀ i < n . ctrlIdx ≠ addBase + i)
                  ∧  addBase + n ≤ dim  ∧  ctrlIdx < dim
        assumes   {{ |f⟩_q[ctrlIdx] ⊗ |y⟩_q[addBase, addBase + n) }}
        ensures   {{ |f⟩_q[ctrlIdx] ⊗ |xorN(n, y, f*cst)⟩_q[addBase, addBase + n) }}

`§6`'s cell with the flip made CONDITIONAL on a wire instead of unconditional.  The `assumes` is
a TENSOR whose FIRST factor is a single wire, so the band write sits ON TOP of the control — which
is exactly the shape Rail §9e's `update_writeBits_stride` docstring records
(*"the base state is ARBITRARY, not `fun _ => false`"*).

THE CONTROL IS READ ON EVERY TRIP, THROUGH THE BAND WRITE.  `ctrlIdx ≠ addBase + i` is what makes
that read stable; without it the `k`-th trip could read a wire an earlier trip had flipped. -/

-- `ctrlFlip_fold_eq` MOVED TO `Corpus.ConstPrepBasis` (2026-08-26), with
--   `constFlip_fold_eq` and for the same reason.

/-! ### §7a THE CIRCUIT -/

/-- `cPrepMasked`'s lowering AT `cxGadgets`. -/
theorem cPrepMasked_lower (dim ctrlIdx addBase cst n F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+4) env
        (Circ.call "cPrepMasked" [GExpr.lit ctrlIdx, GExpr.lit addBase, GExpr.lit cst,
          GExpr.lit n] MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (if Nat.testBit cst k then Com.embedU (BaseUCom.CNOT ctrlIdx (addBase + k))
                   else Com.cskip)) Com.cskip) :=
  cPrepMasked_lower_gen cxGadgets dim ctrlIdx addBase cst n F env venv rfl

/-! ### §7b THE ROW -/

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
