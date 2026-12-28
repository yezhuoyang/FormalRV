import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaBands
-- the two constant-mask preps, shared with `GE2021.prog`.
import FormalRV.QParamSpec.Basis.Arithmetic.ConstPrepBasis

/-!
# Cain–Xu `if`-celled rows: `cPrepConst` and `cPrepMasked` lowerings

This module binds the parsed `cPrepConst` and `cPrepMasked` blocks of `CainXu2026.prog` as
`cxPrepConstReq` and `cxPrepMaskedReq`, the rows whose cell is an `if` (with a control wire in
`cPrepMasked`), and proves their lowerings at `cxGadgets`: `cPrepConst_lower` and
`cPrepMasked_lower`, each the shared theorem plus an `rfl` that checks the gadget's body. The `if`
must be split before `elab_ite`. The rows themselves (§6b, §7b) are not proved in this module.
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

/-! ## §6 `cPrepConst` — a row whose cell is an `if`

    gadget cPrepConst[q: addBase + n](addBase, cst, n):
      for 0 ≤ i < n:
        if (cst >> i) % 2 = 1:
          X(addBase + i)

    spec cPrepConst:
      ∀ y < 2^n .
        requires  addBase + n ≤ dim
        assumes   {{ |y⟩_q[addBase, addBase + n) }}
        ensures   {{ |xorN(n, y, cst)⟩_q[addBase, addBase + n) }}

`(if p then a else b).toBaseCom` is not `rfl`-equal to `if p then a.toBaseCom else b.toBaseCom` at a
symbolic `p`, so the proof does the `by_cases` first and then `elab_ite`. `ccPcCell_lower` in
`FormalRV/Arithmetic/Corpus/CorpusArithCuccaro.lean` lowers the same cell of `cuccaro.prog`'s
`ccPrepareConstRead` in this way. That row is transported from the gate `cuccaro_prepareConstRead`;
`cPrepConst` has no `Gate`-level counterpart, so its row uses §4 and §5 directly. -/

-- `constFlip_fold_eq` is in `ConstPrepBasis` (opened above as `BasisConstPrep`): `cPrepConst` is
--   byte-identical in `GE2021.prog`, and both papers' `mulInPlaceConst` reaches this family.

/-! ### §6a The circuit — the `if` must be split before `elab_ite`

Fuel `F+4`: `.call` (1) + `elab_forRange` (1) + the `ite` (1) + the leaf (1).  One more level
than `qclaNotB` and for exactly one reason — the conditional is a term the elaborator must step
through. -/

/-- `cPrepConst`'s lowering at `cxGadgets`.  The shared theorem does all the work; the one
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

/-! ## §7 `cPrepMasked` — the `if` cell, now with a control wire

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

`§6`'s cell with the flip made conditional on a wire instead of unconditional.  The `assumes` is
a tensor whose first factor is a single wire, so the band write sits on top of the control — which
is exactly the shape Rail §9e's `update_writeBits_stride` docstring records
(*"the base state is arbitrary, not `fun _ => false`"*).

The control is read on every trip, through the band write.  `ctrlIdx ≠ addBase + i` is what makes
that read stable; without it the `k`-th trip could read a wire an earlier trip had flipped. -/

-- `ctrlFlip_fold_eq` is in `ConstPrepBasis` as well, for the same reason.

/-! ### §7a The circuit -/

/-- `cPrepMasked`'s lowering at `cxGadgets`. -/
theorem cPrepMasked_lower (dim ctrlIdx addBase cst n F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+4) env
        (Circ.call "cPrepMasked" [GExpr.lit ctrlIdx, GExpr.lit addBase, GExpr.lit cst,
          GExpr.lit n] MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (if Nat.testBit cst k then Com.embedU (BaseUCom.CNOT ctrlIdx (addBase + k))
                   else Com.cskip)) Com.cskip) :=
  cPrepMasked_lower_gen cxGadgets dim ctrlIdx addBase cst n F env venv rfl

end FormalRV.Audit.CainXu2026.SemanticProof
