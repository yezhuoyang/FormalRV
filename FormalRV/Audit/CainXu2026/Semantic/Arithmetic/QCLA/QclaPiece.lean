import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCarry

/-!
# Cain–Xu QCLA piece adders: parsed `qclaPieceAdd` and `qclaPieceAddC`

This module binds the parsed piece adders of `CainXu2026.prog` as `cxPieceAddReq` and `cxPieceAddCReq` and
proves the lowering `qclaPieceAddC_lower` of the contiguous piece. The interleaved row of `qclaPieceAdd`
(§2, §3) is not proved in this module.

## The interleaved piece

  gadget qclaPieceAdd[q: …](n, lg, qbase, qanc):
    qclaInPlace(n, lg, qbase + 2, qbase + 1, 2, qanc, qanc + n + 1) @ id()

is one call with `st = 2` into the interleaved runway layout: `x` on the odd offsets of the data block, `y`
on the even ones, one ancilla block behind it. Its row is not a relabelling of `qclaInPlaceStd`'s, for two
reasons: the writer names the target band first and the addend second, the opposite of `qclaInPlace`'s, so
the nested `writeBits` agree only because the bands are disjoint (a `funext`, not an `rfl`); and the two
ancilla bands of `qclaInPlace` are merged into one range `q[qanc, qanc+2n+1)`, the same wire set and value
under a different `Writer`. Every disjointness hypothesis comes from the block's single
`qbase + 2n + 2 ≤ qanc ∨ qanc + 2n + 1 ≤ qbase`.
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
open FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open Matrix FormalRV.Arithmetic

/-! ## §1 THE INTERLEAVED LAYOUT, AS PARSED -/

qparmspec_def cxPieceAddReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaPieceAdd"

/-! ## §2 THE ROW -/

/-! ## §3 THE WELD AND THE WITNESS -/

/-! ## §4 `qclaPieceAddC` — THE SAME PIECE, CONTIGUOUS

      qclaInPlace(n, lg, addBase, accBase, 1, qanc, qanc + n + 1)

The `C` is for CONTIGUOUS, not controlled: the two data bands are plain ranges at stride 1
rather than the odd/even interleave, and the block's separations come from a CHAIN of bounds
(`accBase + n ≤ addBase ≤ … ≤ qanc`) instead of a disjunction.
NOTE THE ROLE SWAP: the accumulator `accBase` is the adder's `qb` (it receives the sum) and
`addBase` is its `qa`. -/

qparmspec_def cxPieceAddCReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaPieceAddC"

theorem qclaPieceAddC_lower (dim n lg accBase addBase qanc F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 23) env
        (Circ.call "qclaPieceAddC"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit accBase, GExpr.lit addBase, GExpr.lit qanc]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (inPlaceGate n lg addBase accBase 1 qanc (qanc + n + 1))) := by
  have hel : elabAt cxGadgets [] (F + 23) env
      (Circ.call "qclaPieceAddC"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit accBase, GExpr.lit addBase, GExpr.lit qanc]
        (MapExpr.gen (GExpr.var "#i")))
      = elabAt cxGadgets [] (F + 22) env
          (Circ.call "qclaInPlace"
            [GExpr.lit n, GExpr.lit lg, GExpr.lit addBase, GExpr.lit accBase, GExpr.lit 1,
             GExpr.lit qanc, GExpr.lit (qanc + n + 1)]
            (MapExpr.gen (GExpr.var "#i"))) := rfl
  rw [hel]
  exact qclaInPlace_lower dim n lg addBase accBase 1 qanc (qanc + n + 1) F env venv

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
