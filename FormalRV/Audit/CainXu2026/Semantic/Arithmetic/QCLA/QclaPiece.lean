/-
  FormalRV.Audit.CainXu2026.Semantic.QclaPiece — the INTERLEAVED PIECE adder.

      gadget qclaPieceAdd[q: …](n, lg, qbase, qanc):
        qclaInPlace(n, lg, qbase + 2, qbase + 1, 2, qanc, qanc + n + 1) @ id()

  ★ One call, `st = 2`, into the paper's interleaved runway layout: `x` on the ODD offsets of the
  data block and `y` on the EVEN ones, with a single ancilla block behind it.

  ⚠⚠ THE ROW IS NOT A RELABELLING OF `qclaInPlaceStd`'s, FOR TWO REASONS, AND BOTH ARE INVISIBLE
  UNTIL THE `basisOf` IS WRITTEN OUT:

    1. THE WRITER NAMES ITS BANDS IN THE OPPOSITE ORDER.  The `.prog` lists `|x⟩` (the TARGET)
       first and `|y⟩` (the addend) second, while `qclaInPlace`'s writer lists the addend first.
       `basisOf` is a FOLD, so the two nest their `writeBits` the other way round — equal only
       because the bands are disjoint, which is a `funext`, not a `rfl`.
    2. THE TWO ANCILLA BANDS ARE MERGED.  `qclaInPlace` writes `|0⟩_q[qz, qz+n+1)` and
       `|0⟩_q[qx, qx+n)`; this block writes ONE range `q[qanc, qanc+2n+1)` covering both.  Same
       WIRE SET, same value, different `Writer`.

  ★ Nothing else costs anything: `inPlaceGate_action` applies verbatim, and every disjointness
  hypothesis comes from the block's single `qbase + 2n + 2 ≤ qanc ∨ qanc + 2n + 1 ≤ qbase`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCarry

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
open Matrix FormalRV.BQAlgo

/-! ## §1 THE INTERLEAVED LAYOUT, AS PARSED -/

qparmspec_def cxPieceAddReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaPieceAdd"

/-! ## §2 THE ROW -/

/-! ## §3 THE WELD AND THE WITNESS -/

/-! ## §4 `qclaPieceAddC` — THE SAME PIECE, CONTIGUOUS

      qclaInPlace(n, lg, addBase, accBase, 1, qanc, qanc + n + 1)

★ The `C` is for CONTIGUOUS, not controlled: the two data bands are plain ranges at stride 1
rather than the odd/even interleave, and the block's separations come from a CHAIN of bounds
(`accBase + n ≤ addBase ≤ … ≤ qanc`) instead of a disjunction.
⚠ NOTE THE ROLE SWAP: the accumulator `accBase` is the adder's `qb` (it receives the sum) and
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
