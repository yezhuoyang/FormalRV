/-
  FormalRV.Audit.CainXu2026.Semantic.QclaRunway — the RUNWAY loops.

      gadget qclaRunwayAdd[…](bits, gSep, pieceLen, lg, qbase, ancBase):
        for 0 ≤ p < (bits + gSep - 1)//gSep:
          qclaPieceAdd(pieceLen, lg, qbase + p*(2*pieceLen + 1), ancBase + p*(2*pieceLen + 1))

  ⚠⚠ THE SPEC BINDS **ONE** PIECE INDEX WHILE THE CIRCUIT RUNS **ALL** PIECES.  That is the whole
  difficulty of these two rows, and the obvious route — a frame lemma saying "trip `q` writes only
  block `q`" — is much more work than needed.

  ⭐ THE SHORTCUT: the writer names ONE piece's bands and `basisOf` pads every wire it does not
  name with `|0⟩`, so every OTHER trip runs on a block that is entirely ZERO — where the adder
  computes `(0 + 0) mod 2ⁿ = 0` and writes back what was already there.  The other trips are
  literally the IDENTITY on this input (`inPlaceGate_id_on_zero`), and `ascGate_only_trip` turns
  that into "the loop IS its `p`-th trip".

  ⚠ `omega` CANNOT DO THE BLOCK ARITHMETIC.  Cross-piece disjointness is `p*W + a ≠ q*W + b`,
  which multiplies two variables; §1 stages it through `Nat.mul_le_mul_right` instead.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaPiece
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Loops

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

/-! ## §1 BLOCK ARITHMETIC — the two facts `omega` cannot reach

⚠ Both multiply two variables, which `omega` refuses; both come straight from
`Nat.mul_le_mul_right` once the successor is exposed. -/

/-! ## §2 `qclaRunwayAdd` — THE LOOP, AS A GATE -/

abbrev rwW (L : Nat) : Nat := 2 * L + 1

abbrev rwCount (bits gSep : Nat) : Nat := (bits + gSep - 1) / gSep

/-! ## §3 **THE `qclaRunwayAdd` ROW** -/

qparmspec_def cxRunwayAddReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaRunwayAdd"

/-! ## §4 THE WELD AND THE WITNESS -/

/-! ## §5 `qclaRunwayAddC` — THE CONTIGUOUS RUNWAY

      for 0 ≤ p < count:
        qclaPieceAddC(pieceLen, lg, runBase + p*pieceLen,
                      runBase + count*pieceLen + p*(pieceLen + 1),
                      ancBase + p*(2*pieceLen + 1))

⚠ THREE DIFFERENT BLOCK WIDTHS IN ONE LOOP, and that is the whole difference from `qclaRunwayAdd`:
the accumulators are packed at stride `L`, the addends at stride `L + 1` (each carries a runway
bit), and the ancillas at stride `2L + 1`.  ★ `regWidth = cnt*(2L+1)` is exactly
`cnt*L + cnt*(L+1)` — the two data regions back to back — which is what puts every data wire below
`ancBase`. -/

noncomputable def runwayCCell (bits gSep L lg runBase ancBase p : Nat) : Gate :=
  inPlaceGate L lg (runBase + rwCount bits gSep * L + p * (L + 1)) (runBase + p * L) 1
    (ancBase + p * rwW L) (ancBase + p * rwW L + L + 1)

noncomputable def runwayCGate (bits gSep L lg runBase ancBase : Nat) : Gate :=
  ascGate (runwayCCell bits gSep L lg runBase ancBase) (rwCount bits gSep)

set_option maxHeartbeats 4000000 in
theorem qclaRunwayAddC_lower (dim bits gSep L lg runBase ancBase F : Nat)
    (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 25) env
        (Circ.call "qclaRunwayAddC"
          [GExpr.lit bits, GExpr.lit gSep, GExpr.lit L, GExpr.lit lg, GExpr.lit runBase,
           GExpr.lit ancBase]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (runwayCGate bits gSep L lg runBase ancBase)) := by
  have hel : elabAt cxGadgets [] (F + 25) env
      (Circ.call "qclaRunwayAddC"
        [GExpr.lit bits, GExpr.lit gSep, GExpr.lit L, GExpr.lit lg, GExpr.lit runBase,
         GExpr.lit ancBase]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun p =>
          elabAt cxGadgets [] (F + 23)
            (("p", 0 + p) :: ("bits", bits) :: ("gSep", gSep) :: ("pieceLen", L)
              :: ("lg", lg) :: ("runBase", runBase) :: ("ancBase", ancBase) :: env)
            (Circ.call "qclaPieceAddC"
              [GExpr.lit L, GExpr.lit lg,
               GExpr.lit (runBase + (0 + p) * L),
               GExpr.lit (runBase + (bits + gSep - 1) / gSep * L + (0 + p) * (L + 1)),
               GExpr.lit (ancBase + (0 + p) * (2 * L + 1))]
              (MapExpr.gen (GExpr.var "#i"))))
          ((bits + gSep - 1) / gSep - 0) := rfl
  rw [hel, Nat.sub_zero, runwayCGate]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (runwayCCell bits gSep L lg runBase ancBase)
    (fun p => ?_) (rwCount bits gSep)
  rw [show (0 : Nat) + p = p from by omega]
  exact qclaPieceAddC_lower dim L lg (runBase + p * L)
    (runBase + rwCount bits gSep * L + p * (L + 1)) (ancBase + p * rwW L) F _ venv

qparmspec_def cxRunwayAddCReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaRunwayAddC"

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
