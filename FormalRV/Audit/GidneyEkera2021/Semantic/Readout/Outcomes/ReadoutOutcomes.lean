import FormalRV.QParamSpec.Basis.Readout.Readout
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.Readout
import FormalRV.QParamSpec.QParam.QParamBridge
import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.DeterministicOutcomes
import FormalRV.Examples.MeasAdder.Proof
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMeasuredRailBridge

/-!
# GE2021 `readout` row: lowering and the Born column

This module treats the Born column of `GE2021.prog`'s `readout`,
`Pr[ c[cb, cb + regWidth(bits, gSep, pieceLen)) = u ] = 1`, an obligation that `specTriple` does not
read and that `specSat`'s sixth conjunct (`specOutcomesOf`) consumes. It proves `ro_lower`: the parsed
body, anchored on `ro_is_the_parse`, lowers to the record chain `roChain`, and it records `#verify_clean`
checks for the `BasisReadout` lemmas the argument uses. The section headers §5–§6 outline the Born-column
and `ensures` argument; this module itself declares no theorem for them beyond `ro_lower`.

## Why this is not the destructive measurement sweep

`Gidney2025.prog`'s `mzDescending` is a destructive sweep: its cell is `writeCell j r ⨾ writeCell r j`,
which also returns the qubit to `|0⟩`, with channel `writeCell_pair_pureOf`. `readout` measures and leaves
the register alone (`ensures = assumes`), so its cell is a single `writeCell` and the fold is an
assignment, not a swap. Only the Born-column endgame is shared, and it is generic
(`bandProj_recWires_support`, `bandReadsProb_of_support`, `trace_pureOf`).

## The language contract

`Com` has no clear instruction, so `writeCell` flips the slot; it is an assignment only under
`f r = false` ("records start at 0, a slot is written at most once"). `readout`'s input has that for
free: `Assertion.toVec` pads every wire the `assumes` does not name with `|0⟩`, and the block's own
`requires` separates the record band from the data band
(`∀ i j < N . pBase + (numMults%2)*(wBase-pBase) + i ≠ cb + j`).
-/

open FormalRV.QParamSpec.BasisAncillaFreshness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisReadout
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell writeCell_pureOf)
open FormalRV.Examples.MeasAdder (specTriple_of_basis_mixture)
open FormalRV.QParamSpec.BasisRail (toBaseCom_unrollAsc valN_add valN_toN writer_proj_support
  writeBits_stride_at writeBits_stride_off strideWires)
open Matrix

/-- **`readout`'s PARSED BODY LOWERS TO `roChain`.**  Anchored on `ro_is_the_parse`, so the
command the Born column is proved about is the one `GE2021.prog` declares. -/
theorem ro_lower (dim B cb N gf : Nat) (env : VarEnv)
    (hNg : roNEg.eval env [] = N)
    (hBg : ∀ x : Nat, (roBEg.add (GExpr.var "i")).eval (("i", x) :: env) [] = B + x)
    (hcbg : ∀ x : Nat, ((GExpr.var "cb").add (GExpr.var "i")).eval (("i", x) :: env) []
      = cb + x) (venv : VarEnv := env) (aenv : ArrEnv := []) :
    (elabAt geGadgets aenv (gf + 2) env roLoop).toBaseCom aenv dim venv 0
      = some (roChain dim B cb N) := by
  rw [roLoop, FormalRV.QParam.elab_forRange]
  have hcnt : roNEg.eval env aenv - (GExpr.lit 0).eval env aenv = N := by
    change roNEg.eval env [] - 0 = _
    rw [hNg, Nat.sub_zero]
  have hlo : (GExpr.lit 0).eval env aenv = 0 := rfl
  rw [hcnt, hlo, roChain_eq_foldl]
  refine toBaseCom_unrollAsc aenv dim venv 0 _
    (fun k => writeCell dim (B + k) (cb + k)) (fun k => ?_) N
  have hBg' : (roBEg.add (GExpr.var "i")).eval (("i", 0 + k) :: env) aenv = B + (0 + k) :=
    hBg (0 + k)
  have hcbg' : ((GExpr.var "cb").add (GExpr.var "i")).eval (("i", 0 + k) :: env) aenv = cb + (0 + k) :=
    hcbg (0 + k)
  rw [FormalRV.QParam.elab_measure, hBg', hcbg']
  show (Circ.measure (GExpr.lit (B + (0 + k))) (GExpr.lit (cb + (0 + k)))).toBaseCom aenv dim venv 0
      = _
  rw [Nat.zero_add]
  show (some (Com.meas (0 + (B + k)) (Com.embedU (BaseUCom.X (cb + k))) Com.cskip)
      : Option (BaseCom dim)) = _
  rw [Nat.zero_add]
  rfl

/-! ## §5  THE BORN COLUMN.

The record band's projector stabilises the final state one-sidedly (§2's value lemma, wire by
wire), so the read collapses to the trace, which is `1`. -/

#verify_clean FormalRV.Framework.update_self
#verify_clean FormalRV.QParamSpec.BasisReadout.writeCell_assign
#verify_clean FormalRV.QParamSpec.BasisReadout.roFold_slot_above
#verify_clean FormalRV.QParamSpec.BasisReadout.roFold_wire
#verify_clean FormalRV.QParamSpec.BasisReadout.roFold_slot
#verify_clean FormalRV.QParamSpec.BasisReadout.roChan
#verify_clean FormalRV.QParamSpec.BasisReadout.roChain_eq_foldl
#verify_clean FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.ro_lower


/-! ### §5b  A `creg`-TOLERANT ROW PRODUCER.

`FormalRV.Examples.MeasAdder.specTriple_of_basis_mixture` asks for `b.ensures = some { ket := … }` — an
assertion literal whose `creg` is the DEFAULT `[]`.  Since 2026-08-31 an `ensures` may carry a
classical column, and `specTriple` does not read it (`Assertion.asWriter`/`toVec` look only at the
ket), so the hypothesis is stricter than the conclusion needs.  This is the same proof with the two
assertions taken apart from their kets. -/
/-! ## §6  ONE SET OF BAND FACTS — BOTH COLUMNS.

The `ensures` now names the record band, so the post-condition and the Born read are about the SAME
object.  §6a computes the final basis function on both bands; §6b turns that into the `ensures`
(`specTriple`), and §6c turns the SAME record-band factor into the `outcomes` via
`DeterministicOutcomes.outcomes_of_ensures_record_factor` — which knows nothing about this circuit.
-/

/-! ### §6a  THE FINAL BASIS FUNCTION, ON BOTH BANDS. -/

/-! ### §6b  THE ROW — the `ensures`, record band included. -/

/-! ### §6d  THE CLASSICAL COLUMN — WHAT THE `ensures` SAYS ABOUT THE RECORD.

`specCregOf` is the meaning of the `ensures`' equational half (`c[cb, cb+N) = u`).  It is a SUPPORT
statement, which is exactly what a Born read consumes — so §6e is a two-line corollary and needs no
circuit reasoning at all. -/


/-! ### §6c  THE BORN COLUMN — the SAME record factor, read as a probability. -/


end FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes
