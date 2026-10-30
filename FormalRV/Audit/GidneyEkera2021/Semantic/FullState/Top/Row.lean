import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Chain
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddWords
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.Coset
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.IdealIQFTSpec

/-!
# The eight statements of `ge2021Ideal`, read off the parse

This module defines the pieces of the top program `ge2021Ideal` as the parse writes them: the widths and
record count (`topW`, `topRecE`, `topNE`), the call arguments (`topA2` to `topA7`) and the statements
(`topSt2` to `topSt7`). It also reads the `cosetPrepFromZero` row's action from the row alone
(`coset_rowAction`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `ge2021Ideal`: the source row from its eight statements' rows

The parsed program is eight statements (`newProg_split`). Each call lowers to the command its
parsed call exports, and that command meets its callee's row (`X_parsedCall`, `X_rowAction`);
`X(ctrl)` is the program's own gate. The callees' `requires` come from the top `requires` through
the production decoders. The composed state (`top_chain`) is the production reference state
(`top_arith_eq`, `top_iqft_ref`), so the production bound `iqft_pure_bound_of_requires` gives the
authored outcome. -/

namespace GEFullStatePilot

open scoped ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang FormalRV.Arithmetic
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open CxIQFT (iqftState IQFTPar)
open GEWordContract
open Matrix

prog_def newProg from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"

/-! ### The eight statements, read off the parse -/

def topW : GExpr := (GExpr.var "wExp").add (GExpr.var "wMul")
def topHalf : GExpr := topW.div (GExpr.lit 2)
def topRest : GExpr := topW.sub topHalf

/-- the program's record count, as the parse writes it -/
def topRecE : GExpr :=
  (((GExpr.lit 2).mul (.var "numMults")).mul (.var "numWinMul")).mul
    ((((((GExpr.lit 2).pow topW).sub (.lit 1)).add (.var "W")).add
      ((((GExpr.lit 2).pow topHalf).sub topHalf).sub (.lit 1))).add
      ((((GExpr.lit 2).pow topRest).sub topRest).sub (.lit 1)))

def topId : MapExpr := MapExpr.gen (GExpr.var "#i")
def topCB : GExpr := (GExpr.var "ctrl").add (GExpr.lit 1)

/-- the exponent wires the program Hadamards, reads back and measures: `nA + ehL` -/
def topNE : GExpr := (GExpr.var "nA").add (.var "ehL")
def topA2 : List GExpr := [.var "expWire", topNE]
def topA4 : List GExpr := [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep",
  .var "pieceLen", .var "pBase", .var "wBase", .var "outBase", .var "addrZone", .var "expWire",
  .var "numMults", .var "numWin", .var "numWinMul", .var "tSize", .var "ctrl", topCB, .var "nA"]
def topA5 : List GExpr := [.var "expWire", topNE, .var "nA"]
def topA6 : List GExpr := [.lit 1, .var "expWire", topNE, topCB.add topRecE]
def topA7 : List GExpr := [.var "bits", .var "gSep", .var "pieceLen", .var "pBase", .var "wBase",
  .var "numMults", topCB.add ((topRecE.add (.var "nA")).add (.var "ehL"))]

def topSt2 : Circ := Circ.call "hadamards" topA2 topId
def topSt3 : Circ := Circ.X (.var "ctrl")
def topSt4 : Circ := Circ.call "gModExpIdealLoaded" topA4 topId
def topSt5 : Circ := Circ.call "gIdealIQFT" topA5 topId
def topSt6 : Circ := Circ.call "gExpAllMeasure" topA6 topId
def topSt7 : Circ := Circ.call "readout" topA7 topId

/-- the record count's value -/
theorem topRecE_value (env : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name) :
    topRecE.eval env aenv =
      v "numMults" * (2 * v "numWinMul" * laM (v "wExp" + v "wMul") (v "W")) := by
  have h1 := hargs "numMults" (by simp)
  have h2 := hargs "numWinMul" (by simp)
  have h3 := hargs "wExp" (by simp)
  have h4 := hargs "wMul" (by simp)
  have h5 := hargs "W" (by simp)
  simp only [nexpr_eval] at h1 h2 h3 h4 h5
  simp only [topRecE, topW, topHalf, topRest, nexpr_eval, h1, h2, h3, h4, h5, laM, pprM]
  ring

/-! ### The `cosetPrepFromZero` row's action -/

/-- the `cosetPrepFromZero` row's action, read from the row alone -/
theorem coset_rowAction (F dim bits cm N Ninv k reg acc add : Nat) (c : Ctx)
    (hc : Binds c (cosetBinds dim bits cm N Ninv k reg acc add))
    (G : CosetGeom dim bits cm N Ninv k reg acc add) (C : BaseCom dim)
    (hrow : Block newCoset newDefs (F + 5) c dim C) :
    PairAction C (fun z ↦ prepZeroN bits reg acc add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN bits reg acc add z) reg bits (k + j * N))) :=
  pairAction_of_blockK newCoset newDefs (F + 5) dim c C cosetP _ _ _ coset_binders coset_assumes
    coset_ensures (hc.get "dim" dim)
    (fun g z ↦ by
      have h := hc.word (by simp) g z
      have := cosetP_value (F + 1) _ (h.get "bits" bits) (h.get "regBase" reg)
        (h.get "accBase" acc) (h.get "addBase" add) (wordVar c g z)
      rwa [show F + 1 + 4 = F + 5 by omega] at this)
    (coset_Q F c hc) (coset_Qw F c hc) (fun g ↦ coset_req _ _ (hc.amp g) G) hrow

end GEFullStatePilot
