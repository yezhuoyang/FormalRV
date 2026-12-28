import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract

/-!
# The parsed row of `unaryQROMSegCoh` at every depth: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.QromRow` that read no
program: `uqHI`, `uqPosW`. CainXu2026 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.QromRow` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

/-! ### `unaryQROMSegCoh`: the parsed row, and the recursion on `d`

The parsed call at depth `d + 1` elaborates to one level around the two parsed calls at depth
`d`; its row follows from theirs by `uq_step`. The `d = 0` call elaborates to the table leaf. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Examples.Lookup.SegCohLowering (segLeaf segLeafCell arrAt eval_idx
  segElabStep_toBaseCom toBaseCom_CX)
open FormalRV.Examples.Lookup.SegCohGeneric (blockComg)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-! #### The parsed row, at the control's parameter name

The row's words read the control through its parameter name `ctrlN` (`"ctrl"` here); a unit
that declares the same block under another name uses the same lemmas at its name. -/

def uqPreE : SExpr :=
  .app "setReg" [.app "setReg" [.var "z", .var "ancBase", .var "d", .lit 0], .var "cb",
    ((SExpr.lit 2).pow (.var "d")).sub (.lit 1), .lit 0]

/-- the output word, the control read through `ctrlN` -/
def uqQEc (ctrlN : String) : SExpr :=
  .app "posXor" [.var "W", .app "setReg" [.var "z", .var "ancBase", .var "d", .lit 0],
    .var "posBase", .var "posStride", .var "segLen", .var "segStride",
    (SExpr.app "bit" [.var "z", .var ctrlN]).mul (.idx "T" (((SExpr.var "tOff").add
      (.var "base")).add (.app "getReg" [.var "z", .var "addrBase", .var "d"])))]

def uqHI : SExpr := ((SExpr.var "cb").add ((SExpr.lit 2).pow (.var "d"))).sub (.lit 1)

def uqPosW (m : String) : SExpr :=
  .app "posWire" [.var "posBase", .var "posStride", .var "segLen", .var "segStride", .var m]

/-- the parsed `requires`, the control read through `ctrlN` -/
def uqReqE (ctrlN : String) : SProp' :=
  (SProp'.cmp .lt (.lit 0) (.var "W")).and ((SProp'.cmp .lt (.lit 0) (.var "segLen")).and
  ((SProp'.cmp .lt (.lit 0) (.var "posStride")).and
  ((SProp'.cmp .le ((SExpr.var "addrBase").add (.var "d")) (.var "ancBase")).and
  ((SProp'.cmp .le ((SExpr.var "ancBase").add (.var "d")) (.var ctrlN)).and
  ((SProp'.cmp .lt (.var ctrlN) (.var "cb")).and
  ((SProp'.allLt "m" (.var "W") (SProp'.allLt "n" (.var "W")
    ((SProp'.cmp .ne (.var "m") (.var "n")).imp (SProp'.cmp .ne (uqPosW "m") (uqPosW "n"))))).and
  ((SProp'.allLt "m" (.var "W") (SProp'.allLt "j" (.var "d")
    (SProp'.cmp .ne (uqPosW "m") ((SExpr.var "addrBase").add (.var "j"))))).and
  ((SProp'.allLt "m" (.var "W") (SProp'.allLt "j" (.var "d")
    (SProp'.cmp .ne (uqPosW "m") ((SExpr.var "ancBase").add (.var "j"))))).and
  ((SProp'.allLt "m" (.var "W") (SProp'.cmp .ne (uqPosW "m") (.var ctrlN))).and
  ((SProp'.allLt "m" (.var "W") (SProp'.cmp .lt (uqPosW "m") (.var "cb"))).and
  (SProp'.cmp .le uqHI (.var "dim"))))))))))))

/-- the control's name is none of the row's other names or binders -/
def UQName (ctrlN : String) : Prop :=
  ctrlN ∉ ["dim", "d", "W", "addrBase", "ancBase", "posBase", "posStride", "segLen",
    "segStride", "base", "tOff", "cb", "m", "n", "j", "z"]

/-! #### The row's action, and the recursion, for any block with this row -/

/-- a spec block whose row is `unaryQROMSegCoh`'s, the control read through `ctrlN` -/
structure UQBlock (b : SpecBlock) (ctrlN : String) : Prop where
  hbind : b.binders = [("α", none)]
  hA : b.assumes = some { ket := fullKet uqPreE }
  hE : b.ensures = some { ket := gapKet (.var "cb") uqHI (uqQEc ctrlN) }
  hR : b.requires = uqReqE ctrlN
  hN : UQName ctrlN

end FormalRV.Audit.SharedGadgets.FullState
