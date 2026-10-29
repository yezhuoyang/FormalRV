import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Spec.HoareL3PairSpecRs

/-!
# Coherent gUnloop3 row as writers

This module parses the coherent `gUnloop3` row from the source, with its `assumes` and `ensures` spelled as
writers (`tpInW`, `tpOutW`, `tpInKet`, `tpOutKet`) and pinned to the parse by `rfl` (`tp_binders`, `tp_given`,
`tp_assumes`, `tp_ensures`). `topEndE` is the end of the top's whole record region, and `pyLoop3_body` pins
the parsed `pyLoop3` define.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec
open HoareUnloop3StepCells (widthE relE addrBand carryBand flagBand rail0Band rail1Band)

qparmspec_def draftTop from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gUnloop3"

/-- The top's whole record region end: the rounds' region, the two readout words, the two
releases' records. -/
def topEndE : SExpr :=
  ((((SExpr.var "cb").add allE).add ((SExpr.lit 2).mul (.var "ell"))).add (.lit 2)).add relE

def topBand : Band := .range .q (.var "cb") topEndE

def pyE : SExpr := .app "pyLoop3" [.var "w3", .var "W3a", .var "W3b", .var "i", .var "dlog"]

def tpInW : Writer :=
  (((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "dim"))).tensor
    (.ketE (.var "dlog") dlogFullBand)).tensor (.ketE pyE resWBand)).tensor
    (.ketConst false addrBand)).tensor (.ketConst false HoareLoop3StepWriters.productBand)).tensor
    (.ketConst false rail0Band)).tensor (.ketConst false rail1Band)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor
    (.ketConst false topBand)).tensor (.ketConst false slotBand)).tensor
    (.ketE (.var "rec") recMapSBand)

def tpOutW : Writer :=
  (((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "cb"))).tensor
    (.ketE ((SExpr.var "z").shr topEndE) (.range .q topEndE (.var "dim")))).tensor
    (.ketE (.var "dlog") dlogFullBand)).tensor (.ketConst false resWBand)).tensor
    (.ketConst false addrBand)).tensor (.ketConst false HoareLoop3StepWriters.productBand)).tensor
    (.ketConst false rail0Band)).tensor (.ketConst false rail1Band)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor
    (.ketConst false slotBand)).tensor (.ketE (.var "rec") recMapSBand)

def tpInKet : Ket := rdFam (.amp "α" rdIdx) tpInW
def tpOutKet : Ket := rdFam ((SExpr.amp "α" rdIdx).mul rsSignE) tpOutW

theorem tp_binders : draftTop.binders =
    [("i", some (.var "P")), ("rec", some ((SExpr.lit 2).pow recNE)), ("α", none)] := rfl
theorem tp_given : draftTop.given = none := rfl
theorem tp_assumes : draftTop.assumes = some { ket := tpInKet } := rfl
theorem tp_ensures : draftTop.ensures = some { ket := tpOutKet } := rfl

theorem pyLoop3_body : l3Defs.find? (fun p ↦ p.1 == "pyLoop3") =
    some ("pyLoop3", ⟨["wW", "WA", "WB", "i", "dlog"], [],
      .app "l3Outer" [(SExpr.var "WA").sub (.lit 2), .var "wW", .var "WB", .var "i", .var "dlog",
        .app "lookup3cVal" [.var "i", (SExpr.var "dlog").mod
          ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW")))]]⟩) := rfl

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
