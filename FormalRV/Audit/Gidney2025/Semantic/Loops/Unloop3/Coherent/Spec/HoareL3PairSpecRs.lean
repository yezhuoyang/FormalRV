import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Spec.HoareL3PairSpecRd

/-!
# Coherent gUnloop3Rounds row as writers

This module parses the coherent `gUnloop3Rounds` row from the source, with its `assumes` and `ensures` spelled
as writers (`rsInW`, `rsOutW`, `rsInKet`, `rsOutKet`) and pinned to the parse by `rfl` (`rs_binders`,
`rs_given`, `rs_assumes`, `rs_ensures`). `allE` is the rounds' whole record region width and `cbFsE` the
forward records' base as the rounds see it.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec
open HoareUnloop3StepCells (widthE addrBand carryBand flagBand rail0Band rail1Band)

qparmspec_def draftRounds from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gUnloop3Rounds"

/-- The rounds' whole record region width `(W3a-2)*(2*W3b*S)`. -/
def allE : SExpr := ((SExpr.var "W3a").sub (.lit 2)).mul bw2E

def roundsBand : Band := .range .q (.var "cb") ((SExpr.var "cb").add allE)

/-- The forward records' base as the rounds see it. -/
def cbFsE : SExpr := ((SExpr.var "cb").sub cwfE).sub l4wE

def recPosSE : SExpr :=
  .app "l3RecPos" [.var "t", .var "w3", .var "W3a", .var "W3b", .var "ell", .var "recBase", cbFsE]

def recMapSBand : Band := .mapped .q "t" recNE recPosSE

def rsInW : Writer :=
  (((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "dim"))).tensor
    (.ketE (.var "dlog") dlogFullBand)).tensor
    (.ketE (oldAppE ((SExpr.var "W3a").sub (.lit 2))) resWBand)).tensor
    (.ketConst false addrBand)).tensor (.ketConst false HoareLoop3StepWriters.productBand)).tensor
    (.ketConst false rail0Band)).tensor (.ketConst false rail1Band)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor
    (.ketConst false roundsBand)).tensor (.ketConst false slotBand)).tensor
    (.ketE (.var "rec") recMapSBand)

def rsOutW : Writer :=
  (((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "cb"))).tensor
    (.ketE ((SExpr.var "z").shr ((SExpr.var "cb").add allE))
      (.range .q ((SExpr.var "cb").add allE) (.var "dim")))).tensor
    (.ketE (.var "dlog") dlogFullBand)).tensor (.ketE (oldAppE (.lit 0)) resWBand)).tensor
    (.ketConst false addrBand)).tensor (.ketConst false HoareLoop3StepWriters.productBand)).tensor
    (.ketConst false rail0Band)).tensor (.ketConst false rail1Band)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor
    (.ketConst false slotBand)).tensor (.ketE (.var "rec") recMapSBand)

def rsPhaseE : SExpr :=
  (SExpr.app "l3Phase" [.var "rec", .var "w3", .var "W3a", .var "W3b", .var "ell", .var "i",
    .var "dlog"]).add
    (.app "popCountBelow" [((SExpr.var "W3a").sub (.lit 2)).mul (.var "W3b"), .var "rec"])

def rsSignE : SExpr := (SExpr.lit 1).neg.pow rsPhaseE

def rsInKet : Ket := rdFam (.amp "α" rdIdx) rsInW
def rsOutKet : Ket := rdFam ((SExpr.amp "α" rdIdx).mul rsSignE) rsOutW

theorem rs_binders : draftRounds.binders =
    [("i", some (.var "P")), ("rec", some ((SExpr.lit 2).pow recNE)), ("α", none)] := rfl
theorem rs_given : draftRounds.given = none := rfl
theorem rs_assumes : draftRounds.assumes = some { ket := rsInKet } := rfl
theorem rs_ensures : draftRounds.ensures = some { ket := rsOutKet } := rfl

example (F : Nat) (c : Ctx) (hr : SProp'.holds l3Defs F c draftRounds.requires) : True := by
  obtain ⟨h1, hU, e1, e2, e3, e4, e5, hT, htop⟩ := hr
  trivial

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
