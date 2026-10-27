import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareL3PairSpecR

/-!
# Coherent gUnloop3Round assumes and ensures as writers

This module spells the coherent `gUnloop3Round` row's `assumes` and `ensures` as writers (`rdInW`, `rdOutW`,
`rdInKet`, `rdOutKet`) and pins them to the parse by `rfl` (`rd_binders`, `rd_given`, `rd_assumes`,
`rd_ensures`). `bw2E` is the round's record band width and `cbFE` the forward records' base as the round sees
it.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec
open HoareUnloop3StepCells (widthE addrBand ppBand carryBand flagBand rail0Band rail1Band)

/-- The round's record band width `2*W3b*S`. -/
def bw2E : SExpr := ((SExpr.lit 2).mul (.var "W3b")).mul widthE

def dlogFullBand : Band :=
  .strided .q ((SExpr.var "dlogBase").add (.lit 1))
    (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul ((SExpr.var "W3a").mul (.var "w3")))).add
      (.lit 1)) (.lit 3)

def resWE : SExpr := .app "l3ResW" [.var "W3b", .var "w3", .var "ell"]

def resWBand : Band :=
  .strided .q ((SExpr.var "resBase").add (.lit 1))
    (((SExpr.var "resBase").add ((SExpr.lit 3).mul resWE)).add (.lit 1)) (.lit 3)

def roundBand : Band := .range .q (.var "cb") ((SExpr.var "cb").add bw2E)

def lkwE : SExpr :=
  (((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "w3"))).sub ((SExpr.lit 2).mul (.var "w3"))).sub
    (.lit 1)
def swE : SExpr :=
  (((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "w3"))).sub ((SExpr.lit 2).mul (.var "w3"))).add
    ((SExpr.lit 3).mul (.var "ell"))
def owE : SExpr := (((SExpr.var "W3b").mul swE).add (.var "ell")).add (.lit 1)
def cwfE : SExpr := ((lkwE.add (((SExpr.var "W3a").sub (.lit 2)).mul owE)).add (.var "ell")).add
  (.lit 1)
def l4sumE : SExpr :=
  ((((SExpr.lit 2).mul (((SExpr.lit 2).pow (.var "w4")).sub (.var "w4"))).add
    ((SExpr.lit 5).mul (.var "f"))).add ((SExpr.lit 2).pow ((SExpr.var "w4").fdiv (.lit 2)))).add
    ((SExpr.lit 2).pow ((SExpr.var "w4").sub ((SExpr.var "w4").fdiv (.lit 2))))
def l4wE : SExpr := (SExpr.var "W4").mul (l4sumE.sub (.var "w4"))

/-- The forward records' base as the round sees it. -/
def cbFE : SExpr := (((SExpr.var "cb").sub ((SExpr.var "u2").mul bw2E)).sub cwfE).sub l4wE

def recNE : SExpr := ((SExpr.var "W3a").sub (.lit 2)).mul (((SExpr.var "W3b").add (.var "ell")).add
  (.lit 1))

def recPosRE : SExpr :=
  .app "l3RecPos" [.var "t", .var "w3", .var "W3a", .var "W3b", .var "ell", .var "recBase", cbFE]

def recMapBand : Band := .mapped .q "t" recNE recPosRE

def oldAppE (u : SExpr) : SExpr := .app "l3Old" [u, .var "w3", .var "W3b", .var "i", .var "dlog"]
def uInE : SExpr := ((SExpr.var "W3a").sub (.lit 2)).sub (.var "u2")
def uOutE : SExpr := ((SExpr.var "W3a").sub (.lit 3)).sub (.var "u2")

def rdIdx : SExpr := (SExpr.var "z").add (((SExpr.lit 2).pow (.var "dim")).mul (.var "dlog"))

def rdInW : Writer :=
  (((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "dim"))).tensor
    (.ketE (.var "dlog") dlogFullBand)).tensor (.ketE (oldAppE uInE) resWBand)).tensor
    (.ketConst false addrBand)).tensor (.ketConst false ppBand)).tensor
    (.ketConst false rail0Band)).tensor (.ketConst false rail1Band)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor
    (.ketConst false roundBand)).tensor (.ketConst false slotBand)).tensor
    (.ketE (.var "rec") recMapBand)

def rdOutW : Writer :=
  (((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "cb"))).tensor
    (.ketE ((SExpr.var "z").shr ((SExpr.var "cb").add bw2E))
      (.range .q ((SExpr.var "cb").add bw2E) (.var "dim")))).tensor
    (.ketE (.var "dlog") dlogFullBand)).tensor (.ketE (oldAppE uOutE) resWBand)).tensor
    (.ketConst false addrBand)).tensor (.ketConst false ppBand)).tensor
    (.ketConst false rail0Band)).tensor (.ketConst false rail1Band)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor
    (.ketConst false slotBand)).tensor (.ketE (.var "rec") recMapBand)

def rdPhaseE : SExpr :=
  (SExpr.app "l3PhaseRound" [uOutE, .var "rec", .var "w3", .var "W3a", .var "W3b", .var "ell",
    .var "i", .var "dlog"]).add
    (.sum "k" (.var "W3b") (.app "bit" [.var "rec", (uOutE.mul (.var "W3b")).add (.var "k")]))

def rdSignE : SExpr := (SExpr.lit 1).neg.pow rdPhaseE

def rdFam (coef : SExpr) (W : Writer) : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (.sum "dlog"
    ((SExpr.lit 2).pow ((SExpr.var "W3a").mul (.var "w3"))) (.smul coef (.w W)))

def rdInKet : Ket := rdFam (.amp "α" rdIdx) rdInW
def rdOutKet : Ket := rdFam ((SExpr.amp "α" rdIdx).mul rdSignE) rdOutW

theorem rd_binders : draftRound.binders =
    [("i", some (.var "P")), ("rec", some ((SExpr.lit 2).pow recNE)), ("α", none)] := rfl
theorem rd_given : draftRound.given = none := rfl
theorem rd_assumes : draftRound.assumes = some { ket := rdInKet } := rfl
theorem rd_ensures : draftRound.ensures = some { ket := rdOutKet } := rfl

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
