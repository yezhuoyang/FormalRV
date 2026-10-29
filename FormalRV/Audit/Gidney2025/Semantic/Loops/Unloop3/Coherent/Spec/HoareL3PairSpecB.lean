import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Spec.HoareL3PairSpec

/-!
# Coherent gUnloop3HalfB row as writers

This module parses the coherent `gUnloop3HalfB` row from the source, with the forward saved bits as the record
binder `ms`, named on both sides, and pins its writers to the parse by `rfl` (`hb_binders`, `hb_given`,
`hb_assumes`, `hb_ensures`, `hb_requires`). `savedBandB` is the half's saved band and `tBE` its table base.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec
open HoareUnloop3StepCells (widthE addrBand carryBand flagBand rail0Band rail1Band)
open HoareUnloop3HalfCells (jS kS blockBody)

qparmspec_def draftHB from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gUnloop3HalfB"

/-- The half's saved band `[recBase + (W3a-3-u2)*W3b, recBase + (W3a-2-u2)*W3b)`. -/
def savedBandB : Band :=
  .range .q ((SExpr.var "recBase").add ((((SExpr.var "W3a").sub (.lit 3)).sub
      (.var "u2")).mul (.var "W3b")))
    ((SExpr.var "recBase").add ((((SExpr.var "W3a").sub (.lit 2)).sub
      (.var "u2")).mul (.var "W3b")))

/-- HalfB's table base `tOff + 2*((W3a-1-u2)*(2*W3b) + W3b)*2^(2*w3)`. -/
def tBE : SExpr :=
  (SExpr.var "tOff").add (((SExpr.lit 2).mul
    ((jS.mul ((SExpr.lit 2).mul (.var "W3b"))).add (.var "W3b"))).mul pow2E)

def accBE : SExpr :=
  .app "u3Acc" [.var "W3b", .var "w3", .var "ell", .var "modulus", .var "W3b", tBE, .var "a",
    .var "x", .var "r"]

def wrapBE : SExpr :=
  .app "u3Wrap" [.var "k2", .var "w3", .var "ell", .var "modulus", .var "W3b", tBE, .var "a",
    .var "x", .var "r"]

def signBE : SExpr :=
  (SExpr.lit 1).neg.pow (.sum "k2" (.var "W3b")
    ((SExpr.app "bit" [.var "ms", kS]).mul wrapBE))

def hbIdx : SExpr :=
  (SExpr.var "z").add (((SExpr.lit 2).pow (.var "dim")).mul
    ((SExpr.var "x").add (((SExpr.lit 2).pow (.var "w3")).mul
      ((SExpr.var "r").add (((SExpr.lit 2).pow ((SExpr.var "W3b").mul (.var "w3"))).mul
        (.var "a"))))))

def hbFam (body : Ket) : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (.sum "x" ((SExpr.lit 2).pow (.var "w3"))
    (.sum "r" ((SExpr.lit 2).pow ((SExpr.var "W3b").mul (.var "w3")))
      (.sum "a" (.var "modulus") (.smul (.amp "α" hbIdx) body))))

def hbInW : Writer :=
  ((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "dim"))).tensor
    (.ketE (.var "x") dlogWinBand)).tensor (.ketE (.var "r") resBand)).tensor
    (.ketConst false addrBand)).tensor (.ketConst false HoareLoop3StepWriters.productBand)).tensor
    (.ketConst false rail0Band)).tensor (.ketE (.var "a") rail1Band)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor
    (.ketConst false halfBand)).tensor (.ketE (.var "ms") savedBandB)

def hbOutW : Writer :=
  ((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "cb"))).tensor
    (.ketE ((SExpr.var "z").shr halfEndE) (.range .q halfEndE (.var "dim")))).tensor
    (.ketE (.var "x") dlogWinBand)).tensor (.ketE (.var "r") resBand)).tensor
    (.ketConst false addrBand)).tensor (.ketConst false HoareLoop3StepWriters.productBand)).tensor
    (.ketConst false rail0Band)).tensor (.ketE accBE rail1Band)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor
    (.ketE (.var "ms") savedBandB)

def hbInKet : Ket := hbFam (.w hbInW)
def hbOutKet : Ket := hbFam (.smul signBE (.w hbOutW))

theorem hb_binders :
    draftHB.binders = [("ms", some ((SExpr.lit 2).pow (.var "W3b"))), ("α", none)] := rfl
theorem hb_given : draftHB.given = none := rfl
theorem hb_assumes : draftHB.assumes = some { ket := hbInKet } := rfl
theorem hb_ensures : draftHB.ensures = some { ket := hbOutKet } := rfl

theorem hb_requires : draftHB.requires =
    .and (.cmp .lt (.lit 0) (.var "W3b"))
      (.and (.allLt "k2" (.var "W3b") (blockBody true (.var "cb")))
        (.allLt "k2" (.var "W3b") tripTables)) := rfl

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
