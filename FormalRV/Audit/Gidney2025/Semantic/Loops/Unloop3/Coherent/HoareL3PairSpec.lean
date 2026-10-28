import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3HalfCells
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepRow
import FormalRV.QParamSpec.Congr.DefEnvHoldsCongr

/-!
# Coherent loop-3 pair rows and the gUnloop3HalfA row as writers

This module parses the approved coherent loop-3 pair rows from the source and spells the syntax of the
`gUnloop3HalfA` row as writers, pinned to the parse by `rfl` (`ha_binders`, `ha_given`, `ha_assumes`,
`ha_ensures`, `ha_requires`). `tabAddr`, `ventLaw` and `tripTables` spell one trip's table laws as every row
writes them, and `stepReqE` with `step_requires` spells the reverse step's parsed `requires` with the same
tables.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec
open HoareUnloop3StepCells (widthE addrBand carryBand flagBand rail0Band rail1Band)
open HoareUnloop3HalfCells (jS slotAS blockBody)

qparmspec_def draftHA from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gUnloop3HalfA"
qparmspec_def draftVent from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "ventCorrectAt"
qparmspec_defs l3Defs from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog"

/-- The parsed `bit(e, k)` define of `l3Defs`. -/
theorem bit_l3 : l3Defs.find? (fun p ↦ p.1 == "bit") =
    some ("bit", { params := ["e", "k"], body := .mod (.shr (.var "e") (.var "k")) (.lit 2) }) :=
  rfl

/-! ### `gUnloop3HalfA`: the parsed writers -/

def pow2E : SExpr := (SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "w3"))

/-- The half's record-band end `cb + W3b * S`. -/
def halfEndE : SExpr := (SExpr.var "cb").add ((SExpr.var "W3b").mul widthE)

def dlogWinBand : Band :=
  .strided .q (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul (jS.mul (.var "w3")))).add (.lit 1))
    (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul
      (((SExpr.var "W3a").sub (.var "u2")).mul (.var "w3")))).add (.lit 1)) (.lit 3)

def resBand : Band :=
  .strided .q ((SExpr.var "resBase").add (.lit 1))
    (((SExpr.var "resBase").add ((SExpr.lit 3).mul ((SExpr.var "W3b").mul (.var "w3")))).add
      (.lit 1)) (.lit 3)

def halfBand : Band := .range .q (.var "cb") halfEndE
def slotBand : Band := .one .q slotAS

/-- HalfA's table base `tOff + 2*((W3a-1-u2)*(2*W3b))*2^(2*w3)`. -/
def tAE : SExpr :=
  (SExpr.var "tOff").add (((SExpr.lit 2).mul (jS.mul ((SExpr.lit 2).mul (.var "W3b")))).mul pow2E)

def accE : SExpr :=
  .app "u3Acc" [.var "W3b", .var "w3", .var "ell", .var "modulus", .var "W3b", tAE, .lit 0,
    .var "x", .var "r"]

def haIdx : SExpr :=
  (SExpr.var "z").add (((SExpr.lit 2).pow (.var "dim")).mul
    ((SExpr.var "x").add (((SExpr.lit 2).pow (.var "w3")).mul (.var "r"))))

def haFam (w : Writer) : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (.sum "x" ((SExpr.lit 2).pow (.var "w3"))
    (.sum "r" ((SExpr.lit 2).pow ((SExpr.var "W3b").mul (.var "w3")))
      (.smul (.amp "α" haIdx) (.w w))))

def haInW : Writer :=
  ((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "dim"))).tensor
    (.ketE (.var "x") dlogWinBand)).tensor (.ketE (.var "r") resBand)).tensor
    (.ketConst false addrBand)).tensor (.ketConst false HoareLoop3StepWriters.productBand)).tensor
    (.ketConst false rail0Band)).tensor (.ketConst false rail1Band)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor
    (.ketConst false halfBand)).tensor (.ketConst false slotBand)

def haOutW : Writer :=
  ((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "cb"))).tensor
    (.ketE ((SExpr.var "z").shr halfEndE) (.range .q halfEndE (.var "dim")))).tensor
    (.ketE (.var "x") dlogWinBand)).tensor (.ketE (.var "r") resBand)).tensor
    (.ketConst false addrBand)).tensor (.ketConst false HoareLoop3StepWriters.productBand)).tensor
    (.ketConst false rail0Band)).tensor (.ketE accE rail1Band)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor
    (.ketConst false slotBand)

def haInKet : Ket := haFam haInW
def haOutKet : Ket := haFam haOutW

theorem ha_binders : draftHA.binders = [("α", none)] := rfl
theorem ha_given : draftHA.given = none := rfl
theorem ha_assumes : draftHA.assumes = some { ket := haInKet } := rfl
theorem ha_ensures : draftHA.ensures = some { ket := haOutKet } := rfl

/-! ### `gUnloop3HalfA`: the parsed `requires` -/

def lkApp (te : SExpr) : SExpr :=
  .app "lookupVal" [(SExpr.lit 2).mul (.var "w3"), (SExpr.var "ell").add (.lit 1), te, .var "addr"]

def modLe : SProp' := .cmp .le (.var "modulus") ((SExpr.lit 2).pow (.var "ell"))

def pow2L : SExpr := (SExpr.lit 2).pow ((SExpr.var "ell").add (.lit 1))

/-- One table's lookup law at table base `te`, as every row writes it. -/
def tabAddr (te : SExpr) : SProp' :=
  .allLt "addr" pow2E (.and (.cmp .lt (lkApp (te.add pow2E)) (.var "modulus"))
    (.cmp .eq (lkApp te)
      ((pow2L.sub ((SExpr.var "modulus").sub (lkApp (te.add pow2E)))).mod pow2L)))

/-- One table's vent law at table base `te`, as every row writes it. -/
def ventLaw (te : SExpr) : SProp' :=
  .allLt "cube" (.lit 2) (.allLt "b" ((SExpr.var "ell").add (.lit 1))
    (.allLt "mL" ((SExpr.lit 2).pow (.var "w3")) (.allLt "mH" ((SExpr.lit 2).pow (.var "w3"))
      (.cmp .eq
        (.app "bit" [.idx "Tbar" (((((te.add ((SExpr.var "cube").mul pow2E)).mul (.lit 4096)).add
          ((SExpr.var "b").mul ((SExpr.lit 2).pow (.var "w3")))).add (.var "mL"))), .var "mH"])
        (.app "bit" [.idx "Tanf" (((te.add ((SExpr.var "cube").mul pow2E)).add (.var "mL")).add
          (((SExpr.lit 2).pow (.var "w3")).mul (.var "mH"))), .var "b"])))))

def tripTEA : SExpr :=
  (SExpr.var "tOff").add (((SExpr.lit 2).mul
    (((((jS.mul ((SExpr.lit 2).mul (.var "W3b"))).add (.var "W3b"))).sub (.lit 1)).sub
      (.var "k2"))).mul pow2E)

def tripTEB : SExpr :=
  (SExpr.var "tOff").add (((SExpr.lit 2).mul
    ((((((jS.mul ((SExpr.lit 2).mul (.var "W3b"))).add (.var "W3b")).add (.var "W3b"))).sub
      (.lit 1)).sub (.var "k2"))).mul pow2E)

/-- Both tables of one trip, as the half's second `∀ k2` block spells them. -/
def tripTables : SProp' :=
  .and modLe (.and (tabAddr tripTEA) (.and (ventLaw tripTEA)
    (.and modLe (.and (tabAddr tripTEB) (ventLaw tripTEB)))))

theorem ha_requires : draftHA.requires =
    .and (.cmp .lt (.lit 0) (.var "W3b"))
      (.and (.allLt "k2" (.var "W3b") (blockBody false (.var "cb")))
        (.allLt "k2" (.var "W3b") tripTables)) := rfl

/-! ### The step row's `requires`, spelled with the same table laws -/

def leS (a b : SExpr) : SProp' := .cmp .le a b

/-- The reverse step's parsed `requires`: its layout, its modulus bound and its two table laws. -/
def stepReqE : SProp' :=
  .and (leS (.lit 2) (.var "ell")) (.and (.cmp .lt (.lit 0) (.var "w3"))
  (.and (leS (.lit 2) (.var "modulus")) (.and (leS (.lit 2) (.var "j"))
  (.and (.cmp .lt (.var "k") (.var "W3b")) (.and (leS widthE (.var "rOff"))
  (.and (leS (.var "dlogBase") (.var "helpBase"))
  (.and (leS ((SExpr.var "helpBase").add ((SExpr.lit 3).mul ((SExpr.var "ell").add (.lit 2))))
    (.var "addrBase"))
  (.and (leS ((SExpr.var "addrBase").add ((SExpr.lit 2).mul (.var "w3"))) (.var "ppBase"))
  (.and (leS ((SExpr.var "ppBase").add pow2E) (.var "dim"))
  (.and (leS HoareUnloop3StepCells.cbWidthE (.var "recTop"))
  (.and (.cmp .lt ((SExpr.var "cb").add (.var "rOff")) (.var "recTop"))
  (.and (leS ((SExpr.var "dlogBase").add (((SExpr.lit 3).mul ((SExpr.var "j").add (.lit 1))).mul
    (.var "w3"))) (.var "resBase"))
  (.and (leS ((SExpr.var "resBase").add (((SExpr.lit 3).mul ((SExpr.var "k").add (.lit 1))).mul
    (.var "w3"))) (.var "helpBase"))
  (.and (leS ((SExpr.var "ppBase").add pow2E) (.var "top"))
  (.and (leS (.var "top") (.var "cb"))
  (.and (leS (.var "recTop") (.var "dim"))
  (.and modLe (.and (tabAddr (.var "tOff")) (ventLaw (.var "tOff"))))))))))))))))))))

theorem step_requires : ResourceProof.gU3SReq.requires = stepReqE := rfl

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
