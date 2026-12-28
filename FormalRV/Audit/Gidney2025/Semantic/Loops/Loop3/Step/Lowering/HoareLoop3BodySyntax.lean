import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3Arguments
import FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupTableSyntax

/-!
# Parsed body and vent syntax of the step

This module extracts the step's parsed body and vent syntax, independent of semantic and cost
proofs. In `HoareLoop3BodyVentLowering` it names the parsed body, the vent statement and its cell
(`source_shape`) and the vent's values `values`; in `HoareLoop3BodyLowering` it names the body's
statements (`copyS`, `productS`, `tableS`, `subtractS`, `readoutS`, `ventS`, `releaseS`, `backS`)
and proves `body_shape`, the body as their sequence.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025

open ResourceProof (gGadgets)
open FormalRV.QParam FormalRV.QParam.GateLang
open TableLoop (tblLoopCirc)

namespace HoareLoop3BodyVentLowering

def body : Circ := match GadgetEnv.find gGadgets "gLoop3Step" with
  | some d => d.body
  | none => .skip

def statement : Circ := match body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq t _)))))) => t
  | _ => .skip

def cell : Circ :=
  .ite (.testBit (.idx "Tanf" (.add (.var "tOff") (.var "S"))) (.var "b"))
    (.Rz (.add (.var "ppBase") (.var "S")) (.lit 0)) .skip

theorem source_shape : statement =
    .forRange "b" (.lit 0) (.add (.var "ell") (.lit 1))
      (.cif (.add (.add (.var "cb") (.var "ell")) (.var "b"))
        (.forRange "S" (.lit 0) (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))) cell)) := rfl

def values (v : String → Nat) : String → Nat
  | "w1" => 2 * v "w3"
  | "D" => v "ell" + 1
  | "dlogBase" => v "helpBase"
  | s => v s

#verify_clean source_shape

end HoareLoop3BodyVentLowering

namespace HoareLoop3BodyLowering

def body : Circ := match GadgetEnv.find gGadgets "gLoop3Step" with
  | some d => d.body
  | none => .skip

def copyS (high : Bool) : Circ := .call "cxCascade" (HoareLoop3CopyContract.args high) .idM
def kE : GExpr := .mul (.lit 2) (.var "w3")
def widthE : GExpr := .add (.var "ell") (.lit 1)
def productS : Circ := .call "powerProduct" [kE, .var "addrBase", .var "ppBase"] .idM
def tableS : Circ :=
  tblLoopCirc kE widthE (.var "ppBase") (.var "helpBase") (.lit 3) (.var "tOff")
def subtractS : Circ :=
  .embed (.var "helpBase") (.call "gidneyModAddSub" [.var "ell", .var "cb"] .idM)
def readoutS : Circ := .call "mxDescending"
  [widthE, .var "helpBase", .lit 3, .add (.var "cb") (.var "ell")] .idM
def ventS : Circ := HoareLoop3BodyVentLowering.statement
def releaseE : GExpr := .add (.add (.var "cb") (.mul (.lit 2) (.var "ell"))) (.lit 1)
def releaseS : Circ :=
  .call "powerProductRelease" [kE, .var "addrBase", .var "ppBase", releaseE] .idM
def backE : GExpr := .add
  (.sub (.add (.var "cb") (.pow (.lit 2) kE)) kE) (.mul (.lit 2) (.var "ell"))
def backArgs : List GExpr :=
  [.var "ell", .var "modulus", .sub (.var "rslot") backE, backE]
def backS : Circ := .embed (.var "helpBase") (.call "gidneyModAddBackRec" backArgs .idM)

theorem body_shape : body = (copyS true ⨾ copyS false ⨾ productS ⨾ tableS ⨾ subtractS ⨾
    readoutS ⨾ ventS ⨾ releaseS ⨾ backS ⨾ copyS false ⨾ copyS true) := rfl

#verify_clean body_shape

end HoareLoop3BodyLowering

end FormalRV.Audit.Gidney2025
