import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3InitFrame
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Contract

/-!
# Basis gLoop3 input writer

This module decodes the basis `gLoop3` input writer `input` (the basis-state form of the `gLoop3` input, not
the coherent row's `assumes`) and feeds its initialized resources into the proved first three calls. No
initial-state handoff is assumed. `firstEndExpr`, `stepExpr`, `roundExpr`, `localEndExpr` and `exponentBand`
spell its bands, and `input_cells` gives its cells.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3Input

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open ResourceProof (gDefs gGadgets)
open HoareLoop3RecordGuard (loopRow)
open HoareLoop3Layout (Layout firstSize localEnd roundSize stepSize)
open HoareLoop3InitState
open HoareLoop3InitFrame
open HoareLoop1CopyCells (wordCells)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

def firstEndExpr : SExpr := .sub (.sub (.add (.var "cb")
  (.pow (.lit 2) (.mul (.lit 2) (.var "w3")))) (.mul (.lit 2) (.var "w3"))) (.lit 1)
def stepExpr : SExpr := .add
  (.sub (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))) (.mul (.lit 2) (.var "w3")))
  (.mul (.lit 3) (.var "ell"))
def roundExpr : SExpr := .add (.add (.mul (.var "W3b") stepExpr) (.var "ell")) (.lit 1)
def localEndExpr : SExpr := .add (.add (.add firstEndExpr
  (.mul (.sub (.var "W3a") (.lit 2)) roundExpr)) (.var "ell")) (.lit 1)
def exponentBand : Band := .strided .q (.add (.var "dlogBase") (.lit 1))
  (.add (.add (.var "dlogBase") (.mul (.lit 3) (.var "D"))) (.lit 1)) (.lit 3)
def input : Writer :=
  ((((((Writer.ketConst false (.range .q (.var "resBase") (.var "helpBase"))).tensor
    (.ketConst false (.range .q (.var "helpBase") (.var "addrBase")))).tensor
    (.ketConst false (.range .q (.var "addrBase")
      (.add (.var "addrBase") (.mul (.lit 2) (.var "w3")))))).tensor
    (.ketConst false (.range .q (.var "ppBase")
      (.add (.var "ppBase") (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))))))).tensor
    (.ketE (.var "dlog") exponentBand)).tensor
    (.ketConst false (.range .q (.var "cb") localEndExpr))).tensor
    (.ketConst false (.range .q (.var "recBase")
      (.add (.var "recBase") (.mul (.sub (.var "W3a") (.lit 2)) (.var "W3b")))))

theorem local_end_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hwa : 2 ≤ v "W3a") :
    SExpr.evalF gDefs F c localEndExpr = (localEnd v : ℂ) := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have vn := evalF_mul_nat gDefs F c _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (vv "w3")
  have vp := valN_pow gDefs F c _ _ 2 _ (evalF_lit_any _ _ _ _) vn
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  have ve := valN_sub gDefs F c _ _ _ 1
    (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "cb") vp) vn (by omega))
    (evalF_lit_any _ _ _ _) (by omega)
  have e : v "cb" + 2 ^ (2 * v "w3") - 2 * v "w3" - 1 =
      v "cb" + firstSize v := by unfold firstSize; omega
  rw [e] at ve
  have vs := evalF_add_nat gDefs F c _ _ _ _ (valN_sub _ _ _ _ _ _ _ vp vn (by omega))
    (evalF_mul_nat _ _ _ _ _ 3 _ (evalF_lit_any _ _ _ _) (vv "ell"))
  have vr := evalF_add_nat gDefs F c _ _ _ 1
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") vs) (vv "ell"))
    (evalF_lit_any _ _ _ _)
  have va := valN_sub gDefs F c _ _ _ 2 (vv "W3a") (evalF_lit_any _ _ _ _) hwa
  exact evalF_add_nat gDefs F c _ _ _ 1
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ ve
      (evalF_mul_nat _ _ _ _ _ _ _ va vr)) (vv "ell")) (evalF_lit_any _ _ _ _)

theorem input_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hwa : 2 ≤ v "W3a") :
    writerCells gDefs F c input = inputCells v (v "dlog") := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have vz (L H : SExpr) (lo hi : Nat)
      (hl : SExpr.evalF gDefs F c L = (lo : ℂ))
      (hh : SExpr.evalF gDefs F c H = (hi : ℂ)) :
      writerCells gDefs F c (.ketConst false (.range .q L H)) = zeros lo hi := by
    rw [HoareLoop1Contract.range_zero _ _ _ _ _ _ hl hh]
    simp only [zeroBandCells, zeros, wordCells, Nat.zero_testBit, Nat.one_mul]
  have va := evalF_mul_nat gDefs F c _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (vv "w3")
  have he : Band.wires gDefs F c exponentBand =
      strideWires (v "dlogBase" + 1) 3 (v "D") := by
    rw [exponentBand, wires_strided_q _ _ _ _ _ _ _ _ 3
      (evalF_add_nat _ _ _ _ _ _ 1 (vv "dlogBase") (evalF_lit_any _ _ _ _))
      (evalF_add_nat _ _ _ _ _ _ 1 (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase")
        (evalF_mul_nat _ _ _ _ _ 3 _ (evalF_lit_any _ _ _ _) (vv "D"))) (evalF_lit_any _ _ _ _))
      (evalF_lit_any _ _ _ _) (by decide)]
    rw [show v "dlogBase" + 3 * v "D" + 1 - (v "dlogBase" + 1) = 3 * v "D" by omega,
      stride_cells _ _ (by decide)]
  simp only [input, writerCells_tensor]
  rw [vz _ _ _ _ (vv "resBase") (vv "helpBase"),
    vz _ _ _ _ (vv "helpBase") (vv "addrBase"),
    vz _ _ _ _ (vv "addrBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase") va),
    vz _ _ _ _ (vv "ppBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase")
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) va)),
    cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ he (valN_toN (vv "dlog")),
    vz _ _ _ _ (vv "cb") (local_end_value F c v hv hwa),
    vz _ _ _ _ (vv "recBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "recBase")
      (evalF_mul_nat _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ 2 (vv "W3a") (evalF_lit_any _ _ _ _) hwa) (vv "W3b")))]
  simp only [inputCells, zeros, address, products, exponent, wordCells, Nat.add_sub_cancel_left]


#verify_clean local_end_value
#verify_clean input_cells

end FormalRV.Audit.Gidney2025.HoareLoop3Input
