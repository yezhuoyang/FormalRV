import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3StateCore
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Contract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3StepValue

/-!
# Common third-step writer algebra

This module defines the common third-step writer algebra, independent of the source assertion shape: the bands
`controlBand`, `helperBand`, `addressBand`, `productBand` and `recordBand`, the flag `flagExpr`, and the
writers `common`, `input` and `output`. `control_wires`, `helper_wires`, `common_mem`, `records_cells` and
`input_mem` read their wires and cells.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3StepWriters

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop1CopyCells (wordCells)
open HoareLoop3State
open HoareLoop1Contract (range_zero range_word)
open HoareLoop3StepValue (resultExpr)

def controlBand (upper : Bool) : Band :=
  let base := if upper then "dlogBase" else "resBase"
  let index := if upper then "j" else "k"
  .strided .q (.add (.add (.var base) (.mul (.lit 3) (.mul (.var index) (.var "w3"))))
    (.lit 1))
    (.add (.add (.var base) (.mul (.lit 3) (.mul (.add (.var index) (.lit 1)) (.var "w3"))))
      (.lit 1)) (.lit 3)

def helperBand (r : Nat) : Band :=
  .strided .q (if r = 0 then .var "helpBase" else .add (.var "helpBase") (.lit r))
    (if r = 0 then .add (.var "helpBase") (.mul (.lit 3) (.add (.var "ell") (.lit 1))) else
      .add (.add (.var "helpBase") (.mul (.lit 3) (.add (.var "ell") (.lit 1)))) (.lit r))
    (.lit 3)

def flagExpr : SExpr := .add
  (.add (.var "helpBase") (.mul (.lit 3) (.add (.var "ell") (.lit 1)))) (.lit 2)
def addressBand : Band := .range .q (.var "addrBase")
  (.add (.var "addrBase") (.mul (.lit 2) (.var "w3")))
def productBand : Band := .range .q (.var "ppBase")
  (.add (.var "ppBase") (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))))
def recordBand : Band := .range .q (.var "cb")
  (.add (.sub (.add (.var "cb") (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))))
    (.mul (.lit 2) (.var "w3"))) (.mul (.lit 3) (.var "ell")))

def common (e : SExpr) : Writer :=
  (((((((Writer.ketE (.var "x") (controlBand true)).tensor
    (.ketE (.var "y") (controlBand false))).tensor (.ketE (.var "addr") addressBand)).tensor
    (.ketConst false productBand)).tensor (.ketConst false (helperBand 0))).tensor
    (.ketE e (helperBand 1))).tensor (.ketConst false (helperBand 2))).tensor
    (.ketConst false (.one .q flagExpr))
def input : Writer := ((common (.var "b")).tensor (.ketConst false recordBand)).tensor
  (.ketConst false (.one .q (.var "rslot")))
def output : Writer := common resultExpr

theorem control_wires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (upper : Bool) :
    Band.wires gDefs F c (controlBand upper) =
      strideWires (v (if upper then "dlogBase" else "resBase") +
        3 * (v (if upper then "j" else "k") * v "w3") + 1) 3 (v "w3") := by
  let base := if upper then "dlogBase" else "resBase"
  let index := if upper then "j" else "k"
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have hlo := evalF_add_nat gDefs F c _ _ _ 1 (evalF_add_nat _ _ _ _ _ _ _ (vv base)
    (evalF_mul_nat _ _ _ _ _ 3 _ (evalF_lit_any _ _ _ _)
      (evalF_mul_nat _ _ _ _ _ _ _ (vv index) (vv "w3")))) (evalF_lit_any _ _ _ _)
  have hhi := evalF_add_nat gDefs F c _ _ _ 1 (evalF_add_nat _ _ _ _ _ _ _ (vv base)
    (evalF_mul_nat _ _ _ _ _ 3 _ (evalF_lit_any _ _ _ _)
      (evalF_mul_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ 1 (vv index) (evalF_lit_any _ _ _ _)) (vv "w3"))))
    (evalF_lit_any _ _ _ _)
  rw [controlBand, wires_strided_q _ _ _ _ _ _ _ _ 3 hlo hhi
    (evalF_lit_any _ _ _ _) (by decide)]
  have he : v base + 3 * ((v index + 1) * v "w3") + 1 -
      (v base + 3 * (v index * v "w3") + 1) = 3 * v "w3" := by
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega
  rw [he, stride_cells _ _ (by decide)]

theorem helper_wires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (r : Nat) :
    Band.wires gDefs F c (helperBand r) =
      strideWires (v "helpBase" + r) 3 (v "ell" + 1) := by
  have hlo : SExpr.evalF gDefs F c
      (if r = 0 then .var "helpBase" else .add (.var "helpBase") (.lit r)) =
      ((v "helpBase" + r : Nat) : ℂ) := by
    by_cases hr : r = 0 <;> simp [hr, evalF_var_any, evalF_lit_any, evalF_add_any, hv,
      Nat.cast_add]
  have hhi : SExpr.evalF gDefs F c
      (if r = 0 then .add (.var "helpBase") (.mul (.lit 3) (.add (.var "ell") (.lit 1))) else
        .add (.add (.var "helpBase") (.mul (.lit 3) (.add (.var "ell") (.lit 1)))) (.lit r)) =
      ((v "helpBase" + r + 3 * (v "ell" + 1) : Nat) : ℂ) := by
    by_cases hr : r = 0 <;> simp [hr, evalF_var_any, evalF_lit_any, evalF_add_any,
      evalF_mul_any, hv, Nat.cast_add, Nat.cast_mul, add_assoc, add_comm]
  rw [helperBand, wires_strided_q _ _ _ _ _ _ _ _ 3 hlo hhi
    (evalF_lit_any _ _ _ _) (by decide), Nat.add_sub_cancel_left, stride_cells _ _ (by decide)]

theorem helper_zero (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (r : Nat) :
    writerCells gDefs F c (.ketConst false (helperBand r)) =
      wordCells (v "helpBase" + r) 3 (v "ell" + 1) 0 := by
  rw [cellsEq_ketConst_stride _ _ _ _ _ _ _ _ (helper_wires F c v hv r)]
  simp only [wordCells, Nat.zero_testBit]

theorem common_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (e : SExpr) (b : Nat)
    (he : SExpr.evalF gDefs F c e = (b : ℂ)) (p : Nat × Bool) :
    p ∈ writerCells gDefs F c (common e) ↔
      p ∈ state v false (v "x") (v "y") (v "addr") b := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have va := evalF_mul_nat gDefs F c _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (vv "w3")
  have hw := evalF_add_nat gDefs F c _ _ (v "ell") 1 (vv "ell") (evalF_lit_any _ _ _ _)
  have ha := range_word F c _ _ _ (v "addr") (v "addrBase")
    (v "addrBase" + 2 * v "w3") (vv "addr") (vv "addrBase")
    (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase") va)
  have hp := range_zero F c _ _ (v "ppBase") (v "ppBase" + 2 ^ (2 * v "w3"))
    (vv "ppBase") (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase")
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) va))
  simp only [common, writerCells_tensor, addressBand, productBand, flagExpr]
  rw [cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (control_wires F c v hv true)
      (valN_toN (vv "x")),
    cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (control_wires F c v hv false)
      (valN_toN (vv "y")), ha, hp, helper_zero F c v hv 0,
    cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (helper_wires F c v hv 1) (valN_toN he),
    helper_zero F c v hv 2,
    cellsEq_ketConst_one _ _ _ _ _ _ (wires_one_q _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ 2 (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
        (evalF_mul_nat _ _ _ _ _ 3 _ (evalF_lit_any _ _ _ _) hw)) (evalF_lit_any _ _ _ _)))]
  simp only [state, data, rider, registers, controls, address, products,
    HoareModAddBackPlacement.output, HoareModAddBackPlacement.data, HoareAddNoCarry.dataCellsAt,
    HoareAddNoCarry.dataCells, HoareAddNoCarry.rail, wordCells, zeroBandCells,
    ModAddBackRow.flagW, List.map_append, List.map_map, Function.comp_def,
    List.mem_append, List.mem_cons, List.not_mem_nil, Bool.false_eq_true, ite_false,
    ite_true, List.append_nil, Nat.add_sub_cancel_left, Nat.one_mul, Nat.add_zero,
    Nat.zero_add, Nat.zero_testBit, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  tauto

theorem records_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    writerCells gDefs F c (.ketConst false recordBand) =
      zeroBandCells (v "cb") (recordCount v) := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have va := evalF_mul_nat gDefs F c _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (vv "w3")
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hh := evalF_add_nat gDefs F c _ _ _ _
    (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "cb")
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) va)) va (by omega))
    (evalF_mul_nat _ _ _ _ _ 3 _ (evalF_lit_any _ _ _ _) (vv "ell"))
  rw [recordBand, range_zero F c _ _ _ _ (vv "cb") hh]
  congr 1
  unfold recordCount
  omega

theorem input_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (p : Nat × Bool) :
    p ∈ writerCells gDefs F c input ↔
      p ∈ state v true (v "x") (v "y") (v "addr") (v "b") := by
  simp only [input, writerCells_tensor]
  rw [records_cells F c v hv, cellsEq_ketConst_one _ _ _ _ _ _
    (wires_one_q _ _ _ _ _ (valN_var _ _ _ _ _ (hv "rslot")))]
  simp only [List.mem_append]
  rw [common_mem F c v hv _ (v "b") (valN_var _ _ _ _ _ (hv "b"))]
  simp only [state, records, Bool.false_eq_true, ite_false, ite_true, List.append_nil,
    List.mem_append]
  tauto

#verify_clean common_mem
#verify_clean input_mem

end FormalRV.Audit.Gidney2025.HoareLoop3StepWriters
