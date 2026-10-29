import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareModAddBackChain
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.ModAddSub.HoareModAddSub

/-!
# Parsed add-back row: data writers and lowering

This module states the parsed add-back row's data: the flag, slot and result expressions (`flagExpr`,
`slotExpr`, `resultExpr`), the writers (`dataWriter`, `input`, `output`) and their cells (`data_cells`,
`input_cells`, with `flag_value` and `result_value`), the call `call` and its lowering `lower`, and
`child_coverage`. The source proof is downstream.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareModAddBackSource

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open ResourceProof (gDefs gGadgets)
open HoareModAddSub (band width width_value band_wires)
open HoareModAddBackChain (Layout command result wrap)
open ModAddBackRow (flagW)

qparmspec_def row from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gidneyModAddBackRec"

def flagExpr : SExpr := .add (.mul (.lit 3) width) (.lit 2)
def slotExpr : SExpr := .add (.var "cb") (.var "rOff")
def resultExpr : SExpr := .mod
  (.add (.var "b") (.mul (.app "bit" [.var "b", .var "bits"]) (.var "p")))
  (.pow (.lit 2) width)
def dataWriter (e : SExpr) : Writer :=
  .tensor (.tensor (.tensor (.ketConst false (.one .q flagExpr))
    (.ketConst false (band 0))) (.ketE e (band 1))) (.ketConst false (band 2))
def input : Writer := .tensor (.tensor (dataWriter (.var "b"))
  (.ketConst false (.range .q (.var "cb") (.add (.var "cb") (.var "bits")))))
  (.ketConst false (.one .q slotExpr))
def output : Writer := dataWriter resultExpr

theorem flag_value (F bits : Nat) (c : Ctx) (hw : c.lookupVar "bits" = (bits : ℂ)) :
    SExpr.evalF gDefs F c flagExpr = (flagW bits : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ 2
    (evalF_mul_nat _ _ _ _ _ 3 (bits+1) (evalF_lit_any _ _ _ _) (width_value F bits c hw))
    (evalF_lit_any _ _ _ _)

theorem data_cells (F bits b : Nat) (c : Ctx) (e : SExpr)
    (hw : c.lookupVar "bits" = (bits : ℂ)) (he : SExpr.evalF gDefs F c e = (b : ℂ)) :
    writerCells gDefs F c (dataWriter e) = HoareModAddBackChain.output bits b := by
  rw [dataWriter, writerCells_tensor, writerCells_tensor, writerCells_tensor,
    cellsEq_ketConst_one _ _ _ _ _ _ (wires_one_q _ _ _ _ _ (flag_value F bits c hw)),
    cellsEq_ketConst_stride _ _ _ _ _ _ _ _ (band_wires F bits 0 c hw),
    cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (band_wires F bits 1 c hw) (valN_toN he),
    cellsEq_ketConst_stride _ _ _ _ _ _ _ _ (band_wires F bits 2 c hw)]
  simp only [HoareModAddBackChain.output, HoareModAddBackChain.data,
    HoareAddNoCarry.dataCells, HoareAddNoCarry.rail, Nat.zero_testBit,
    List.nil_append, List.cons_append, List.append_assoc, Nat.add_comm]

theorem input_cells (F bits cb rOff b : Nat) (c : Ctx)
    (hw : c.lookupVar "bits" = (bits : ℂ)) (hc : c.lookupVar "cb" = (cb : ℂ))
    (hr : c.lookupVar "rOff" = (rOff : ℂ)) (hb : c.lookupVar "b" = (b : ℂ)) :
    writerCells gDefs F c input = HoareModAddBackChain.input bits cb rOff b := by
  have hrec := wires_range_q gDefs F c (.var "cb") (.add (.var "cb") (.var "bits"))
    cb (cb+bits) (valN_var _ _ _ _ _ hc)
    (evalF_add_nat _ _ _ _ _ cb bits (valN_var _ _ _ _ _ hc) (valN_var _ _ _ _ _ hw))
  simp only [Nat.add_sub_cancel_left] at hrec
  rw [input, writerCells_tensor, writerCells_tensor,
    data_cells F bits b c _ hw (valN_var _ _ _ _ _ hb),
    cellsEq_ketConst_stride _ _ _ _ _ _ _ _ hrec, slotExpr,
    cellsEq_ketConst_one _ _ _ _ _ _ (wires_one_q _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ cb rOff (valN_var _ _ _ _ _ hc) (valN_var _ _ _ _ _ hr)))]
  simp only [HoareModAddBackChain.input, HoareModAddBackChain.output,
    HoareModAddBackChain.records, zeroBandCells, Nat.one_mul,
    List.cons_append, List.append_assoc]

theorem result_value (F bits p b : Nat) (c : Ctx)
    (hw : c.lookupVar "bits" = (bits : ℂ)) (hp : c.lookupVar "p" = (p : ℂ))
    (hb : c.lookupVar "b" = (b : ℂ)) :
    SExpr.evalF gDefs (F+1) c resultExpr = (result bits p b : ℂ) :=
  valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ b (wrap bits b*p)
    (valN_var _ _ _ _ _ hb) (evalF_mul_nat _ _ _ _ _ (wrap bits b) p
      (bit_value_gen gDefs SubmaskPP.g_bit_lookup_at F c _ _ b bits
        (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hw)) (valN_var _ _ _ _ _ hp)))
    (valN_pow _ _ _ _ _ 2 (bits+1) (evalF_lit_any _ _ _ _) (width_value (F+1) bits c hw))
    (Nat.two_pow_pos _)

def call (bits p cb rOff : Nat) : Circ :=
  .call "gidneyModAddBackRec" [.lit bits, .lit p, .lit rOff, .lit cb] .idM

theorem lower (G dim bits p cb rOff : Nat) (env : VarEnv) :
    (elabAt gGadgets [] (G+26) env (call bits p cb rOff)).toBaseCom [] dim env 0 =
      some (command dim bits p cb rOff) := by
  change (Circ.seq (.CX (.lit (3*bits+1)) (.lit (flagW bits)))
    (.seq (elabAt gGadgets [] (G+23) env
      (.call "conditionalAddPNC" [.lit (bits+1), .lit (flagW bits), .lit p, .lit cb] .idM))
      (.seq (.H (.lit (flagW bits)))
        (.seq (.measure (.lit (flagW bits)) (.lit (cb+rOff)))
          (.cif (.lit (cb+rOff)) (.X (.lit (flagW bits)))))))).toBaseCom [] dim env 0 = _
  exact toBaseCom_seq [] env 0 _ _ _ _ (ModAddBackRow.cx_lower dim _ _ env)
    (toBaseCom_seq [] env 0 _ _ _ _
      (ConstAdders.g_conditionalAddPNC_lower dim (bits+1) (flagW bits) p cb G env env)
      (ModAddBackRow.release_lower dim _ _ env))

theorem child_coverage : ∃ d : GadgetDef, GadgetEnv.find gGadgets row.unit = some d ∧
    d.body.callsWellFormed
      (gGadgets.filter (fun g ↦ g.name == HoareConstAddCoherent.maskedRow.unit)) = true ∧
    HoareConstAddCoherent.maskedRow.assumes.isSome = true ∧
    HoareConstAddCoherent.maskedRow.ensures.isSome = true := ⟨_, rfl, rfl, rfl, rfl⟩

#verify_clean child_coverage

end FormalRV.Audit.Gidney2025.HoareModAddBackSource
