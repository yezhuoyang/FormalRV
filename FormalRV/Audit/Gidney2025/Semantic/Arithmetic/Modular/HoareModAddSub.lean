import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddChain

/-!
# Subtraction-stage wrapper on the no-carry source contract

This module binds the subtraction-stage wrapper of the modular adder and states its source assertions: the
`width`, `band`, `dataWriter`, `input` and `output` with their cells (`band_wires`, `data_cells`,
`input_cells`, `output_cells`) and the lowering `lower`. It consumes the actual no-carry source contract;
its input addend is the caller's encoded subtraction word, not an implicit negation.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareModAddSub

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open ResourceProof (gDefs gGadgets)

qparmspec_def row from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gidneyModAddSub"

def width : SExpr := .add (.var "bits") (.lit 1)
def band (r : Nat) : Band :=
  .strided .q (.lit r) (.add (.mul (.lit 3) width) (.lit r)) (.lit 3)
def dataWriter (value : SExpr) : Writer :=
  .tensor (.tensor (.ketE (.var "a") (band 0)) (.ketE value (band 1)))
    (.ketConst false (band 2))
def input : Writer := .tensor (dataWriter (.var "b"))
  (.ketConst false (.range .q (.var "cb") (.add (.var "cb") (.var "bits"))))
def output : Writer := dataWriter (.mod (.add (.var "a") (.var "b")) (.pow (.lit 2) width))

/-! RETIRED (2026-09-16): the pins `source_fields`, the basis-lane `block`/`parsed` and
`child_coverage` are gone with the spec — `spec gidneyModAddSub` is a coherent row at its
placement now, proved from the lowered body in `HoareModAddSubCoherent` (`placed_row`,
`parsed_at`).  The writers `input`/`output` below are the OLD per-basis shape, kept as plain
definitions because `input_cells`/`output_cells` describe the cells the readout chain reads. -/

theorem width_value (F bits : Nat) (c : Ctx) (hb : c.lookupVar "bits" = (bits : ℂ)) :
    SExpr.evalF gDefs F c width = ((bits+1 : Nat) : ℂ) :=
  valN_add _ _ _ _ _ bits 1 (valN_var _ _ _ _ _ hb) (valN_lit _ _ _ _)

theorem band_wires (F bits r : Nat) (c : Ctx) (hb : c.lookupVar "bits" = (bits : ℂ)) :
    Band.wires gDefs F c (band r) = strideWires r 3 (bits+1) := by
  rw [band, wires_strided_q _ _ _ _ _ _ r (3*(bits+1)+r) 3 (valN_lit _ _ _ _)
    (valN_add _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ 3 (bits+1)
      (valN_lit _ _ _ _) (width_value F bits c hb)) (valN_lit _ _ _ _))
    (valN_lit _ _ _ _) (by decide)]
  simp only [Nat.add_sub_cancel_right]
  congr 1; omega

theorem data_cells (F bits a b : Nat) (c : Ctx) (e : SExpr)
    (hw : c.lookupVar "bits" = (bits : ℂ)) (ha : c.lookupVar "a" = (a : ℂ))
    (he : SExpr.evalF gDefs F c e = (b : ℂ)) :
    writerCells gDefs F c (dataWriter e) = HoareAddNoCarry.dataCells (bits+1) a b := by
  rw [dataWriter, writerCells_tensor, writerCells_tensor,
    cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (band_wires F bits 0 c hw)
      (valN_toN (valN_var _ _ _ _ _ ha)),
    cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (band_wires F bits 1 c hw) (valN_toN he),
    cellsEq_ketConst_stride _ _ _ _ _ _ _ _ (band_wires F bits 2 c hw)]
  simp only [HoareAddNoCarry.dataCells, HoareAddNoCarry.rail, Nat.add_comm, Nat.zero_testBit]

theorem input_cells (F bits cb a b : Nat) (c : Ctx)
    (hw : c.lookupVar "bits" = (bits : ℂ)) (hc : c.lookupVar "cb" = (cb : ℂ))
    (ha : c.lookupVar "a" = (a : ℂ)) (hb : c.lookupVar "b" = (b : ℂ)) :
    writerCells gDefs F c input = HoareAddNoCarry.inputCells (bits+1) cb a b := by
  have hr := wires_range_q gDefs F c (.var "cb") (.add (.var "cb") (.var "bits"))
    cb (cb+bits) (valN_var _ _ _ _ _ hc)
    (valN_add _ _ _ _ _ cb bits (valN_var _ _ _ _ _ hc) (valN_var _ _ _ _ _ hw))
  simp only [Nat.add_sub_cancel_left] at hr
  rw [input, writerCells_tensor, data_cells F bits a b c _ hw ha (valN_var _ _ _ _ _ hb),
    cellsEq_ketConst_stride _ _ _ _ _ _ _ _ hr]
  simp only [HoareAddNoCarry.inputCells, zeroBandCells, Nat.one_mul, Nat.add_sub_cancel]

theorem output_cells (F bits a b : Nat) (c : Ctx)
    (hw : c.lookupVar "bits" = (bits : ℂ)) (ha : c.lookupVar "a" = (a : ℂ))
    (hb : c.lookupVar "b" = (b : ℂ)) :
    writerCells gDefs F c output =
      HoareAddNoCarry.dataCells (bits+1) a ((a+b)%2^(bits+1)) :=
  data_cells F bits a _ c _ hw ha (valN_mod _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ a b (valN_var _ _ _ _ _ ha) (valN_var _ _ _ _ _ hb))
    (valN_pow _ _ _ _ _ 2 (bits+1) (valN_lit _ _ _ _) (width_value F bits c hw))
    (Nat.two_pow_pos _))

theorem lower (G dim bits cb : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (elabAt gGadgets aenv (G+21) env
      (.call "gidneyModAddSub" [.lit bits, .lit cb] .idM)).toBaseCom aenv dim env 0 =
      some (ConstAdders.addNoCarryCom dim (bits+1) cb) := by
  change (elabAt gGadgets aenv (G+20) env
    (.call "gidneyAddNoCarry" [.lit (bits+1), .lit cb] .idM)).toBaseCom aenv dim env 0 = _
  exact MeasAdderShared.g_addNoCarry_lower dim 0 (bits+1) cb G env env aenv

end FormalRV.Audit.Gidney2025.HoareModAddSub
