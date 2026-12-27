import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSupport

/-!
# The basis reset assertion from the stronger readout row

This module recovers the parsed reset assertion of the basis readout row `oldRow` by consuming the stronger
coherent source row: it reads the old row's input and output parses and cells (`input_cells`,
`output_cells`) and proves `old_blockAt`, the old row's block at any command meeting the coherent row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphLegacy

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.SeqBasisWriter
open HoareReadoutContracts (Geometry dataCells)
open SemanticProof (mzBand measureInput measureRecordBand)
open ReadoutGraphValues (defs)
open ReadoutGraphSourceCheck (row oldRow)
open ReadoutGraphAssertions (Values names var_value)

theorem input_parse : oldRow.assumes = some { ket := .w measureInput } := rfl

theorem output_parse : oldRow.ensures = some { ket := .w (.ketConst false mzBand) } := rfl

theorem data_wires (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hg : Geometry v) : Band.wires defs F c mzBand =
      strideWires (v "base") (v "stride") (v "W") := by
  have hv (s : String) (hs : s ∈ names) := var_value F c v hc s hs
  rw [mzBand, wires_strided_q _ _ _ _ _ _ (v "base")
    (v "base" + v "stride" * v "W") (v "stride")
    (hv _ (by simp [names]))
    (evalF_add_nat _ _ _ _ _ _ _ (hv _ (by simp [names]))
      (evalF_mul_nat _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names]))))
    (hv _ (by simp [names])) hg.stride_pos,
    Nat.add_sub_cancel_left, stride_cells _ _ hg.stride_pos]

theorem input_cells (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hg : Geometry v) (x : Nat) (hx : c.lookupVar "x" = (x : ℂ)) :
    writerCells defs F c measureInput = zeroBandCells (v "cb") (v "W") ++ dataCells v x := by
  have hv (s : String) (hs : s ∈ names) := var_value F c v hc s hs
  have hw : Band.wires defs F c measureRecordBand = strideWires (v "cb") 1 (v "W") := by
    simpa only [Nat.add_sub_cancel_left] using! wires_range_q _ _ _ _ _ (v "cb")
      (v "cb" + v "W") (hv _ (by simp [names]))
      (evalF_add_nat _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names])))
  rw [measureInput, writerCells_tensor, cellsEq_ketConst_stride _ _ _ _ _ _ _ _ hw,
    cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (data_wires F c v hc hg)
      (valN_toN (valN_var _ _ _ _ _ hx))]
  simp only [zeroBandCells, dataCells, Nat.one_mul]

theorem output_cells (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hg : Geometry v) : writerCells defs F c (.ketConst false mzBand) = dataCells v 0 := by
  rw [cellsEq_ketConst_stride _ _ _ _ _ _ _ _ (data_wires F c v hc hg)]
  simp only [dataCells, Nat.zero_testBit]

theorem old_blockAt (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb")
    (x : Nat) (hx : c.lookupVar "x" = (x : ℂ))
    (C : BaseCom (v "dim")) (rows : SourceRow row defs (F + 2) c (v "dim") C) :
    BlockAt oldRow defs (F + 2) c (v "dim") C := by
  intro rho hin
  rw [input_parse] at hin
  change satisfiesWriter defs (F + 2) c (v "dim") measureInput rho at hin
  rw [satisfiesWriter_iff_satCells _ _ _ _ _ rfl,
    input_cells (F + 2) c v hc hg x hx] at hin
  have hfit : ∀ p ∈ zeroBandCells (v "cb") (v "W") ++ dataCells v x, p.1 < v "dim" := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      have := hg.record_fit
      omega
    · exact ReadoutGraphSupport.data_fit v hg x p hp
  have hz := satCells_of_sub _ _ (zeroBandCells (v "cb") (v "W")) hfit
    (fun p hp ↦ List.mem_append_left _ hp) rho hin
  rw [output_parse]
  change satisfiesWriter defs (F + 2) c (v "dim") (.ketConst false mzBand) _
  rw [satisfiesWriter_iff_satCells _ _ _ _ _ rfl, output_cells (F + 2) c v hc hg]
  exact ReadoutGraphSupport.reset_support F c v hc hr hg ht C rows rho hz

#verify_clean input_parse
#verify_clean output_parse
#verify_clean data_wires
#verify_clean input_cells
#verify_clean output_cells
#verify_clean old_blockAt

end ReadoutGraphLegacy

end FormalRV.Audit.Gidney2025
