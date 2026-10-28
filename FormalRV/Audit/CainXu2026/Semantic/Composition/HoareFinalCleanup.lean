import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareFourierReference
import FormalRV.Audit.CainXu2026.Semantic.Contracts.HoareTerminalAdmission
import FormalRV.Audit.GidneyEkera2021.Semantic.Contracts.HoareContractChain
import FormalRV.QParamSpec.Hoare.Measure.MeasuringRow
import FormalRV.QParamSpec.Basis.Readout.ReadoutEventFrame
import FormalRV.QParamSpec.ExprLemmas
import FormalRV.QParamSpec.Hoare.Semantic
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasureContract
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareModExpPreparationHandoff
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareReadoutDischarge
import FormalRV.QParamSpec.Hoare.Basis.BasisOutcome

/-!
# Cain–Xu final cleanup: the five-band `ensures` column

This module follows the parsed five-band `ensures` column of the Cain–Xu top row through the terminal
measurements. It names the exponent, width and zone of the output (`exponent`, `width`, `zone`), pins the
parsed postcondition to the tensor `outputWriter` (`ensures_shape`), defines the scratch cells
`scratchCells` with `zero_cells`, and evaluates every leaf of the actual output tensor
(`ensures_iff_cells`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareFinalCleanup
open scoped ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.SeqBasisWriter
open HoareTerminalAdmission
open HoareFourierReference
open GidneyEkera2021.HoareLoadedModExp (activeBase activeBase_cases)
open GidneyEkera2021.HoareFinalCleanupRequires (measurementBase)
open ProgramProof (cxDefs cxTopReq cxExpMeasureReq)

private def exponent : SExpr := .mul (.var "numMults") (.var "wExp")
private def width : SExpr := .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]
private def zone : SExpr := .mul (.var "numWinMul")
  (.app "zoneStride" [.var "wExp", .var "wMul"])

def outputWriter : Writer := .tensor (.tensor (.tensor (.tensor
  (.ketConst false (.range .q (.var "expWire") (.add (.var "expWire") exponent)))
  (.ketConst false (.range .q (.var "ancZone") (.add (.var "ancZone") width))))
  (.ketConst false (.range .q (.var "addrZone") (.add (.var "addrZone") zone))))
  (.ketConst false (.range .q (.var "accBase") (.add (.var "accBase") (.var "bits")))))
  (.ketConst false (.range .q (.var "addBase") (.add (.add (.var "addBase") (.var "bits")) (.lit 1))))

theorem ensures_shape : cxTopReq.ensures = some { ket := .w outputWriter } := rfl

def scratchCells (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (v "ancZone") (2 * v "bits" + 1) ++
    zeroBandCells (v "addrZone")
      (v "numWinMul" * ResourceProof.zoneStrideN (v "wExp") (v "wMul")) ++
    zeroBandCells (v "accBase") (v "bits") ++ zeroBandCells (v "addBase") (v "bits" + 1)

private theorem zero_cells (de : DefEnv) (fuel : Nat) (c : Ctx) (lo hi : SExpr) (a n : Nat)
    (hl : SExpr.evalF de fuel c lo = (a : ℂ))
    (hh : SExpr.evalF de fuel c hi = ((a + n : Nat) : ℂ)) :
    writerCells de fuel c (.ketConst false (.range .q lo hi)) = zeroBandCells a n := by
  have hw := wires_range_q de fuel c lo hi a (a + n) hl hh
  rw [Nat.add_sub_cancel_left] at hw
  simpa only [zeroBandCells, Nat.one_mul] using
    cellsEq_ketConst_stride de fuel c false (.range .q lo hi) a 1 n hw

/-- Evaluate every leaf of the source's actual output tensor. -/
theorem ensures_iff_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) (ρ : DensityMat (v "dim")) :
    AssertionHolds cxDefs (F + 5) c (v "dim") cxTopReq.ensures ρ ↔
      satCells (v "dim")
        (zeroBandCells (v "expWire") (v "numMults" * v "wExp") ++ scratchCells v) ρ := by
  have hg := HoareModExpInputLayout.topGeometry_of_top F c v hv htop
  have vv (f : Nat) (name : String) := valN_var cxDefs f c name (v name) (hv name)
  have wr := ResourceProof.regWidth_value_at (F + 2) c _ _ _ _ _ _
    (vv _ "bits") (vv _ "gSep") (vv _ "pieceLen")
    (by have := hg.cm_positive; have := hg.padding; have := hg.gap; omega)
  change SExpr.evalF cxDefs (F + 5) c width = (HoareModExpInput.registerWidth v : ℂ) at wr
  rw [hg.width] at wr
  have zs := HoareIQFTAdmission.stride_value (F + 2) c _ _ (hv "wExp") (hv "wMul")
  have ve : SExpr.evalF cxDefs (F + 5) c exponent =
      ((v "numMults" * v "wExp" : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (vv _ _) (vv _ _)
  have vz : SExpr.evalF cxDefs (F + 5) c zone =
      ((v "numWinMul" * ResourceProof.zoneStrideN (v "wExp") (v "wMul") : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (vv _ _) zs
  rw [ensures_shape]
  change satisfiesWriter cxDefs (F + 5) c (v "dim") outputWriter ρ ↔ _
  rw [satisfiesWriter_iff_satCells _ _ _ _ _ (by rfl)]
  unfold outputWriter
  rw [writerCells_tensor, writerCells_tensor, writerCells_tensor, writerCells_tensor]
  rw [zero_cells _ _ c _ _ _ _ (vv _ "expWire") (evalF_add_nat _ _ _ _ _ _ _ (vv _ _) ve),
    zero_cells _ _ c _ _ _ _ (vv _ "ancZone") (evalF_add_nat _ _ _ _ _ _ _ (vv _ _) wr),
    zero_cells _ _ c _ _ _ _ (vv _ "addrZone") (evalF_add_nat _ _ _ _ _ _ _ (vv _ _) vz),
    zero_cells _ _ c _ _ _ _ (vv _ "accBase") (evalF_add_nat _ _ _ _ _ _ _ (vv _ _) (vv _ "bits")),
    zero_cells _ _ c _ _ _ (v "bits" + 1) (vv _ "addBase")
      (by simp only [evalF_add_any, evalF_var_any, evalF_lit_any, hv,
        Nat.cast_add, Nat.cast_one, add_assoc])]
  simp only [scratchCells, List.append_assoc]

#verify_clean ensures_shape
#verify_clean ensures_iff_cells
end FormalRV.Audit.CainXu2026.HoareFinalCleanup
