import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReq
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.Names
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.Row
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.TopRwProg

/-!
# The runway top program, its `ensures` and its outcome event

This module reads the shape of the runway top row. The parsed program is the two runway preparations
followed by the unchanged statements 2-7, text for text (`rwProg_split`, `rwProg_elab`). The
`ensures` clears the exponent band, the address zones and the lookup-output area, read as cell
support on those bands (`rw_ensures_iff_cells`), and the outcome event reads only unchanged defines
(`rw_event_eq`).

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.TopRwProg`.
-/

set_option autoImplicit false

/-! ## The top program, its `ensures` and its outcome event

The parsed program is the two runway preparations followed by the unchanged statements 2-7,
text for text. The `ensures` clears the exponent band, the address zones and the lookup-output
area. The outcome reads only unchanged defines. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.Hoare
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.SharedGadgets.FullState
  FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)

def topSt0R : Circ := Circ.call "gePrepareRunways" SharedGadgets.Runway.topA0R topId
def topSt1R : Circ := Circ.call "gePrepareRunways" SharedGadgets.Runway.topA1R topId

/-- the parsed program is these eight statements, text for text -/
theorem rwProg_split :
    newProg = (topSt0R ⨾ (topSt1R ⨾ (topSt2 ⨾ (topSt3 ⨾ (topSt4 ⨾ (topSt5 ⨾ (topSt6 ⨾
        topSt7))))))) :=
  rfl

theorem rwProg_elab (N : Nat) (aenv : ArrEnv) (env : VarEnv) :
    elabAt geGadgets aenv (N + 8) env newProg =
      (elabAt geGadgets aenv (N + 7) env topSt0R ⨾ (elabAt geGadgets aenv (N + 6) env topSt1R ⨾
        (elabAt geGadgets aenv (N + 5) env topSt2 ⨾ (elabAt geGadgets aenv (N + 4) env topSt3 ⨾
          (elabAt geGadgets aenv (N + 3) env topSt4 ⨾ (elabAt geGadgets aenv (N + 2) env topSt5 ⨾
            (elabAt geGadgets aenv (N + 1) env topSt6 ⨾
              elabAt geGadgets aenv (N + 1) env topSt7))))))) := by
  rw [rwProg_split]
  rfl

/-! ### The row's shape -/

theorem rwTop_assumes : newTop.assumes = ResourceProof.geTopReq.assumes := rfl

theorem rwTop_outcomes : newTop.outcomes = ResourceProof.geTopReq.outcomes := rfl

theorem rwTop_qWidth : newTop.qWidth = ResourceProof.geTopReq.qWidth := rfl

def rwOutputWriter : Writer :=
  .tensor (.tensor
    (.ketConst false (.range .q (.var "expWire")
      (.add (.var "expWire") (.mul (.var "numMults") (.var "wExp")))))
    (.ketConst false (.range .q (.var "addrZone") (.add (.var "addrZone")
      (.app "zoneStride" [.var "wExp", .var "wMul"])))))
    (.ketConst false (.range .q (.var "outBase") (.add (.var "outBase")
      (.app "outWidth" [.var "bits", .var "gSep", .var "pieceLen"]))))

theorem rwTop_ensures : newTop.ensures = some { ket := .w rwOutputWriter } := rfl

private theorem zero_range_cells (de : DefEnv) (fuel : Nat) (c : Ctx)
    (lo hi : SExpr) (a n : Nat)
    (hl : SExpr.evalF de fuel c lo = (a : ℂ))
    (hh : SExpr.evalF de fuel c hi = ((a + n : Nat) : ℂ)) :
    writerCells de fuel c (.ketConst false (.range .q lo hi)) = zeroBandCells a n := by
  have hw := wires_range_q de fuel c lo hi a (a + n) hl hh
  rw [Nat.add_sub_cancel_left] at hw
  simpa only [zeroBandCells, Nat.one_mul] using
    cellsEq_ketConst_stride de fuel c false (.range .q lo hi) a 1 n hw

/-- the `ensures`, as cells -/
theorem rw_output_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hg : 0 < v "gSep") :
    writerCells newDefs (F + 6) c rwOutputWriter =
      zeroBandCells (v "expWire") (v "numMults" * v "wExp") ++
        rwZc (v "addrZone") (lwS (v "wExp") (v "wMul")) (v "outBase")
          ((v "bits" + v "gSep" - 1) / v "gSep" * (v "pieceLen" + 1)) := by
  have x (f : Nat) (s : String) := valN_var newDefs f c s (v s) (hv s)
  have xg (f : Nat) (s : String) := valN_var ResourceProof.geDefs f c s (v s) (hv s)
  have hzs : SExpr.evalF newDefs (F + 6) c (.app "zoneStride" [.var "wExp", .var "wMul"]) =
      ((lwS (v "wExp") (v "wMul") : Nat) : ℂ) := by
    rw [ge_eval _ _ _]
    exact HoareSourceLayoutValue.zone_stride_value (F + 3) _ _ c _ _ (xg _ "wExp") (xg _ "wMul")
  have how := slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 3) c _ _ _ _ _ _ (x _ "bits") (x _ "gSep") (x _ "pieceLen") hg
  unfold rwOutputWriter
  rw [writerCells_tensor, writerCells_tensor]
  rw [zero_range_cells _ _ c _ _ _ _ (x _ "expWire")
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "expWire") (evalF_mul_nat _ _ _ _ _ _ _ (x _ "numMults")
        (x _ "wExp"))),
    zero_range_cells _ _ c _ _ _ _ (x _ "addrZone")
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "addrZone") hzs),
    zero_range_cells _ _ c _ _ _ _ (x _ "outBase")
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "outBase") how)]
  simp only [rwZc, List.append_assoc]

/-- two adjacent zero bands are one band -/
theorem zeroBandCells_split (a n m : Nat) :
    zeroBandCells a n ++ zeroBandCells (a + n) m = zeroBandCells a (n + m) := by
  simp only [zeroBandCells, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left (fun k _ ↦ ?_)
  simp only [Function.comp_apply, Nat.add_assoc]

/-- the `ensures` is cell support on those three bands -/
theorem rw_ensures_iff_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hg : 0 < v "gSep")
    (ρ : DensityMat (v "dim")) :
    AssertionHolds newDefs (F + 6) c (v "dim") newTop.ensures ρ ↔
      satCells (v "dim") (zeroBandCells (v "expWire") (v "numMults" * v "wExp") ++
        rwZc (v "addrZone") (lwS (v "wExp") (v "wMul")) (v "outBase")
          ((v "bits" + v "gSep" - 1) / v "gSep" * (v "pieceLen" + 1))) ρ := by
  rw [rwTop_ensures]
  change satisfiesWriter newDefs (F + 6) c (v "dim") rwOutputWriter ρ ↔ _
  rw [satisfiesWriter_iff_satCells _ _ _ _ _ (by rfl), rw_output_cells F c v hv hg]

/-! ### The outcome event reads unchanged defines -/

theorem rw_event_eq (F dim : Nat) (c : Ctx) (ρ : DensityMat dim) :
    eventProb newDefs F c dim ρ HoareReadoutEvent.eventNE =
      eventProb ResourceProof.geDefs F c dim ρ HoareReadoutEvent.eventNE :=
  by rw [newDefs_eq_geDefs]

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rwProg_split
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rw_ensures_iff_cells
