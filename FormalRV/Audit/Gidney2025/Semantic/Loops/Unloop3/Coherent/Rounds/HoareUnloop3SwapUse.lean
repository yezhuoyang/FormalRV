import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Rounds.HoareUnloop3RoundsRow
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Swap.HoareSwapFullRow

/-!
# Round's swap premise from the full-register swap row

This module discharges the round's swap premise from the installed full-register `accYSwapG` row. The swap's
pair action is read from its parsed row (`HoareSwapFullRow.row_pairAction` on `HoareSwapFullRow.block`); its
bit facts are the row's word map's (`swap_testBit`), giving `swapRow_of`. With it the coherent `gUnloop3Round`
and `gUnloop3Rounds` rows hold from their callees' parsed rows alone (`rd_source_row_closed`,
`rs_source_row_closed`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareUnloop3RoundLowering (swapValues)
open HoareDlogTables (Tables)

/-- The swap's cascade geometry at the round's call values. -/
theorem swap_geo (w : String → Nat) (g : RdGeo w) :
    HoareCascadeContract.Geometry (FormalRV.Audit.HoareSwapContracts.forward (swapValues w)) := by
  have hh := g.hl.all
  have hrh := g.res_help2
  refine ⟨by show 0 < 3; omega, by show 0 < 3; omega, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun i j hi hj ↦ ?_⟩
  · change i < w "ell" + 1 at hi
    change w "resBase" + 1 + 3 * i < w "dim"
    omega
  · change i < w "ell" + 1 at hi
    change w "helpBase" + 1 + 3 * i < w "dim"
    omega
  · change i < w "ell" + 1 at hi
    change j < w "ell" + 1 at hj
    change w "resBase" + 1 + 3 * i ≠ w "helpBase" + 1 + 3 * j
    omega

/-- The round's swap premise, from the swap's parsed row. -/
theorem swapRow_of (c : Ctx) (w : String → Nat) (g : RdGeo w) : SwapRow w := by
  have G := swap_geo w g
  refine ⟨FormalRV.Audit.HoareSwapFullRow.row_pairAction 0 c (swapValues w)
    (HoareUnloop3RoundLowering.swapCmd w) G (FormalRV.Audit.HoareSwapFullRow.block 0 c _), ?_⟩
  have t := FormalRV.Audit.HoareSwapFullRow.swap_testBit (swapValues w) G
  exact ⟨fun z i hi ↦ (t z).1 i hi, fun z i hi ↦ (t z).2.1 i hi,
    fun z q h1 h2 ↦ (t z).2.2 q ⟨h1, h2⟩⟩

/-- The coherent `gUnloop3Round` source row from its callees' parsed rows alone. -/
theorem rd_source_row_closed (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At c) :
    SourceRow draftRound l3Defs (rdFuel F v) c (v "dim")
      (HoareUnloop3RoundLowering.command v aenv tb) :=
  rd_source_row F c v aenv tb hv ht hb T hT (fun w g ↦ swapRow_of c w g)

/-- The coherent `gUnloop3Rounds` source row from the round's parsed row alone. -/
theorem rs_source_row_closed (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At c) :
    SourceRow draftRounds l3Defs (rsFuel F v) c (v "dim")
      (HoareUnloop3RoundsLowering.command v aenv tb) :=
  rs_source_row F c v aenv tb hv ht hb T hT (fun w g ↦ swapRow_of c w g)

#verify_clean swapRow_of
#verify_clean rd_source_row_closed
#verify_clean rs_source_row_closed

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
