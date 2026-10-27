import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2Basis
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2BasisLabels

/-!
# Parent cell state consuming the repaired conditional step row

This module proves `cells`: the existing parent's full cell state consumes the repaired conditional step
row, taking the step's input cell state to its output cell state, which holds the middle result
`HoareLoop3Middle.result`. Both persistent readings are required (`reading_layout`); the retained-cell
conclusion follows for arbitrary supported density matrices, including correlations with spectator
wires.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Consume

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Family (row Index context input)
open HoareLoop3A2PostFamily (output)
open HoareLoop3A2Delta (delta)
open HoareModAddBackDelta (reading reading_values)
open HoareLoop3State (state state_fit)
open HoareLoop3StepValue (fuel resultExpr result_value)
open ResourceProof (gDefs)

theorem reading_layout (v : String → Nat) (m : Nat) (h : StepLayout v) :
    StepLayout (HoareModAddBackDelta.values v m) := by
  rcases h with ⟨⟨⟨hw, hsep, hfit⟩, hwork, hrec, hslot⟩, hk, hd, ha, hp, hx, hy⟩
  exact ⟨⟨⟨hw, hsep, hfit⟩, hwork, hrec, hslot⟩, hk, hd, ha, hp, hx, hy⟩

theorem cells (Q : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (hr : c.recBase = v "top") (hreq : SProp'.holds gDefs (fuel Q v) c row.requires)
    (ad x y b : Nat) (ha : ad < 2 ^ (2 * v "w3"))
    (hx : x < 2 ^ v "w3") (hy : y < 2 ^ v "w3") (hb : b < 2 ^ (v "ell" + 1))
    (C : BaseCom (v "dim")) (rows : SourceRow row gDefs (fuel Q v) c (v "dim") C) :
    Triple (satCells (v "dim") (state v true x y ad b)) C
      (satCells (v "dim") (state v false x y ad
        (HoareLoop3Middle.result v aenv (HoareLoop3Address.copied v x y ad) b))) := by
  have h := HoareLoop3A2Condition.layout_of_requires (fuel Q v) c v hv hreq
  refine HoareLoop3A2Basis.cells_from_source (fuel Q v) c v hv hreq hr
    ad x y b ha hx hy hb _ _ (state_fit v h true x y ad b) ?_
    (state_fit v h false x y ad _) ?_ ?_ C rows
  · intro f hf m
    dsimp only
    intro q hq
    let k : Index := (bitWord f (v "dim"), ad, x, y, b)
    let vm := HoareModAddBackDelta.values v m.val
    let vi := HoareLoop3A2Contexts.values vm k
    have hv' := HoareLoop3A2Contexts.context_values (reading c (delta v k) m.val) vm k
      (reading_values c v (delta v k) m.val hv)
    exact (HoareLoop3A2BasisLabels.input_exact (fuel Q v)
      (context (reading c (delta v k) m.val) k) vi hv' f rfl hf q hq).symm
  · intro p hp
    have hh := HoareLoop3A2PostWriter.state_before v h x y ad _ p hp
    omega
  · intro z hz m p hp
    let k : Index := (z, ad, x, y, b)
    let vm := HoareModAddBackDelta.values v m.val
    let vi := HoareLoop3A2Contexts.values vm k
    have hv' := HoareLoop3A2Contexts.context_values (reading c (delta v k) m.val) vm k
      (reading_values c v (delta v k) m.val hv)
    have hi := HoareLoop3A2Contexts.layout vm k (reading_layout v m.val h)
    have hb' := result_value Q (context (reading c (delta v k) m.val) k) vi hv' aenv ht
    exact HoareLoop3A2BasisLabels.output_meets (fuel Q v)
      (context (reading c (delta v k) m.val) k) vi hv' hi _ hb' p hp

#verify_clean reading_layout
#verify_clean cells

end FormalRV.Audit.Gidney2025.HoareLoop3A2Consume
