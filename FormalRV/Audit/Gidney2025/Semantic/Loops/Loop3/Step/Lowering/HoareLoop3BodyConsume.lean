import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyBasis
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Locality.HoareLoop3BodyBasisLabels

/-!
# Parent cell state consuming the conditional step row

This module proves `cells`: the existing parent's full cell state consumes the conditional step row,
taking the step's input cell state to its output cell state, which holds the middle result
`HoareLoop3Middle.result`. Both persistent readings are required (`reading_layout`); the
retained-cell conclusion follows for arbitrary supported density matrices, including correlations
with spectator wires.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3BodyConsume

open FormalRV.Core
open FormalRV.QParam.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3BodyFamily (row Index context input)
open HoareLoop3BodyPostFamily (output)
open HoareLoop3BodyDelta (delta)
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
  have h := HoareLoop3BodyCondition.layout_of_requires (fuel Q v) c v hv hreq
  refine HoareLoop3BodyBasis.cells_from_source (fuel Q v) c v hv hreq hr
    ad x y b ha hx hy hb _ _ (state_fit v h true x y ad b) ?_
    (state_fit v h false x y ad _) ?_ ?_ C rows
  · intro f hf m
    dsimp only
    intro q hq
    let k : Index := (bitWord f (v "dim"), ad, x, y, b)
    let vm := HoareModAddBackDelta.values v m.val
    let vi := HoareLoop3BodyContexts.values vm k
    have hv' := HoareLoop3BodyContexts.context_values (reading c (delta v k) m.val) vm k
      (reading_values c v (delta v k) m.val hv)
    exact (HoareLoop3BodyBasisLabels.input_exact (fuel Q v)
      (context (reading c (delta v k) m.val) k) vi hv' f rfl hf q hq).symm
  · intro p hp
    have hh := HoareLoop3BodyPostWriter.state_before v h x y ad _ p hp
    omega
  · intro z hz m p hp
    let k : Index := (z, ad, x, y, b)
    let vm := HoareModAddBackDelta.values v m.val
    let vi := HoareLoop3BodyContexts.values vm k
    have hv' := HoareLoop3BodyContexts.context_values (reading c (delta v k) m.val) vm k
      (reading_values c v (delta v k) m.val hv)
    have hi := HoareLoop3BodyContexts.layout vm k (reading_layout v m.val h)
    have hb' := result_value Q (context (reading c (delta v k) m.val) k) vi hv' aenv ht
    exact HoareLoop3BodyBasisLabels.output_meets (fuel Q v)
      (context (reading c (delta v k) m.val) k) vi hv' hi _ hb' p hp

#verify_clean reading_layout
#verify_clean cells

end FormalRV.Audit.Gidney2025.HoareLoop3BodyConsume
