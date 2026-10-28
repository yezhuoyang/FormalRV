import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4SecondLookupConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4CompareConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.State.HoareLoop4StepOutput

/-!
# Marginal transport for an explicitly supplied command

This module proves abstract marginal transport for an explicitly supplied command: `marginal_transport` shows
that a command avoiding a record interval inside the step's band preserves equality of the marginals that
forget it. It contains no proof that uses callee-body locality, and none of the claims that depended on such
proofs; it does not prove the whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4ConditionalRows

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop4StepLowering HoareLoop4StepCoherent HoareLoop4StepComposition
open HoareLoop4StepCells (Layout lk)
open HoareLoop4StepChannel (VentLaw cif_deterministic)
open HoareLoop4StepOutput (records mem_records forget_sum forget_finalBranch)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareLoop4LookupPrefix (tailBase)
open HoareLoop4Admission (stepSize)
open HoareXReadoutInstrument (phase)
open HoareLoop1Coherent (superOf_congr_amp)
open ResourceProof (gDefs gCmpReq)

theorem marginal_transport (v : String → Nat) (h : Layout v) (base width : Nat)
    (hb : v "cb" ≤ base) (he : base + width ≤ v "cb" + stepSize v)
    (C : BaseCom (v "dim"))
    (hav : ∀ q, base ≤ q → q < base + width → ComAvoids q C)
    (rho sigma : DensityMat (v "dim"))
    (hm : forgetRest (v "dim") (recs base width) rho =
      forgetRest (v "dim") (recs base width) sigma) :
    forgetRest (v "dim") (records v) (c_eval C rho) =
      forgetRest (v "dim") (records v) (c_eval C sigma) := by
  have hd := h.band_dim
  have bounds (q : Nat) (hq : q ∈ recs base width) : base ≤ q ∧ q < base + width := by
    obtain ⟨j, hj, rfl⟩ := (mem_recs _ _ _).mp hq
    omega
  have absorb := forgetRest_absorb_subset (v "dim") (recs base width) (records v)
    (fun q hq ↦ (mem_records v q).mpr (by have hq' := bounds q hq; constructor <;> omega))
    (fun q hq ↦ by have hq' := bounds q hq; omega)
  have comm := c_eval_forgetRest_comm (recs base width)
    (fun q hq ↦ hav q (bounds q hq).1 (bounds q hq).2)
  calc
    _ = forgetRest (v "dim") (records v)
        (forgetRest (v "dim") (recs base width) (c_eval C rho)) := (absorb _).symm
    _ = forgetRest (v "dim") (records v)
        (c_eval C (forgetRest (v "dim") (recs base width) rho)) := by rw [comm]
    _ = forgetRest (v "dim") (records v)
        (c_eval C (forgetRest (v "dim") (recs base width) sigma)) := by rw [hm]
    _ = _ := by rw [comm, absorb]


section Conditional
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
  (tb : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (arrAt aenv "Tanf" j : ℂ))
  {ι : Type} (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (a r : ι → Nat)
  (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
  (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ v "w4"))
  (s : ι → Nat) (ha : ∀ x ∈ S, a x < v "trunc") (hs : ∀ x ∈ S, s x < v "trunc")
  (hfirst : ∀ x ∈ S, t1 v (arrAt aenv "Tanf") (r x) =
    (2 ^ (v "f" + 1) - s x) % 2 ^ (v "f" + 1))
  (hsecond : ∀ x ∈ S, t2 v (arrAt aenv "Tanf") (r x) =
    2 ^ (v "f" + 1) - (v "trunc" - s x))
  (lookupRow : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (HoareLoop4ComparisonLookup.values v))
    (HoareLookupWriters.argumentCtx c (HoareLoop4ComparisonLookup.values v))
    (v "dim") (lookup2Cmd v aenv))
  (compareRow : underBinders gDefs (F + 1) gCmpReq.binders.tail
    (HoareLoop4CompareConsume.context c v)
    (fun cc ↦ SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
      BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))

include h ht hA hB s ha hs hfirst hsecond lookupRow compareRow


end Conditional

#verify_clean marginal_transport

end FormalRV.Audit.Gidney2025.HoareLoop4ConditionalRows
