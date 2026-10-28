import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4ReleaseLabels

/-!
# Fourth-step releases retaining only the used records

Both fourth-step releases consume their source rows and retain only the used records. `records_marginal`
transports equal marginals through the release records, and `release_low` and `release_high` give the two
releases' marginals on a coherent family.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4ReleaseConsume

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareLoop4StepLowering HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout relW relWH)
open HoareLoop4ProductConsume (values context context_values release_geometry)
open HoareLoop4ReleaseLabels
open HoareAddNoCarryCoherent (recs mem_recs)

theorem records_marginal (v : String → Nat)
    (hfit : HoareProductReleaseConsume.endRecord v ≤ v "dim")
    (rho sigma : DensityMat (v "dim"))
    (hh : forgetRest (v "dim") (HoareProductReleaseConsume.records v) rho =
      forgetRest (v "dim") (HoareProductReleaseConsume.records v) sigma) :
    forgetRest (v "dim") (recs (v "cb") (2 ^ v "k" - v "k" - 1)) rho =
      forgetRest (v "dim") (recs (v "cb") (2 ^ v "k" - v "k" - 1)) sigma := by
  have absorb := forgetRest_absorb_subset (v "dim") (HoareProductReleaseConsume.records v)
    (recs (v "cb") (2 ^ v "k" - v "k" - 1)) (fun q hq ↦ by
      have hb := (HoareProductReleaseConsume.records_mem v hfit q).mp hq
      exact (mem_recs _ _ q).mpr ⟨q - v "cb", by
        unfold HoareProductReleaseConsume.endRecord at hb
        omega, by omega⟩) (fun q hq ↦
      ((HoareProductReleaseConsume.records_mem v hfit q).mp hq).2.trans_le hfit)
  have he := congrArg (forgetRest (v "dim") (recs (v "cb") (2 ^ v "k" - v "k" - 1))) hh
  simpa only [absorb] using he

section Release
variable {ι : Type} (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
  (hv : ∀ n, c.lookupVar n = (v n : ℂ))
  (S : Finset ι) (α : ι → ℂ) (tanf : Nat → Nat)
  (sp : ι → Nat → Bool) (a r : ι → Nat) (m1 m m2 : Nat) (hm : m < 2)
  (hsp : ∀ x ∈ S, ∀ q, v "cb" ≤ q → q < v "dim" → sp x q = false)

include h hv hm hsp

theorem release_low
    (row : Block HoarePowerProductRelease.releaseReq gDefsHere (F + 2)
      (context c v false) (v "dim") (relLCmd v)) :
    forgetRest (v "dim") (recs (relBase v) (relW v))
      (c_eval (relLCmd v)
        (superOf (v "dim") S α (fun x ↦ g13 v tanf (sp x) (a x) (r x) m1 m m2))) =
      forgetRest (v "dim") (recs (relBase v) (relW v))
        (superOf (v "dim") S α (fun x ↦ g14 v tanf (sp x) (a x) (r x) m1 m m2)) := by
  obtain ⟨hsep, hcb, hfit⟩ := release_geometry v h false
  apply records_marginal (values v false) hfit
  refine HoareProductActionConsume.release_on_action F (context c v false) (values v false)
    (context_values c v false hv) hsep hcb hfit S α _ ?_ ?_ (relLCmd v) row
  · intro x hx j hj
    exact low_product_input v h tanf (sp x) (a x) (r x) m1 m m2 hm j hj
  · intro x hx q hq hd
    exact g13_future_zero v h tanf (sp x) (a x) (r x) m1 m m2 hm (hsp x hx) q hq
      (hd.trans_le hfit)

theorem release_high
    (row : Block HoarePowerProductRelease.releaseReq gDefsHere (F + 2)
      (context c v true) (v "dim") (relHCmd v)) :
    forgetRest (v "dim") (recs (relBase v + relW v) (relWH v))
      (c_eval (relHCmd v)
        (superOf (v "dim") S α (fun x ↦ g14 v tanf (sp x) (a x) (r x) m1 m m2))) =
      forgetRest (v "dim") (recs (relBase v + relW v) (relWH v))
        (superOf (v "dim") S α (fun x ↦ g15 v tanf (sp x) (a x) (r x) m1 m m2)) := by
  obtain ⟨hsep, hcb, hfit⟩ := release_geometry v h true
  apply records_marginal (values v true) hfit
  refine HoareProductActionConsume.release_on_action F (context c v true) (values v true)
    (context_values c v true hv) hsep hcb hfit S α _ ?_ ?_ (relHCmd v) row
  · intro x hx j hj
    exact high_product_input v h tanf (sp x) (a x) (r x) m1 m m2 hm j hj
  · intro x hx q hq hd
    exact g14_future_zero v h tanf (sp x) (a x) (r x) m1 m m2 hm (hsp x hx) q hq
      (hd.trans_le hfit)

end Release

#verify_clean records_marginal
#verify_clean release_low
#verify_clean release_high

end FormalRV.Audit.Gidney2025.HoareLoop4ReleaseConsume
