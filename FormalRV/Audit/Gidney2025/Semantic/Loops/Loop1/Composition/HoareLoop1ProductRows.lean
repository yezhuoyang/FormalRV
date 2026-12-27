import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Coherent
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductSpectatorAction

/-!
# Product rows consumed by the first loop

This module shows that the first loop consumes the power-product rows with all spectator correlations
retained. At the window's values and context (`values`, `context`), `geometry` gives the product rows'
geometry, `compute_of_row` reads the power product's action on a family from its row, and
`release_of_row` reads the release's, with `records_marginal` for the release records.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.Loop1ProductRows

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open TransplantedLeafSpecs (g25PowerProductReq)
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareLoop1Coherent
open HoareLoop1Lowering (ppCommand releaseCommand relBase mxBase)
open HoareLoop1LookupContract (recordStride)
open HoareLoop1CopyContract (width)
open HoareProductSuperpositionConsume (canonical)
open HoareProductReleaseConsume (endRecord)
open HoareAddNoCarryCoherent (recs mem_recs)

def values (v : String → Nat) (j : Nat) : String → Nat
  | "k" => v "w1"
  | "cb" => relBase v j
  | s => v s

noncomputable def context (c : Ctx) (v : String → Nat) (j : Nat) : Ctx :=
  { c with vars := [("k", (v "w1" : ℂ)), ("cb", (relBase v j : ℂ))] ++ c.vars }

theorem context_values (c : Ctx) (v : String → Nat) (j : Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (context c v j).lookupVar n = (values v j n : ℂ) := by
  intro n
  by_cases hk : n = "k"
  · subst n; simp [context, values, Ctx.lookupVar]
  by_cases hc : n = "cb"
  · subst n; simp [context, values, Ctx.lookupVar]
  simpa [context, values, Ctx.lookupVar, hk, hc, Ne.symm hk, Ne.symm hc] using! hv n

theorem geometry (v : String → Nat) (G : Geo v) (j : Nat) (hj : j < v "W1") :
    values v j "addrBase" + values v j "k" ≤ values v j "ppBase" ∧
      values v j "ppBase" + 2 ^ values v j "k" ≤ values v j "cb" ∧
      endRecord (values v j) ≤ values v j "dim" := by
  have := G.pp_cb
  have := G.cb_dim
  have := G.stride
  have := G.D2
  have hm : (j + 1) * recordStride v ≤ v "W1" * recordStride v :=
    Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hm
  refine ⟨G.addr_pp, ?_, ?_⟩
  · change v "ppBase" + 2 ^ v "w1" ≤ relBase v j
    rw [relBase_eq]
    omega
  · change relBase v j + (2 ^ v "w1" - v "w1" - 1) ≤ v "dim"
    rw [relBase_eq]
    have hlk : lk v = 2 ^ v "w1" - v "w1" - 1 := rfl
    omega

theorem compute_of_row (F : Nat) (c : Ctx) (v : String → Nat) (G : Geo v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (j : Nat)
    (row : Block g25PowerProductReq gDefsHere (F + 2)
      (context c v j) (v "dim") (ppCommand v))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (tanf : Nat → Nat)
    (sp : ι → Nat → Bool) (x0 y : ι → Nat) :
    c_eval (ppCommand v)
      (superOf (v "dim") S a (fun x ↦ g1 v tanf (sp x) (x0 x) (y x) j)) =
        superOf (v "dim") S a (fun x ↦ g2 v tanf (sp x) (x0 x) (y x) j) := by
  have := G.pp_cb
  have := G.cb_dim
  apply HoareProductActionConsume.compute_on_action F (context c v j) (values v j)
    (context_values c v j hv) G.w_pos G.addr_pp
    (by change v "ppBase" + 2 ^ v "w1" ≤ v "dim"; omega)
    S a _ _ (ppCommand v) row
  intro x hx s hs
  exact g1_pp v tanf (sp x) (x0 x) (y x) j G s hs

theorem release_address (v : String → Nat) (G : Geo v) (j : Nat) (hj : j < v "W1")
    (tanf : Nat → Nat) (sp : Nat → Bool) (x0 y m : Nat) :
    (canonical (values v j) "cb" (g5 v tanf sp x0 y j m)).2 = slice v j y := by
  have hs : slice v j y < 2 ^ v "w1" :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (width_le v j))
  apply (bitWord_eq_iff _ _ _ hs).mpr
  intro k hk
  exact g5_addr v tanf sp x0 y j m G hj k hk

theorem records_marginal (v : String → Nat) (hfit : endRecord v ≤ v "dim")
    (rho sigma : DensityMat (v "dim"))
    (hh : forgetRest (v "dim") (HoareProductReleaseConsume.records v) rho =
      forgetRest (v "dim") (HoareProductReleaseConsume.records v) sigma) :
    forgetRest (v "dim") (recs (v "cb") (2 ^ v "k" - v "k" - 1)) rho =
      forgetRest (v "dim") (recs (v "cb") (2 ^ v "k" - v "k" - 1)) sigma := by
  have absorb := forgetRest_absorb_subset (v "dim") (HoareProductReleaseConsume.records v)
    (recs (v "cb") (2 ^ v "k" - v "k" - 1)) (fun q hq ↦ by
      have hb := (HoareProductReleaseConsume.records_mem v hfit q).mp hq
      exact (mem_recs _ _ q).mpr ⟨q - v "cb", by unfold endRecord at hb; omega, by omega⟩)
    (fun q hq ↦ ((HoareProductReleaseConsume.records_mem v hfit q).mp hq).2.trans_le hfit)
  have he := congrArg (forgetRest (v "dim") (recs (v "cb") (2 ^ v "k" - v "k" - 1))) hh
  simpa only [absorb] using! he

theorem release_of_row (F : Nat) (c : Ctx) (v : String → Nat) (G : Geo v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (j : Nat) (hj : j < v "W1")
    (row : Block HoarePowerProductRelease.releaseReq gDefsHere (F + 2)
      (context c v j) (v "dim") (releaseCommand v j))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (tanf : Nat → Nat)
    (sp : ι → Nat → Bool) (x0 y : ι → Nat) (m : Nat) :
    forgetRest (v "dim") (recs (relBase v j) (lk v))
      (c_eval (releaseCommand v j)
        (superOf (v "dim") S a (fun x ↦ g5 v tanf (sp x) (x0 x) (y x) j m))) =
      forgetRest (v "dim") (recs (relBase v j) (lk v))
        (superOf (v "dim") S a (fun x ↦ g6 v tanf (sp x) (x0 x) (y x) j m)) := by
  obtain ⟨hsep, hcb, hfit⟩ := geometry v G j hj
  apply records_marginal (values v j) hfit
  refine HoareProductSpectatorAction.release_on_action F (context c v j) (values v j)
    (context_values c v j hv) hsep hcb hfit (releaseCommand v j) row
    S a _ ?_ ?_
  · intro x hx s hs
    change g5 v tanf (sp x) (x0 x) (y x) j m (v "ppBase" + s) = _
    rw [g5_pp v tanf (sp x) (x0 x) (y x) j m G hj s hs]
    rw [release_address v G j hj tanf (sp x) (x0 x) (y x) m]
    rfl
  · intro x hx q hq he
    have := G.stride
    have := G.D2
    have hm : (j + 1) * recordStride v ≤ v "W1" * recordStride v :=
      Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at hm
    change relBase v j ≤ q at hq
    change q < relBase v j + lk v at he
    rw [relBase_eq] at hq he
    exact g5_rec_off v tanf (sp x) (x0 x) (y x) j m G q
      ⟨by omega, by omega⟩ (fun k hk ↦ by rw [mxBase_eq]; omega)

#verify_clean context_values
#verify_clean geometry
#verify_clean compute_of_row
#verify_clean release_address
#verify_clean records_marginal
#verify_clean release_of_row

end FormalRV.Audit.Gidney2025.Loop1ProductRows
