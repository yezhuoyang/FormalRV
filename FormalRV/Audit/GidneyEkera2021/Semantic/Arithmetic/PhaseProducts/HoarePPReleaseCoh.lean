import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProductRelease
import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute
import FormalRV.Examples.Lookup.SegCohGeneric
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.FoldAlgebra
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh

/-!
# Coherent action of the parsed power-product release

This module proves the coherent action of the parsed power-product release with explicit fresh records,
reusing the release pair rule and the source body's lowering. Each release cell preserves every pair
whose ancilla holds the AND its `CZ` corrects (`release_cell_pair`); the measured sweep keeps all
address coherences while clearing the product wires and writing independent fair bits to the record
band (`measured_sweep_pair`); and the full recorded release, copy-back and reset included, acts on
arbitrary coherent pairs and finite amplitude families (`release_pair`, `release_superposition`).
`parsed_call_lower` binds this to the parsed GE2021 call (`parsed_call_superposition`), and
`release_pair_mix` and `release_superposition_mix` let earlier record mixtures pass through.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh`.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Audit.Gidney2025.PPRelease
open FormalRV.Audit.Gidney2025.LookupPP (relAct FixesOn_relAct)
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Audit.GidneyEkera2021.ResourceProof
open FormalRV.Examples.Lookup.SegCohGeneric FormalRV.QParamSpec.Basis
open FormalRV.Examples.Lookup.ListDriver FormalRV.QParamSpec.Basis
open FormalRV.QParamSpec.BasisForget
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
open FormalRV.QParamSpec.Hoare
open Matrix

/-- The maintained GE2021 gadget lookup and body substitution lower to exactly
the recorded command used above. This binds the theorem to the parsed call. -/
theorem parsed_call_lower (dim k ab pp cb fuel : Nat) (aenv : ArrEnv) (env venv : VarEnv) :
    (elabAt ResourceProof.geGadgets aenv (fuel + 10) env
      (Circ.call "powerProductRelease" [.lit k, .lit ab, .lit pp, .lit cb] MapExpr.idM)).toBaseCom
        aenv dim venv 0 = some (ppReleaseCom dim k ab pp cb lamCZ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := powerProductRelease_defines
  have hsub : d.body.substE (d.params.zip
      ([GExpr.lit k, .lit ab, .lit pp, .lit cb].map (fun e => GExpr.lit (e.eval env aenv)))) =
      pprBody (.lit k) (.lit ab) (.lit pp) (.lit cb) := by
    rw [hparams, hbody]; rfl
  rw [show fuel + 10 = fuel + 9 + 1 from rfl,
    elab_call_idM ResourceProof.geGadgets aenv (fuel + 9) env hfind
      [.lit k, .lit ab, .lit pp, .lit cb] rfl, hsub]
  exact ppr_body_lower ResourceProof.geGadgets dim k ab pp cb fuel _ _ _ _ aenv env venv
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The actual parsed call preserves the full coherent family and clears its
power-product workspace. The measurement record band remains explicitly in the result. -/
theorem parsed_call_superposition {ι : Type} (dim k ab pp cb fuel : Nat)
    (aenv : ArrEnv) (env venv : VarEnv)
    (hsep : ab + k ≤ pp) (hcb : pp + 2 ^ k ≤ cb)
    (hcbd : cb + wsum (relW k) k ≤ dim)
    (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) (av : ι → Nat)
    (haddr : ∀ x ∈ S, ∀ j, j < k → F x (ab + j) = (av x).testBit j)
    (hval : ∀ x ∈ S, ∀ t, t < 2 ^ k → F x (pp + t) = ppUpto (av x) t k)
    (hrec : ∀ x ∈ S, ∀ j, j < wsum (relW k) k → F x (cb + j) = false)
    (C : BaseCom dim)
    (hC : (elabAt ResourceProof.geGadgets aenv (fuel + 10) env
      (Circ.call "powerProductRelease" [.lit k, .lit ab, .lit pp, .lit cb] MapExpr.idM)).toBaseCom
        aenv dim venv 0 = some C) :
    c_eval C (superOf dim S α F) =
      (1 / 2 : ℂ) ^ wsum (relW k) k •
        mix dim ((List.range (wsum (relW k) k)).map (fun j => cb + j))
          (superOf dim S α (fun x => relAct k ab pp (F x))) ∧
    (∀ x ∈ S, ∀ j, j < k → relAct k ab pp (F x) (ab + j) = F x (ab + j)) ∧
    (∀ x ∈ S, ∀ t, t < 2 ^ k → relAct k ab pp (F x) (pp + t) = false) := by
  rw [parsed_call_lower dim k ab pp cb fuel aenv env venv] at hC
  cases Option.some.inj hC
  refine ⟨release_superposition dim k ab pp cb hsep hcb hcbd S α F av haddr hval hrec, ?_, ?_⟩
  · intro x hx j hj
    exact FixesOn_relAct k ab pp (F x) (ab + j) (by omega)
  · intro x hx t ht
    exact relAct_clears_pp_at_every_k k ab pp (av x) t hsep (F x) ht (hval x hx) (haddr x hx)

/-- Earlier record mixtures and arbitrary coherent data families pass through
release together. The output appends exactly the new record band. -/
theorem release_superposition_mix {ι : Type} (dim k ab pp cb : Nat)
    (hsep : ab + k ≤ pp) (hcb : pp + 2 ^ k ≤ cb)
    (hcbd : cb + wsum (relW k) k ≤ dim) (ws : List Nat)
    (hws : ∀ w ∈ ws, pp + 2 ^ k ≤ w ∧ w < cb)
    (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) (av : ι → Nat)
    (haddr : ∀ x ∈ S, ∀ j, j < k → F x (ab + j) = (av x).testBit j)
    (hval : ∀ x ∈ S, ∀ t, t < 2 ^ k → F x (pp + t) = ppUpto (av x) t k)
    (hrec : ∀ x ∈ S, ∀ j, j < wsum (relW k) k → F x (cb + j) = false) :
    c_eval (ppReleaseCom dim k ab pp cb lamCZ) (mix dim ws (superOf dim S α F)) =
      (1 / 2 : ℂ) ^ wsum (relW k) k •
        mix dim (ws ++ (List.range (wsum (relW k) k)).map (fun j => cb + j))
          (superOf dim S α (fun x => relAct k ab pp (F x))) := by
  classical
  let M0 : DensityMat dim →ₗ[ℂ] DensityMat dim :=
    { toFun := mix dim ws
      map_add' := mix_add dim _
      map_smul' := fun c ρ => by simpa only [RingHom.id_apply] using mix_smul dim _ c ρ }
  let M1 : DensityMat dim →ₗ[ℂ] DensityMat dim :=
    { toFun := mix dim (ws ++ (List.range (wsum (relW k) k)).map (fun j => cb + j))
      map_add' := mix_add dim _
      map_smul' := fun c ρ => by simpa only [RingHom.id_apply] using mix_smul dim _ c ρ }
  change c_eval _ (M0 (superOf dim S α F)) =
    (1 / 2 : ℂ) ^ wsum (relW k) k • M1 (superOf dim S α (fun x => relAct k ab pp (F x)))
  simp only [superOf, map_sum, map_smul, c_eval_finset_sum, c_eval_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  simp only [M0, M1, LinearMap.coe_mk, AddHom.coe_mk]
  rw [release_pair_mix dim k ab pp cb hsep hcb hcbd ws hws (F x) (F y) (av x) (av y)
    (haddr x hx) (haddr y hy) (hval x hx) (hval y hy) (hrec x hx) (hrec y hy)]
  simp only [mix_append, smul_smul, mul_comm]

#verify_clean release_cell_pair
#verify_clean undo_pair
#verify_clean measured_sweep_pair
#verify_clean release_pair
#verify_clean release_superposition
#verify_clean parsed_call_superposition
#verify_clean release_pair_mix
#verify_clean release_superposition_mix

end FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh
