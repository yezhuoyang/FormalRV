import FormalRV.Audit.AliceBob.Semantic.Primes.Pair
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesStage

/-!
# The prime loop of `abPrimes` as a branch-invariant stage

This module makes the prime loop `abLoopC` a stage of the branch invariant (`ab_p_stage`): the loop's
member labels are spectator-local on the loop's region (the exponent, dlog, accumulator and workspace
bands, and every prime's records), so its pair rows `ab_p_pair` move every admitted label of the caller.
It follows Gidney2025's `PrimesRow/PrimesStage` (`p_stage`); the region `RegU`, the region words
`wordsQ`, the members `SxQ` and the forgotten records `pR` are Gidney2025's.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Primes

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.PrimesFramed
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open HoareLoop3Coherent (BrInv)
open OnePrimeFramed (pW)

/-- the prime loop of `abPrimes` as a stage of the branch invariant, from its pair rows -/
theorem ab_p_stage (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (pFuel F u) c abprow.requires)
    (W B : List Nat) (hW : ∀ x ∈ W, x < u "dim") (hB : ∀ x ∈ B, x < u "dim")
    (hWB : ∀ x ∈ B, ∀ q ∈ W, q ≠ x) (hBreg : ∀ x ∈ B, ¬ RegU u (u "cb") (u "recBase") x)
    (hWreg : ∀ x ∈ W, ¬ RegU u (u "cb") (u "recBase") x)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lb : Nat → κ → Nat → Bool)
    (rho : DensityMat (u "dim")) (I : BrInv W B T amp lb rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, wordsQ u (lb m x) ∈ SxQ u ∧
      ∀ q, q < u "dim" → glab TB u 0 (bitWord (lb m x) (u "dim"), wordsQ u (lb m x)) q = lb m x q) :
    BrInv W (pR u ++ B) T amp
      (fun m x ↦ glab TB u (u "P") (bitWord (lb m x) (u "dim"), wordsQ u (lb m x)))
      (c_eval (abLoopC TB u aenv tb (u "P")) rho) := by
  have h1 := pFuel_pos F u
  have G := ab_p_geo (pFuel F u) h1 c u hu hr
  have := G.recs; have := G.rec_top; have := G.recTop_dim
  have hR : ∀ x ∈ pR u, x < u "dim" := fun x hx ↦ by
    unfold pR at hx; exact List.mem_range.mp (List.mem_filter.mp hx).1
  have hRreg : ∀ x ∈ pR u, RegU u (u "cb") (u "recBase") x := fun x hx ↦ by
    unfold pR at hx
    have h := of_decide_eq_true (List.mem_filter.mp hx).2
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have I1 := OnePrimeFramed.stage_local W B (pR u) hW hB hR hWB
    (fun x hx q hq he ↦ hWreg q hq (he ▸ hRreg x hx)) (RegU u (u "cb") (u "recBase")) hBreg
    hWreg (SxQ u) (wordsQ u) (wordsQ_reg u G)
    (fun z x ↦ glab TB u 0 (z, x)) (fun z x ↦ glab TB u (u "P") (z, x))
    (fun z x q hq ↦ labU_spect u _ _ _ _ _ _ q hq)
    (fun z z' x q hq ↦ labU_reg u _ _ _ _ _ _ _ _ _ _ le_rfl le_rfl hq)
    (fun z x q hq ↦ labU_spect u _ _ _ _ _ _ q hq)
    (fun z z' x q hq ↦ labU_reg u _ _ _ _ _ _ _ _ _ _ le_rfl le_rfl hq)
    (fun _ ↦ 1) (abLoopC TB u aenv tb (u "P"))
    (fun z hz x hx z' hz' x' hx' ↦ by
      rw [star_one, mul_one, one_smul]
      have hx1 := Finset.mem_product.mp hx
      have hx2 := Finset.mem_product.mp hx'
      exact ab_p_pair F c TB u aenv tb hu ht hb hT hr (z, x) (z', x')
        ((mem_PT u _).mpr ⟨hz, Finset.mem_range.mp hx1.1, Finset.mem_range.mp hx1.2⟩)
        ((mem_PT u _).mpr ⟨hz', Finset.mem_range.mp hx2.1, Finset.mem_range.mp hx2.2⟩))
    T amp lb rho I hlab
  exact HoareLoop3Coherent.brInv_congr I1 hW (fun _ _ _ _ ↦ mul_one _)
    (fun _ _ _ _ _ _ ↦ rfl)

#verify_clean ab_p_stage

end FormalRV.Audit.AliceBob.Semantic.Primes
