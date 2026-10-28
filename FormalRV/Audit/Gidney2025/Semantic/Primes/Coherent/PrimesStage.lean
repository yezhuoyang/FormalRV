import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesPair

/-!
# The prime loop as a branch-invariant stage

This module makes the prime loop a stage of the branch invariant (`p_stage`): its member labels are
spectator-local on the loop's region (the exponent, dlog, accumulator and workspace bands, and every prime's
records; `wordsQ_reg`), so its framed pair rows move every admitted label of the caller.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.PrimesFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareLoop3Coherent (BrInv)
open OnePrimeFramed (pW)

/-- the loop's region words: the exponent word and the input accumulator word -/
noncomputable def wordsQ (u : String → Nat) (g : Nat → Bool) : Nat × Nat :=
  (bitWord (fun k ↦ g (u "expBase" + k)) (u "m"),
    bitWord (fun k ↦ g (u "accBase" + 1 + 3 * k)) (u "maskBits"))

/-- the loop's region members -/
def SxQ (u : String → Nat) : Finset (Nat × Nat) :=
  Finset.range (2 ^ u "m") ×ˢ Finset.range (2 ^ u "maskBits")

theorem wordsQ_reg (u : String → Nat) (G : PGeo u) (g g' : Nat → Bool)
    (h : ∀ q, q < u "dim" → RegU u (u "cb") (u "recBase") q → g q = g' q) :
    wordsQ u g = wordsQ u g' := by
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
  have := G.help_top; have := G.top_dim; have := G.mb_f
  unfold wordsQ
  rw [FormalRV.QParamSpec.BasisReadoutEvent.bitWord_congr _ _ _ (fun k hk ↦
      h _ (by omega) (Or.inl ⟨by omega, by omega⟩)),
    FormalRV.QParamSpec.BasisReadoutEvent.bitWord_congr _ _ _ (fun k hk ↦
      h _ (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]

/-- the prime loop as a stage of the branch invariant, from its framed pair rows -/
theorem p_stage (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (pFuel F u) c prow.requires)
    (W B : List Nat) (hW : ∀ x ∈ W, x < u "dim") (hB : ∀ x ∈ B, x < u "dim")
    (hWB : ∀ x ∈ B, ∀ q ∈ W, q ≠ x) (hBreg : ∀ x ∈ B, ¬ RegU u (u "cb") (u "recBase") x)
    (hWreg : ∀ x ∈ W, ¬ RegU u (u "cb") (u "recBase") x)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lb : Nat → κ → Nat → Bool)
    (rho : DensityMat (u "dim")) (I : BrInv W B T amp lb rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, wordsQ u (lb m x) ∈ SxQ u ∧
      ∀ q, q < u "dim" → glab TB u 0 (bitWord (lb m x) (u "dim"), wordsQ u (lb m x)) q = lb m x q) :
    BrInv W (pR u ++ B) T amp
      (fun m x ↦ glab TB u (u "P") (bitWord (lb m x) (u "dim"), wordsQ u (lb m x)))
      (c_eval (loopC TB u aenv tb (u "P")) rho) := by
  have h1 := pFuel_pos F u
  have G := p_geo (pFuel F u) h1 c u hu hr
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
    (fun _ ↦ 1) (loopC TB u aenv tb (u "P"))
    (fun z hz x hx z' hz' x' hx' ↦ by
      rw [star_one, mul_one, one_smul]
      have hx1 := Finset.mem_product.mp hx
      have hx2 := Finset.mem_product.mp hx'
      exact p_pair F c TB u aenv tb hu ht hb hT hr (z, x) (z', x')
        ((mem_PT u _).mpr ⟨hz, Finset.mem_range.mp hx1.1, Finset.mem_range.mp hx1.2⟩)
        ((mem_PT u _).mpr ⟨hz', Finset.mem_range.mp hx2.1, Finset.mem_range.mp hx2.2⟩))
    T amp lb rho I hlab
  exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I1 hW (fun _ _ _ _ ↦ mul_one _)
    (fun _ _ _ _ _ _ ↦ rfl)

end FormalRV.Audit.Gidney2025.PrimesFramed
