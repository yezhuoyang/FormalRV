import FormalRV.Audit.AliceBob.Semantic.Primes.RowFinal
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesPair

/-!
# The `abPrimes` row on a pair of members

This module proves the `abPrimes` row on a pair of its members (`ab_p_pair`): polarized over its
amplitude table, the prime loop `abLoopC` moves the pair of input loop labels to the pair of output loop
labels once every prime's records are forgotten. It follows Gidney2025's `PrimesRow/PrimesPair`
(`p_pair`).

The row's requirement reads no amplitude table (`abprow_amp_free`), so it holds alike under every table
(`ab_hr_ampP`). The records the loop forgets `pR`, the member encoding `pEnc` and its injectivity are
Gidney2025's; the columns and the unnamed wires are read from the `abPrimes` row's `requires`
(`ab_p_in_col`, `ab_p_out_col`, `ab_p_rest`).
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
open OnePrimeFramed (pW ampC ampC_lookup oamp)
open HoareOnePrimeCoherent (famCol family_pair)
open HoareDlogTables (Tables)

/-- the row's `requires` reads no amplitude table -/
theorem abprow_amp_free : OnePrimeFramed.Subst.okP gDefs [] [] [] abprow.requires = true := by
  decide

section pair
variable (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (pFuel F u) c abprow.requires)
include hu hr

omit hu in
/-- the row's `requires` holds under every amplitude table -/
theorem ab_hr_ampP (α : ℕ → ℂ) : SProp'.holds gDefs (pFuel F u) (ampC c α) abprow.requires :=
  (OnePrimeFramed.holds_ampC _ c α _ abprow_amp_free).mpr hr

/-- the `ensures` leaves exactly the records unnamed -/
theorem ab_p_rest (α : ℕ → ℂ) :
    restWires (u "dim") (Ket.wires gDefs (pFuel F u) (ampC c α) (pfam pOut)) = pR u := by
  have h1 := pFuel_pos F u
  have G := ab_p_geo (pFuel F u) h1 c u hu hr
  obtain ⟨p2, p8, p11, -⟩ := ab_p_layout (pFuel F u) h1 c u hu hr
  have hua : ∀ s, (ampC c α).lookupVar s = (u s : ℂ) := fun s ↦ hu s
  unfold restWires pR
  refine List.filter_congr (fun q hq ↦ ?_)
  rw [List.mem_range] at hq
  simp only [decide_eq_decide]
  constructor
  · intro hno
    by_contra hin
    apply hno
    refine pfam_wires_of _ _ u hua pOut q ?_
    exact (pOut_mem _ h1 _ u hua G p2 p8 p11 (0, 0, 0) q).mpr ⟨hq, fun h ↦ hin (Or.inl h),
      fun h ↦ hin (Or.inr h)⟩
  · intro hin hm
    obtain ⟨x, hx⟩ := pfam_wires_sub _ _ pOut q hm
    have := ((pOut_mem _ h1 _ u hua G p2 p8 p11 x q).mp hx).2
    rcases hin with h | h
    · exact this.1 h
    · exact this.2 h

/-- the `assumes` family column -/
theorem ab_p_in_col (α : ℕ → ℂ) :
    Ket.toVec gDefs (pFuel F u) (ampC c α) (u "dim") (pfam pIn) =
      famCol (u "dim") (PT u) (pEnc u) (glab TB u 0) α := by
  have h1 := pFuel_pos F u
  have G := ab_p_geo (pFuel F u) h1 c u hu hr
  obtain ⟨p2, p8, p11, -⟩ := ab_p_layout (pFuel F u) h1 c u hu hr
  have hua : ∀ s, (ampC c α).lookupVar s = (u s : ℂ) := fun s ↦ hu s
  rw [pfam_vector _ _ u hua pIn pIn_basis]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  obtain ⟨hz, -, hs⟩ := (mem_PT u x).mp hx
  rw [in_basis _ h1 _ TB u hua G p2 p8 p11 x hz hs]
  simp only [oamp, pEnc, ampC_lookup]

include hT in
/-- the `ensures` family column -/
theorem ab_p_out_col (α : ℕ → ℂ) :
    Ket.toVec gDefs (pFuel F u) (ampC c α) (u "dim") (pfam pOut) =
      famCol (u "dim") (PT u) (pEnc u) (glab TB u (u "P")) α := by
  have h1 := pFuel_pos F u
  have G := ab_p_geo (pFuel F u) h1 c u hu hr
  obtain ⟨p2, p8, p11, -⟩ := ab_p_layout (pFuel F u) h1 c u hu hr
  have hua : ∀ s, (ampC c α).lookupVar s = (u s : ℂ) := fun s ↦ hu s
  rw [pfam_vector _ _ u hua pOut pOut_basis]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  obtain ⟨hz, -, -⟩ := (mem_PT u x).mp hx
  rw [out_basis _ h1 _ TB u hua hT G p2 p8 p11 x (by unfold pFuel OnePrimeFramed.ovh; omega) hz]
  simp only [oamp, pEnc, ampC_lookup]

include ht hb hT in
/-- the `abPrimes` row on a pair of its members -/
theorem ab_p_pair (p q : Nat × Nat × Nat) (hp : p ∈ PT u) (hq : q ∈ PT u) :
    forgetRest (u "dim") (pR u) (c_eval (abLoopC TB u aenv tb (u "P"))
        (outerOf (u "dim") (glab TB u 0 p) (glab TB u 0 q))) =
      forgetRest (u "dim") (pR u) (outerOf (u "dim") (glab TB u (u "P") p) (glab TB u (u "P") q)) :=
  family_pair abprow gDefs (pFuel F u) (u "dim") (ampC c) (abLoopC TB u aenv tb (u "P"))
    { ket := pfam pIn } { ket := pfam pOut } (pR u) abprow_assumes_pfam abprow_ensures_pfam rfl rfl
    (PT u) (pEnc u) (pEnc_inj u) (glab TB u 0) (glab TB u (u "P")) (ab_p_in_col F c TB u hu hr)
    (ab_p_out_col F c TB u hu hT hr) (ab_p_rest F c u hu hr)
    (fun α ↦ ab_p_blockAt F (ampC c α) TB u aenv tb (fun s ↦ hu s) (fun n ↦ ht n) (fun n ↦ hb n) hT
      (ab_hr_ampP F c u hr α)) p q hp hq

end pair

#verify_clean abprow_amp_free
#verify_clean ab_p_pair

end FormalRV.Audit.AliceBob.Semantic.Primes
