import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesLower
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimePair

/-!
# The framed `gPrimes` row on a pair of members

This module states the framed `gPrimes` row on a pair of its members (`p_pair`): polarized over its
amplitude table, the prime loop moves the pair of input loop labels to the pair of output loop labels once
every prime's records are forgotten. It first shows that the row's requirement reads no amplitude table
(`prow_amp_free`) and that the member encoding `pEnc` is injective (`pEnc_inj`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.PrimesFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open OnePrimeFramed (pW ampC ampC_lookup oamp)
open HoareOnePrimeCoherent (famCol family_pair)
open HoareDlogTables (Tables)

theorem prow_amp_free : OnePrimeFramed.Subst.okP gDefs [] [] [] prow.requires = true := by
  decide

/-- the records the loop forgets -/
def pR (u : String → Nat) : List Nat :=
  (List.range (u "dim")).filter (fun q ↦
    decide ((u "cb" ≤ q ∧ q < u "cb" + u "P" * pW u) ∨ (u "recBase" ≤ q ∧ q < u "recTop")))

/-- a member's amplitude index -/
def pEnc (u : String → Nat) (x : Nat × Nat × Nat) : Nat :=
  x.1 + 2 ^ u "dim" * (x.2.1 + 2 ^ u "m" * x.2.2)

theorem pEnc_inj (u : String → Nat) :
    ∀ p ∈ PT u, ∀ q ∈ PT u, pEnc u p = pEnc u q → p = q := by
  rintro ⟨p1, p2, p3⟩ hp ⟨q1, q2, q3⟩ hq h
  rw [mem_PT] at hp hq
  simp only [pEnc] at h hp hq
  have hd := Nat.two_pow_pos (u "dim")
  have hm := Nat.two_pow_pos (u "m")
  have e1 : p1 = q1 := by
    have := congrArg (· % 2 ^ u "dim") h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1] using! this
  have e2 : p2 + 2 ^ u "m" * p3 = q2 + 2 ^ u "m" * q3 := by
    have := congrArg (· / 2 ^ u "dim") h
    simpa [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hp.1, Nat.div_eq_of_lt hq.1] using! this
  have e3 : p2 = q2 := by
    have := congrArg (· % 2 ^ u "m") e2
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.2.1, Nat.mod_eq_of_lt hq.2.1] using! this
  have e4 : p3 = q3 := by
    have := congrArg (· / 2 ^ u "m") e2
    simpa [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hp.2.1, Nat.div_eq_of_lt hq.2.1] using! this
  rw [e1, e3, e4]

section pair
variable (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (pFuel F u) c prow.requires)
include hu hr

omit hu in
theorem hr_ampP (α : ℕ → ℂ) : SProp'.holds gDefs (pFuel F u) (ampC c α) prow.requires :=
  (OnePrimeFramed.holds_ampC _ c α _ prow_amp_free).mpr hr

/-- the `ensures` leaves exactly the records unnamed -/
theorem p_rest (α : ℕ → ℂ) :
    restWires (u "dim") (Ket.wires gDefs (pFuel F u) (ampC c α) (pfam pOut)) = pR u := by
  have h1 := pFuel_pos F u
  have G := p_geo (pFuel F u) h1 c u hu hr
  obtain ⟨p2, p8, p11, -⟩ := p_layout (pFuel F u) h1 c u hu hr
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
theorem p_in_col (α : ℕ → ℂ) :
    Ket.toVec gDefs (pFuel F u) (ampC c α) (u "dim") (pfam pIn) =
      famCol (u "dim") (PT u) (pEnc u) (glab TB u 0) α := by
  have h1 := pFuel_pos F u
  have G := p_geo (pFuel F u) h1 c u hu hr
  obtain ⟨p2, p8, p11, -⟩ := p_layout (pFuel F u) h1 c u hu hr
  have hua : ∀ s, (ampC c α).lookupVar s = (u s : ℂ) := fun s ↦ hu s
  rw [pfam_vector _ _ u hua pIn pIn_basis]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  obtain ⟨hz, -, hs⟩ := (mem_PT u x).mp hx
  rw [in_basis _ h1 _ TB u hua G p2 p8 p11 x hz hs]
  simp only [oamp, pEnc, ampC_lookup]

include hT in
/-- the `ensures` family column -/
theorem p_out_col (α : ℕ → ℂ) :
    Ket.toVec gDefs (pFuel F u) (ampC c α) (u "dim") (pfam pOut) =
      famCol (u "dim") (PT u) (pEnc u) (glab TB u (u "P")) α := by
  have h1 := pFuel_pos F u
  have G := p_geo (pFuel F u) h1 c u hu hr
  obtain ⟨p2, p8, p11, -⟩ := p_layout (pFuel F u) h1 c u hu hr
  have hua : ∀ s, (ampC c α).lookupVar s = (u s : ℂ) := fun s ↦ hu s
  rw [pfam_vector _ _ u hua pOut pOut_basis]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  obtain ⟨hz, -, -⟩ := (mem_PT u x).mp hx
  rw [out_basis _ h1 _ TB u hua hT G p2 p8 p11 x (by unfold pFuel OnePrimeFramed.ovh; omega) hz]
  simp only [oamp, pEnc, ampC_lookup]

include ht hb hT in
/-- the framed `gPrimes` row on a pair of its members -/
theorem p_pair (p q : Nat × Nat × Nat) (hp : p ∈ PT u) (hq : q ∈ PT u) :
    forgetRest (u "dim") (pR u) (c_eval (loopC TB u aenv tb (u "P"))
        (outerOf (u "dim") (glab TB u 0 p) (glab TB u 0 q))) =
      forgetRest (u "dim") (pR u) (outerOf (u "dim") (glab TB u (u "P") p) (glab TB u (u "P") q)) :=
  family_pair prow gDefs (pFuel F u) (u "dim") (ampC c) (loopC TB u aenv tb (u "P"))
    { ket := pfam pIn } { ket := pfam pOut } (pR u) prow_assumes prow_ensures rfl rfl (PT u)
    (pEnc u) (pEnc_inj u) (glab TB u 0) (glab TB u (u "P")) (p_in_col F c TB u hu hr)
    (p_out_col F c TB u hu hT hr) (p_rest F c u hu hr)
    (fun α ↦ p_blockAt F (ampC c α) TB u aenv tb (fun s ↦ hu s) (fun n ↦ ht n) (fun n ↦ hb n) hT
      (hr_ampP F c u hr α)) p q hp hq

end pair

end FormalRV.Audit.Gidney2025.PrimesFramed
