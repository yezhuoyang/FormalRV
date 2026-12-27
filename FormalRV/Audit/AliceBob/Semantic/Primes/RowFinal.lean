import FormalRV.Audit.AliceBob.Semantic.Primes.Loop
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesRowBlock

/-!
# The `abPrimes` row at the prime loop

This module proves that the `abPrimes` row holds at the prime loop's command `abLoopC`: the `assumes`
family is the loop family before the first prime, the loop carries it prime by prime (`ab_loop_inv`), and
once every prime's records are forgotten the state is the `ensures` family. `ab_p_blockAt` gives the row
at one context, `ab_p_block` the block at the prime loop, and `ab_p_row` the row. It follows Gidney2025's
`PrimesRow/PrimesRowFinal` (`p_blockAt`, `p_block`, `p_row`).

The row's columns are Gidney2025's family `pfam` on its writers `pIn` and `pOut`, so the columns are read
by Gidney2025's `in_basis`, `out_basis`, `pIn_covers` and `pOut_mem`, which take the layout facts and not
the `requires`; this module supplies the layout from the `abPrimes` row's `requires` (`ab_in_density`,
`ab_out_density`, `ab_in_names_all`, `ab_Bk_rest`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Primes

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.BasisForget (mem_restWires)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.PrimesFramed
open ResourceProof (gDefs)
open OnePrimeFramed (pW rs oamp)
open HoareDlogTables (Tables)

section row
variable (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (pFuel F u) c abprow.requires)
include hu hr

/-- the `assumes` column is the loop family before the first prime -/
theorem ab_in_density :
    Ket.toVec gDefs (pFuel F u) c (u "dim") (pfam pIn) *
        (Ket.toVec gDefs (pFuel F u) c (u "dim") (pfam pIn))ᴴ =
      superOf (u "dim") (PT u) (oamp c u) (glab TB u 0) := by
  have h1 := pFuel_pos F u
  have G := ab_p_geo (pFuel F u) h1 c u hu hr
  obtain ⟨p2, p8, p11, -⟩ := ab_p_layout (pFuel F u) h1 c u hu hr
  rw [pfam_vector (pFuel F u) c u hu pIn pIn_basis, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  obtain ⟨hz, -, hs⟩ := (mem_PT u x).mp hx
  exact in_basis (pFuel F u) h1 c TB u hu G p2 p8 p11 x hz hs

include hT in
/-- the `ensures` column is the loop family after the last prime -/
theorem ab_out_density :
    Ket.toVec gDefs (pFuel F u) c (u "dim") (pfam pOut) *
        (Ket.toVec gDefs (pFuel F u) c (u "dim") (pfam pOut))ᴴ =
      superOf (u "dim") (PT u) (oamp c u) (glab TB u (u "P")) := by
  have h1 := pFuel_pos F u
  have G := ab_p_geo (pFuel F u) h1 c u hu hr
  obtain ⟨p2, p8, p11, -⟩ := ab_p_layout (pFuel F u) h1 c u hu hr
  rw [pfam_vector (pFuel F u) c u hu pOut pOut_basis, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  obtain ⟨hz, -, -⟩ := (mem_PT u x).mp hx
  exact out_basis (pFuel F u) h1 c TB u hu hT G p2 p8 p11 x
    (by unfold pFuel OnePrimeFramed.ovh; omega) hz

/-- the `assumes` names every wire -/
theorem ab_in_names_all :
    restWires (u "dim") (Ket.wires gDefs (pFuel F u) c (pfam pIn)) = [] := by
  have h1 := pFuel_pos F u
  have G := ab_p_geo (pFuel F u) h1 c u hu hr
  obtain ⟨p2, p8, p11, -⟩ := ab_p_layout (pFuel F u) h1 c u hu hr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  exact hno (pfam_wires_of (pFuel F u) c u hu pIn q
    (pIn_covers (pFuel F u) h1 c u hu G p2 p8 p11 (0, 0, 0) q hlt))

/-- every record the primes forget is unnamed by the `ensures` -/
theorem ab_Bk_rest (q : Nat) (hq : q ∈ Bk u (u "P")) :
    q < u "dim" ∧ q ∈ restWires (u "dim") (Ket.wires gDefs (pFuel F u) c (pfam pOut)) := by
  have h1 := pFuel_pos F u
  have G := ab_p_geo (pFuel F u) h1 c u hu hr
  obtain ⟨p2, p8, p11, -⟩ := ab_p_layout (pFuel F u) h1 c u hu hr
  have := G.recs; have := G.rec_top
  obtain ⟨j, hj, hm⟩ := (mem_Bk u q _).mp hq
  obtain ⟨hlt, hm⟩ := (mem_oR_vk u j q).mp hm
  have hp1 : (j + 1) * pW u ≤ u "P" * pW u := Nat.mul_le_mul_right _ hj
  have hp2 : (j + 1) * rs u ≤ u "P" * rs u := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at hp1 hp2
  refine ⟨hlt, ?_⟩
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨hlt, fun hn ↦ ?_⟩
  obtain ⟨x, hx⟩ := pfam_wires_sub (pFuel F u) c pOut q hn
  have := ((pOut_mem (pFuel F u) h1 c u hu G p2 p8 p11 x q).mp hx).2
  omega

include ht hb hT in
/-- the `abPrimes` row at one context, from the prime loop -/
theorem ab_p_blockAt :
    BlockAt abprow gDefs (pFuel F u) c (u "dim") (abLoopC TB u aenv tb (u "P")) := by
  intro ρ hρ
  have hin : ρ = superOf (u "dim") (PT u) (oamp c u) (glab TB u 0) := by
    have h' := hρ
    unfold AssertionHolds at h'
    rw [abprow_assumes_pfam] at h'
    have e := (satisfiesKetStab_eq_full _ _ _ _ _ ρ (ab_in_names_all F c u hu hr)).mp h'
    rw [e]
    exact ab_in_density F c TB u hu hr
  show postHolds gDefs (pFuel F u) c (u "dim") abprow.ensures abprow.ensures
    (c_eval (abLoopC TB u aenv tb (u "P")) ρ)
  rw [abprow_ensures_pfam]
  change satisfiesKetStab gDefs (pFuel F u) c (u "dim") (pfam pOut)
    (c_eval (abLoopC TB u aenv tb (u "P")) ρ)
  unfold satisfiesKetStab
  dsimp only
  have hfit : ∀ w ∈ Bk u (u "P"), w < u "dim" := fun w hw ↦ (ab_Bk_rest F c u hu hr w hw).1
  have hsub : ∀ w ∈ Bk u (u "P"),
      w ∈ restWires (u "dim") (Ket.wires gDefs (pFuel F u) c (pfam pOut)) :=
    fun w hw ↦ (ab_Bk_rest F c u hu hr w hw).2
  have I := ab_loop_inv F c TB u aenv tb hu ht hb hT hr (oamp c u) (u "P") le_rfl
  have hbr := I.br 0 (by simp)
  rw [HoareLoop1Coherent.keyBranch_nil] at hbr
  rw [ab_out_density F c TB u hu hT hr, ← forgetRest_absorb_subset _ _ _ hsub hfit,
    ← forgetRest_absorb_subset _ _ _ hsub hfit (superOf _ _ _ _), hin]
  exact congrArg _ hbr

end row

/-- the `abPrimes` block at the prime loop -/
theorem ab_p_block (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    Block abprow gDefs (pFuel F u) c (u "dim") (abLoopC TB u aenv tb (u "P")) := by
  unfold Block
  rw [abprow_binders_amp]
  intro α hr
  exact ab_p_blockAt F _ TB u aenv tb (fun s ↦ by simpa [Ctx.lookupVar] using! hu s)
    (fun n ↦ by simpa [Ctx.lookupArr] using! ht n) (fun n ↦ by simpa [Ctx.lookupArr] using! hb n) hT hr

/-- the `abPrimes` row at the prime loop -/
theorem ab_p_row (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    SourceRow abprow gDefs (pFuel F u) c (u "dim") (abLoopC TB u aenv tb (u "P")) :=
  (sourceRow_none _ _ _ _ _ _ abprow_given_none).mpr (ab_p_block F c TB u aenv tb hu ht hb hT)

#verify_clean ab_p_blockAt
#verify_clean ab_p_block
#verify_clean ab_p_row

end FormalRV.Audit.AliceBob.Semantic.Primes
