import FormalRV.Audit.AliceBob.Semantic.Approx.Run

/-!
# The `abApproxModexp` row at its body's lowering

This module proves the row of `abApproxModexp` at its body's lowering `abACmd` (the mask, the prime loop
`abLoopC` and the tail, in the parsed order). The `assumes` family is the clean input family
(`ab_a_in_density`); the mask, the prime loop and the tail carry it to the output family
(`ab_approx_run`); and once every record is forgotten the state is the `ensures` family
(`ab_a_out_density`, `ab_a_rest`). `ab_a_blockAt` proves the row at one context, and `ab_a_block` and
`ab_a_row` give the block and the row at the body's lowering.

The row's columns are Gidney2025's families `famIn` and `famOut` (`abarow_assumes_fam`,
`abarow_ensures_fam`), so their vectors, their wires and the writers' labels are that audit's
(`Composition/ApproxModexp/ApproxBlock`, `ApproxBasis`, `ApproxBasis2`). The module follows Gidney2025's
`Composition/ApproxModexp/ApproxRow` (`a_blockAt`, `a_block`, `a_row`), which reads the `gApproxModexp`
row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Approx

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
open ApproxFramed (famIn famOut labA A0 aoutAmp aFuel aFuel_two tv tv_cb tw_tv famIn_vector
  famOut_vector famIn_wires_of famOut_wires_sub ain_covers ain_basis aout_basis aout_mem mem_A0)
open ResourceProof (gDefs)
open OnePrimeFramed (pW)
open PrimesFramed (pre PT mem_PT pR pFuel)
open TailFramed (tR tamp)
open HoareTailRow (tailWidth)
open HoareDlogTables (Tables)

section row
variable (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
  (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (aFuel F u) c abarow.requires)
include hu hr

/-- the `assumes` names every wire -/
theorem ab_a_in_names :
    restWires (u "dim") (Ket.wires gDefs (aFuel F u) c famIn) = [] := by
  have N := ab_approx_num _ (aFuel_two F u) c u hu hr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  exact hno (famIn_wires_of _ c u hu q
    (ain_covers _ (aFuel_two F u) c u hu N.lay N.D2 N.clD N.W3a2 (0, 0) q hlt))

/-- the `assumes` column is the clean input family -/
theorem ab_a_in_density :
    Ket.toVec gDefs (aFuel F u) c (u "dim") famIn *
        (Ket.toVec gDefs (aFuel F u) c (u "dim") famIn)ᴴ =
      superOf (u "dim") (A0 u) (tamp c u) (fun x ↦ labA u x.1 x.2 0 0) := by
  have N := ab_approx_num _ (aFuel_two F u) c u hu hr
  rw [famIn_vector _ c u hu, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  exact ain_basis _ (aFuel_two F u) c u hu N.lay N.D2 N.clD N.W3a2 x ((mem_A0 u x).mp hx).1

include hT in
/-- the `ensures` column is the output family -/
theorem ab_a_out_density :
    Ket.toVec gDefs (aFuel F u) c (u "dim") famOut *
        (Ket.toVec gDefs (aFuel F u) c (u "dim") famOut)ᴴ =
      superOf (u "dim") (PT u) (aoutAmp c u)
        (fun t ↦ labA u t.1 t.2.1 0 ((t.2.2 + pre TB u (u "P") t.2.1) % u "trunc")) := by
  have N := ab_approx_num _ (aFuel_two F u) c u hu hr
  rw [famOut_vector _ c u hu, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  exact aout_basis _ (aFuel_two F u) c TB u hu hT N.lay N.D2 N.clD N.W3a2 x
    (by unfold aFuel pFuel OnePrimeFramed.ovh; omega) ((mem_PT u x).mp hx).1

/-- every record the callees forget is unnamed by the `ensures` -/
theorem ab_a_rest (q : Nat) (hq : q ∈ tR (tv u) ++ (pR u ++ [])) :
    q < u "dim" ∧ q ∈ restWires (u "dim") (Ket.wires gDefs (aFuel F u) c famOut) := by
  have N := ab_approx_num _ (aFuel_two F u) c u hu hr
  have L := N.lay
  have := L.crec; have := L.G.rec_top; have := L.G.recTop_dim
  have hmem : q < u "dim" ∧ ((u "cb" ≤ q ∧ q < u "cb" + (u "P" * pW u + tailWidth u)) ∨
      (u "recBase" ≤ q ∧ q < u "recTop")) := by
    rw [List.append_nil, List.mem_append] at hq
    rcases hq with h | h
    · unfold tR at h
      obtain ⟨h1, h2⟩ := List.mem_filter.mp h
      have h2 := of_decide_eq_true h2
      simp only [tv_cb, tw_tv] at h2
      exact ⟨List.mem_range.mp h1, Or.inl ⟨by omega, by omega⟩⟩
    · unfold pR at h
      obtain ⟨h1, h2⟩ := List.mem_filter.mp h
      have h2 := of_decide_eq_true h2
      refine ⟨List.mem_range.mp h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl ⟨h2.1, by omega⟩
      · exact Or.inr h2
  refine ⟨hmem.1, ?_⟩
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨hmem.1, fun hn ↦ ?_⟩
  obtain ⟨x, hx⟩ := famOut_wires_sub _ c q hn
  have := ((aout_mem _ (aFuel_two F u) c u hu L N.D2 N.clD N.W3a2 x q).mp hx).2
  rcases hmem.2 with h | h
  · exact this.1 h
  · exact this.2 h

include ht hb hT in
/-- the `abApproxModexp` row at one context, from the mask's and the tail's rows and the prime
loop's stage -/
theorem ab_a_blockAt : BlockAt abarow gDefs (aFuel F u) c (u "dim") (abACmd TB u aenv tb) := by
  intro ρ hρ
  have hin : ρ = superOf (u "dim") (A0 u) (tamp c u) (fun x ↦ labA u x.1 x.2 0 0) := by
    have h' := hρ
    unfold AssertionHolds at h'
    rw [abarow_assumes_fam] at h'
    have e := (satisfiesKetStab_eq_full _ _ _ _ _ ρ (ab_a_in_names F c u hu hr)).mp h'
    rw [e]
    exact ab_a_in_density F c u hu hr
  show postHolds gDefs (aFuel F u) c (u "dim") abarow.ensures abarow.ensures
    (c_eval (abACmd TB u aenv tb) ρ)
  rw [abarow_ensures_fam]
  change satisfiesKetStab gDefs (aFuel F u) c (u "dim") famOut (c_eval (abACmd TB u aenv tb) ρ)
  unfold satisfiesKetStab
  dsimp only
  have hfit : ∀ w ∈ tR (tv u) ++ (pR u ++ []), w < u "dim" := fun w hw ↦
    (ab_a_rest F c u hu hr w hw).1
  have hsub : ∀ w ∈ tR (tv u) ++ (pR u ++ []),
      w ∈ restWires (u "dim") (Ket.wires gDefs (aFuel F u) c famOut) := fun w hw ↦
    (ab_a_rest F c u hu hr w hw).2
  rw [ab_a_out_density F c TB u hu hT hr, ← forgetRest_absorb_subset _ _ _ hsub hfit,
    ← forgetRest_absorb_subset _ _ _ hsub hfit (superOf _ _ _ _), hin]
  simp only [abACmd, c_eval_useq]
  exact congrArg _ (ab_approx_run F c TB u aenv tb hu ht hb hT hr)

end row

/-- the `abApproxModexp` block at its body's lowering -/
theorem ab_a_block (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    Block abarow gDefs (aFuel F u) c (u "dim") (abACmd TB u aenv tb) := by
  unfold Block
  rw [abarow_binders_amp]
  intro α hr
  exact ab_a_blockAt F _ TB u aenv tb (fun s ↦ by simpa [Ctx.lookupVar] using! hu s)
    (fun n ↦ by simpa [Ctx.lookupArr] using! ht n) (fun n ↦ by simpa [Ctx.lookupArr] using! hb n) hT hr

/-- the `abApproxModexp` row at its body's lowering -/
theorem ab_a_row (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    SourceRow abarow gDefs (aFuel F u) c (u "dim") (abACmd TB u aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ abarow_given_none).mpr (ab_a_block F c TB u aenv tb hu ht hb hT)

#verify_clean ab_a_blockAt
#verify_clean ab_a_block
#verify_clean ab_a_row

end FormalRV.Audit.AliceBob.Semantic.Approx
