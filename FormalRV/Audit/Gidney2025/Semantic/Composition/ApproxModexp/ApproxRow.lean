import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxRun3

/-!
# Framed approximate modexp row at its body's lowering

This module proves the framed `gApproxModexp` row at its body's lowering `aCmd` (the mask, the prime
loop and the tail, in the parsed order). The `assumes` family is the clean input family
(`a_in_density`); the mask, the prime loop and the tail carry it through their own framed rows; and once
every record is forgotten the state is the `ensures` family (`a_out_density`, `a_rest`). `a_blockAt`
proves the row at one context from its callees' rows, and `a_block` and `a_row` give the block and the row
at the body's lowering from the callees' parsed rows.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.ApproxFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.BasisForget (mem_restWires)
open ResourceProof (gDefs)
open OnePrimeFramed (pW)
open PrimesFramed (pre PT mem_PT pR loopC pFuel)
open TailFramed (tR tamp)
open HoareTailRow (tailWidth)
open ScatterBandFramed (wire)
open FormalRV.QParam.Ex1W (hBandComW)
open HoareDlogTables (Tables)

/-- the body's lowering, in the parsed order: the mask, the prime loop, the tail -/
noncomputable def aCmd (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) : BaseCom (u "dim") :=
  .useq (hBandComW (u "dim") (wire (u "accBase")) (u "maskBits"))
    (.useq (loopC TB u aenv tb (u "P")) (HoareTailRow.command (tv u) aenv tb : BaseCom (u "dim")))

section row
variable (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (aFuel F u) c arow.requires)
include hu hr

/-- the `assumes` names every wire -/
theorem a_in_names :
    restWires (u "dim") (Ket.wires gDefs (aFuel F u) c famIn) = [] := by
  have L := a_lay F c u hu hr
  obtain ⟨p4, p10, p13, -⟩ := a_facts _ (aFuel_two F u) c u hu hr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  exact hno (famIn_wires_of _ c u hu q
    (ain_covers _ (aFuel_two F u) c u hu L p4 p10 p13 (0, 0) q hlt))

/-- the `assumes` column is the clean input family -/
theorem a_in_density :
    Ket.toVec gDefs (aFuel F u) c (u "dim") famIn *
        (Ket.toVec gDefs (aFuel F u) c (u "dim") famIn)ᴴ =
      superOf (u "dim") (A0 u) (tamp c u) (fun x ↦ labA u x.1 x.2 0 0) := by
  have L := a_lay F c u hu hr
  obtain ⟨p4, p10, p13, -⟩ := a_facts _ (aFuel_two F u) c u hu hr
  rw [famIn_vector _ c u hu, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  exact ain_basis _ (aFuel_two F u) c u hu L p4 p10 p13 x ((mem_A0 u x).mp hx).1

include hT in
/-- the `ensures` column is the output family -/
theorem a_out_density :
    Ket.toVec gDefs (aFuel F u) c (u "dim") famOut *
        (Ket.toVec gDefs (aFuel F u) c (u "dim") famOut)ᴴ =
      superOf (u "dim") (PT u) (aoutAmp c u)
        (fun t ↦ labA u t.1 t.2.1 0 ((t.2.2 + pre TB u (u "P") t.2.1) % u "trunc")) := by
  have L := a_lay F c u hu hr
  obtain ⟨p4, p10, p13, -⟩ := a_facts _ (aFuel_two F u) c u hu hr
  rw [famOut_vector _ c u hu, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  exact aout_basis _ (aFuel_two F u) c TB u hu hT L p4 p10 p13 x
    (by unfold aFuel pFuel OnePrimeFramed.ovh; omega) ((mem_PT u x).mp hx).1

/-- every record the callees forget is unnamed by the `ensures` -/
theorem a_rest (q : Nat) (hq : q ∈ tR (tv u) ++ (pR u ++ [])) :
    q < u "dim" ∧ q ∈ restWires (u "dim") (Ket.wires gDefs (aFuel F u) c famOut) := by
  have L := a_lay F c u hu hr
  obtain ⟨p4, p10, p13, -⟩ := a_facts _ (aFuel_two F u) c u hu hr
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
  have := ((aout_mem _ (aFuel_two F u) c u hu L p4 p10 p13 x q).mp hx).2
  rcases hmem.2 with h | h
  · exact this.1 h
  · exact this.2 h

include ht hb hT in
/-- the framed `gApproxModexp` row at one context, from its callees' rows -/
theorem a_blockAt : BlockAt arow gDefs (aFuel F u) c (u "dim") (aCmd TB u aenv tb) := by
  intro ρ hρ
  have hin : ρ = superOf (u "dim") (A0 u) (tamp c u) (fun x ↦ labA u x.1 x.2 0 0) := by
    have h' := hρ
    unfold AssertionHolds at h'
    rw [arow_assumes] at h'
    have e := (satisfiesKetStab_eq_full _ _ _ _ _ ρ (a_in_names F c u hu hr)).mp h'
    rw [e]
    exact a_in_density F c u hu hr
  show postHolds gDefs (aFuel F u) c (u "dim") arow.ensures arow.ensures
    (c_eval (aCmd TB u aenv tb) ρ)
  rw [arow_ensures]
  change satisfiesKetStab gDefs (aFuel F u) c (u "dim") famOut (c_eval (aCmd TB u aenv tb) ρ)
  unfold satisfiesKetStab
  dsimp only
  have hfit : ∀ w ∈ tR (tv u) ++ (pR u ++ []), w < u "dim" := fun w hw ↦
    (a_rest F c u hu hr w hw).1
  have hsub : ∀ w ∈ tR (tv u) ++ (pR u ++ []),
      w ∈ restWires (u "dim") (Ket.wires gDefs (aFuel F u) c famOut) := fun w hw ↦
    (a_rest F c u hu hr w hw).2
  rw [a_out_density F c TB u hu hT hr, ← forgetRest_absorb_subset _ _ _ hsub hfit,
    ← forgetRest_absorb_subset _ _ _ hsub hfit (superOf _ _ _ _), hin]
  simp only [aCmd, c_eval_useq]
  exact congrArg _ (approx_run F c TB u aenv tb hu ht hb hT hr)

end row

/-- the framed `gApproxModexp` block at its body's lowering -/
theorem a_block (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    Block arow gDefs (aFuel F u) c (u "dim") (aCmd TB u aenv tb) := by
  unfold Block
  rw [arow_binders]
  intro α hr
  exact a_blockAt F _ TB u aenv tb (fun s ↦ by simpa [Ctx.lookupVar] using! hu s)
    (fun n ↦ by simpa [Ctx.lookupArr] using! ht n) (fun n ↦ by simpa [Ctx.lookupArr] using! hb n) hT hr

/-- the framed `gApproxModexp` row at its body's lowering, from its callees' parsed rows -/
theorem a_row (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    SourceRow arow gDefs (aFuel F u) c (u "dim") (aCmd TB u aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ arow_given).mpr (a_block F c TB u aenv tb hu ht hb hT)

end FormalRV.Audit.Gidney2025.ApproxFramed
