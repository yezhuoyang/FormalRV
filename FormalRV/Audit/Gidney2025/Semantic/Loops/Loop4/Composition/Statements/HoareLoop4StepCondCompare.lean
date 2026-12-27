import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Statements.HoareLoop4StepCondLookup

/-!
# Fourth-loop step: comparator on the conditional branch

This module carries the fourth-loop step's comparator on the conditional branch, through its parsed row, as
the carry phase of the two helper rails on every admitted cross term of a retained pair-sum marginal.
`HoareCompareConsume.carry_row_on_pair` gives the carry phase `carryPhase` on every admitted cross term, and
`cond_compare_stage` passes the marginal through the comparator, forgetting its record band `cmpRecs`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareCompareConsume

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open HoareCompareCoherent
open ResourceProof (gDefs gCmpReq)

/-- The comparator's carry phase read from the helper's two rails. -/
noncomputable def carryPhase (off n : Nat) (f : Nat → Bool) : ℂ :=
  HoareCompareSweep.comparisonPhase n (bitWord (fun k ↦ f (off + 3 * k)) n)
    (bitWord (fun k ↦ f (off + (3 * k + 1))) n)

/-- The parsed comparison row gives the carry phase on every admitted cross term. Only the
comparator's records are forgotten. -/
theorem carry_row_on_pair (F : Nat) (c : Ctx) (dim off n cb : Nat)
    (hv : Values c dim off n cb) (h : LayoutAt dim off n cb) (f g : Nat → Bool)
    (hf : StrictCells off n cb f) (hg : StrictCells off n cb g)
    (rs : List Nat) (hrs : ∀ w, cb ≤ w → w < cb + n → w ∈ rs) (C : BaseCom dim)
    (callee : underBinders gDefs (F + 1) gCmpReq.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc dim C)) :
    forgetRest dim rs (c_eval C (outerOf dim f g)) =
      forgetRest dim rs
        ((carryPhase off n f * star (carryPhase off n g)) • outerOf dim f g) := by
  obtain ⟨hn, hcb, hd⟩ := h
  let a := fun u : Nat → Bool ↦ bitWord (fun k ↦ u (off + 3 * k)) n
  let b := fun u : Nat → Bool ↦ bitWord (fun k ↦ u (off + (3 * k + 1))) n
  let p := fun u : Nat → Bool ↦ ((bitWord u dim, a u + 2 ^ n * b u) : Index)
  have hbl (u : Nat → Bool) : b u < 2 ^ n := bitWord_lt _ _
  have hal (u : Nat → Bool) : a u < 2 ^ n := bitWord_lt _ _
  have hp (u : Nat → Bool) : p u ∈ indices dim n :=
    (mem_indices dim n _).mpr ⟨bitWord_lt _ _, FormalRV.Audit.Gidney2025.HoareCascadeCells.packed_lt n _ _ (hal u) (hbl u)⟩
  have hlab (u : Nat → Bool) (hu : StrictCells off n cb u) :
      ∀ q < dim, u q = lab off n cb (p u).1 (p u).2 q := by
    apply lab_of_facts dim off n cb (a u) (b u) (hal u) u
    · intro i hi
      exact (testBit_bitWord (fun k ↦ u (off + 3 * k)) n i hi).symm
    · intro i hi
      exact (testBit_bitWord (fun k ↦ u (off + (3 * k + 1))) n i hi).symm
    · exact hu.1
    · exact hu.2.1
    · exact hu.2.2
  have hphase (u : Nat → Bool) : phase n true (p u) = carryPhase off n u := by
    simp only [phase, ite_true, p, pack_mod n _ _ (hal u), pack_shr n _ _ (hal u)]
    rfl
  rw [row_on_pair F c dim off n cb hv ⟨hn, hcb, hd⟩ (p f) (p g) (hp f) (hp g) f g
      (hlab f hf) (hlab g hg) rs hrs C callee, hphase f, hphase g]

#verify_clean carry_row_on_pair

end FormalRV.Audit.Gidney2025.HoareCompareConsume

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open ResourceProof (gDefs gCmpReq)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4LookupPrefix (tailBase)
open FormalRV.QParamSpec.Hoare (fit_app)
open ReadoutGraphSupport (Meets marginal_stage satCells_of_marginal evalLin
  supported_of_satCells meets_invariant)
open scoped BigOperators ComplexOrder

/-- The comparator's record band. -/
def cmpRecs (v : String → Nat) : List Nat :=
  HoareAddNoCarryCoherent.recs (cmpBase v) (v "f" + 1)

/-- The comparator passes a retained pair-sum marginal, multiplying each pair by the carry
phases of its two labels. -/
theorem cond_compare_stage (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (cmpRow : underBinders gDefs (F + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
      SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
        BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))
    (K : List Nat) (hK : ∀ q ∈ K, v "cb" ≤ q ∧ q < cmpBase v)
    (sigma : DensityMat (v "dim")) (hpos : sigma.PosSemidef)
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (hmeet : ∀ x ∈ T, w x ≠ 0 →
      Meets (carryZ v ++ flagC v ++ recCmp v) (Fl x) ∧
        Meets (carryZ v ++ flagC v ++ recCmp v) (Gl x))
    (he : forgetRest (v "dim") K sigma =
      forgetRest (v "dim") K (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x))) :
    let sp := HoareCompareConsume.carryPhase (v "accBase") (v "f" + 1)
    forgetRest (v "dim") (cmpRecs v ++ K) (c_eval (cmpCmd v) sigma) =
      forgetRest (v "dim") (cmpRecs v ++ K) (∑ x ∈ T,
        (w x * (sp (Fl x) * star (sp (Gl x)))) • outerOf (v "dim") (Fl x) (Gl x)) := by
  intro sp
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := HoareLoop4StepCoherent.bands v h
  have := acc_addr v h; have := h.addr_pp; have := h.f1; have := h.pp_top; have := h.top_cb
  have hbd := h.band_dim
  have hacc : v "accBase" + 3 * (v "f" + 2) ≤ v "cb" := by
    have h1 := acc_addr v h; have h2 := h.addr_pp; have h3 := h.pp_top; have h4 := h.top_cb
    have h5 := Nat.two_pow_pos (v "w4")
    omega
  have hcbd : v "cb" ≤ v "dim" := by
    have h1 := h.band_dim
    omega
  have hn : 2 ≤ v "f" + 1 := by omega
  obtain ⟨hcb, hd⟩ := cmp_geometry v h
  have hL : HoareCompareCoherent.LayoutAt (v "dim") (v "accBase") (v "f" + 1) (cmpBase v) :=
    ⟨hn, hcb, hd⟩
  have hflag : flag v = v "accBase" + (3 * (v "f" + 1) + 2) := by
    unfold flag ModAddBackRow.flagW; omega
  have hKdim : ∀ q ∈ K, q < v "dim" := fun q hq ↦ by have := hK q hq; omega
  have hR : ∀ q ∈ cmpRecs v, q < v "dim" := fun q hq ↦ by
    obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
    omega
  let L := carryZ v ++ flagC v ++ recCmp v
  have hLfit : ∀ p ∈ L, p.1 < v "dim" :=
    fit_app (fit_app (carryZ_fit v h) (flagC_fit v h)) (recCmp_fit v h)
  have hLK : ∀ p ∈ L, ∀ q ∈ K, p.1 ≠ q := by
    intro p hp q hq
    have := hK q hq
    simp only [L, carryZ, flagC, recCmp, flag, ModAddBackRow.flagW, List.mem_append,
      FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells, List.mem_singleton] at hp
    rcases hp with (⟨k, hk, rfl⟩ | rfl) | ⟨k, hk, rfl⟩ <;> dsimp only <;> omega
  have cells (u : Nat → Bool) (hu : Meets L u) :
      HoareCompareConsume.StrictCells (v "accBase") (v "f" + 1) (cmpBase v) u := by
    refine ⟨fun i hi ↦ ?_, ?_, fun k hk ↦ ?_⟩
    · have := hu _ (List.mem_append_left _ (List.mem_append_left _
        ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨i, hi, rfl⟩)))
      simpa only [Nat.zero_testBit, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using! this
    · rw [← hflag]
      exact hu _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    · exact hu _ (List.mem_append_right _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
  have hsupp := supported_of_satCells L hLfit sigma
    (satCells_of_marginal K hKdim L hLfit hLK sigma hpos T w Fl Gl he hmeet)
  have hrail (u u' : Nat → Bool) (hoff : ∀ q, q < v "dim" → q ∉ K → u q = u' q) :
      sp u = sp u' := by
    have hlt (q : Nat) (hq : q < v "cb") : q ∉ K := fun hm ↦ by have := (hK q hm).1; omega
    simp only [sp, HoareCompareConsume.carryPhase]
    rw [bitWord_congr _ _ _ (fun k hk ↦ hoff _ (by omega) (hlt _ (by omega))),
      bitWord_congr (fun k ↦ u (v "accBase" + (3 * k + 1)))
        (fun k ↦ u' (v "accBase" + (3 * k + 1))) _
        (fun k hk ↦ hoff _ (by omega) (hlt _ (by omega)))]
  exact marginal_stage K (cmpRecs v) hKdim hR (Meets L) (meets_invariant K L hLfit hLK)
    (evalLin (cmpCmd v)) (fun f g ↦ sp f * star (sp g)) id (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ hoff q hq hr ↦ hoff q hq hr)
    (fun f g f' g' _ _ _ _ hoff ↦ by
      show sp f * star (sp g) = sp f' * star (sp g')
      rw [hrail f f' (fun q hq hr ↦ (hoff q hq hr).1),
        hrail g g' (fun q hq hr ↦ (hoff q hq hr).2)])
    (fun f g hf hg ↦ HoareCompareConsume.carry_row_on_pair F (cmpCtx c v) (v "dim")
      (v "accBase") (v "f" + 1) (cmpBase v) (cmp_values c v) hL f g
      (cells f hf) (cells g hg) (cmpRecs v ++ K)
      (fun q hlo hhi ↦ List.mem_append_left _ ((HoareAddNoCarryCoherent.mem_recs _ _ _).mpr
        ⟨q - cmpBase v, by omega, by omega⟩))
      (cmpCmd v) cmpRow)
    sigma hsupp T w Fl Gl hmeet he

#verify_clean cond_compare_stage

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
