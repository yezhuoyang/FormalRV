import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopRow4
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopRecover
import FormalRV.Shor.EkeraHastad.RecoverEvent

/-!
# `gidney2025` judged by single-shot recovery

This module states and proves the row `trowRec`: the parsed `gidney2025` row with its `outcomes` column
replaced by the Ekerå–Håstad recoverable test `recPred` on the same two record words (the shape
`RecoverEvent.recoverableTest` of a source's `ehRecoverable` define). The record words are the ones the
parsed event reads (`tBand1`, `tBand2`: the two measured frequencies as recorded, finding S14). On a
basis index the test is `Recoverable` of the index's key (`rec_event_key`), so the outcome column is a
bound on the program's mass of the recoverable event (`rec_top_outcomes_iff`), and under the paper's
Assumption 2 for that event and a margin it holds (`rec_top_outcomes`). Everything else of the row is
`trow`'s.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisReadoutEvent
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open HoareLoop3Coherent (keyL)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open ApproxFramed (aCmd)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.Shor.EkeraHastad.RecoverEvent (recoverableTest holds_recoverableTest_iff Scope)

/-- **The recoverable test on the two record words**, as a source's
`ehRecoverable(mx - my, my, ehLogD, A, r₀, c[cb, cb + mx), c[base2, base2 + my))` expands. -/
def recPred (A r₀ : Nat) : SProp' :=
  recoverableTest (.sub (.var "mx") (.var "my")) (.var "my") (.var "ehLogD") (.lit A) (.lit r₀)
    tBand1 tBand2

/-- **`gidney2025` judged by single-shot recovery**: the parsed row with its `outcomes` column
`Pr[ recoverable ] ≥ b`. -/
def trowRec (A r₀ : Nat) (b : SExpr) : SpecBlock :=
  { trow with outcomes := .prPred (recPred A r₀) .ge b }

theorem rec_cBands (A r₀ : Nat) :
    (recPred A r₀).cBands =
      [((SExpr.var "cb"), (SExpr.var "cb").add (SExpr.var "mx")),
       (tBase2, tBase2.add (SExpr.var "my")),
       ((SExpr.var "cb"), (SExpr.var "cb").add (SExpr.var "mx"))] := by
  simp [recPred, recoverableTest, tBand1, tBand2, SProp'.cBands, SExpr.cBands]

/-- the context with the test's bound variable set reads every other name as before -/
theorem withVar_a_lookup (c : Ctx) (i : Nat) (name : String) (hn : name ≠ "a") :
    (c.withVar "a" (i : ℂ)).lookupVar name = c.lookupVar name := by
  simp [Ctx.withVar, Ctx.lookupVar, List.find?, Ne.symm hn, hn]

/-- The recoverable test on a context is `Recoverable` of the two record words as recorded. -/
theorem rec_source_event_iff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hm : 2 ≤ v "mx" - v "my") (hg : 1 ≤ v "gradBits") (A r₀ : Nat) :
    SProp'.holds gDefs (F + 1) c (recPred A r₀) ↔
      Recoverable (v "my") (v "mx" - v "my") (v "ehLogD") A r₀
        (bitWord (fun j ↦ c.regs (v "cb" + j)) (v "mx"))
        (bitWord (fun j ↦ c.regs
          (v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + j)) (v "my")) := by
  have hx : 1 ≤ v "mx" := by omega
  have hmxy : v "my" ≤ v "mx" := by omega
  -- every scope reads the program's names as `v` does
  have hscope : ∀ c', Scope c c' → ∃ v' : String → Nat,
      (∀ name, c'.lookupVar name = (v' name : ℂ)) ∧ c'.regs = c.regs ∧
        v' "cb" = v "cb" ∧ v' "mx" = v "mx" ∧ v' "my" = v "my" ∧
        v' "gradBits" = v "gradBits" := by
    rintro c' (rfl | ⟨i, rfl⟩)
    · exact ⟨v, hv, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨fun name ↦ if name = "a" then i else v name, fun name ↦ ?_, rfl, rfl, rfl, rfl,
        rfl⟩
      by_cases hn : name = "a"
      · subst hn; simp [Ctx.withVar, Ctx.lookupVar, List.find?]
      · rw [withVar_a_lookup c i name hn, hv name]; simp [hn]
  have hM : ∀ c', Scope c c' →
      SExpr.evalF gDefs F c' (.sub (.var "mx") (.var "my")) = ((v "mx" - v "my" : Nat) : ℂ) := by
    intro c' hc'
    obtain ⟨v', hv', -, -, hmx, hmy, -⟩ := hscope c' hc'
    rw [← hmx, ← hmy]
    exact valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv' "mx")) (valN_var _ _ _ _ _ (hv' "my"))
      (by omega)
  have hL : ∀ c', Scope c c' → SExpr.evalF gDefs F c' (.var "my") = ((v "my" : Nat) : ℂ) := by
    intro c' hc'
    obtain ⟨v', hv', -, -, -, hmy, -⟩ := hscope c' hc'
    rw [← hmy]; exact valN_var _ _ _ _ _ (hv' "my")
  have hJ : ∀ c', Scope c c' → SExpr.evalF gDefs F c' tBand1 =
      ((bitWord (fun j ↦ c.regs (v "cb" + j)) (v "mx") : Nat) : ℂ) := by
    intro c' hc'
    obtain ⟨v', hv', hregs, hcb, hmx, -, hgb⟩ := hscope c' hc'
    have := (t_source_words_value F c' v' hv' (by omega) (by omega)).1
    rw [this, hregs, hcb, hmx]
  have hK : SExpr.evalF gDefs F c tBand2 =
      ((bitWord (fun j ↦ c.regs
        (v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + j)) (v "my") : Nat) : ℂ) :=
    (t_source_words_value F c v hv hx hg).2
  have hD : SExpr.evalF gDefs F c (.var "ehLogD") = ((v "ehLogD" : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (hv "ehLogD")
  have hA : SExpr.evalF gDefs (F + 1) c (.lit A) = ((A : Nat) : ℂ) := evalF_lit_any _ _ _ _
  have hR : ∀ c', Scope c c' → SExpr.evalF gDefs (F + 1) c' (.lit r₀) = ((r₀ : Nat) : ℂ) :=
    fun c' _ ↦ evalF_lit_any _ _ _ _
  exact holds_recoverableTest_iff gDefs F c "u" "nMod" (by decide) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl hM hL hJ hD hK hA hR

/-- The probability reader of the recoverable test covers the same window as the parsed event's. -/
theorem rec_source_event_width (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hx : 1 ≤ v "mx") (hg : 1 ≤ v "gradBits") (A r₀ : Nat) :
    eventWidth gDefs F c (recPred A r₀) =
      v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + v "my" := by
  have h := t_source_event_width F c v hv hx hg
  unfold eventWidth at h ⊢
  rw [rec_cBands]
  rw [t_cBands] at h
  exact h

/-- **The recoverable outcome is a bound on the output's selected diagonal**: the mass of the
basis indices whose two record words, as recorded, are recoverable. -/
theorem rec_source_outcome_iff (F dim : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hm : 2 ≤ v "mx" - v "my") (hg : 1 ≤ v "gradBits")
    (hfit : c.recBase + v "cb" + v "mx" +
      (v "mx" - 1) * (v "gradBits" - 1) + v "my" ≤ dim) (ρ : DensityMat dim)
    (A r₀ : Nat) (b : SExpr) (bv : ℝ) (hb : (SExpr.evalF gDefs (F + 3) c b).re = bv) :
    specOutcomes (trowRec A r₀ b) gDefs (F + 3) c dim ρ ↔
      bv ≤ ∑ i : Fin (2 ^ dim),
        if Recoverable (v "my") (v "mx" - v "my") (v "ehLogD") A r₀
          (bitWord (fun j ↦
            nat_to_funbool dim i.val (c.recBase + (v "cb" + j))) (v "mx"))
          (bitWord (fun j ↦ nat_to_funbool dim i.val
            (c.recBase + (v "cb" + v "mx" +
              (v "mx" - 1) * (v "gradBits" - 1) + j))) (v "my"))
        then (ρ i i).re else 0 := by
  have hx : 1 ≤ v "mx" := by omega
  have width := rec_source_event_width (F + 3) c v hv hx hg A r₀
  have fit : c.recBase + eventWidth gDefs (F + 3) c (recPred A r₀) ≤ dim := by
    rw [width]
    omega
  unfold specOutcomes
  change _ ≤ (eventProb _ _ _ _ _ _).re ↔ _
  rw [hb, eventProb_re_eq_selected_sum gDefs (F + 3) c dim ρ (recPred A r₀) fit]
  simp only [Finset.sum_filter]
  apply Iff.of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let bits := fun j ↦ nat_to_funbool dim i.val (c.recBase + j)
  let cc : Ctx := { c with regs := Nat.testBit (bitWord bits
    (eventWidth gDefs (F + 3) c (recPred A r₀))) }
  have he := rec_source_event_iff (F + 2) cc v hv hm hg A r₀
  have hfirst := bitWord_subwindow bits (eventWidth gDefs (F + 3) c (recPred A r₀))
    (v "cb") (v "mx") (by rw [width]; omega)
  have hsecond := bitWord_subwindow bits (eventWidth gDefs (F + 3) c (recPred A r₀))
    (v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1)) (v "my")
    (by rw [width])
  dsimp only [cc] at he
  rw [hfirst, hsecond] at he
  rw [he]

/-- the program's mass of an event is its weight under the record distribution -/
theorem progMassOn_eq_sum (good : Nat → Prop) (T : Tables) (u : String → Nat) :
    progMassOn good T u =
      ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")), if good M then topDist T u M else 0 :=
  rfl

/-- the recoverable test read on a basis index is the recoverable event of the index's key -/
theorem rec_event_key (u : String → Nat) (c : Ctx) (hrb : c.recBase = u "top") (A r₀ : Nat)
    (i : Fin (2 ^ u "dim")) :
    Recoverable (u "my") (u "mx" - u "my") (u "ehLogD") A r₀
        (bitWord (fun j ↦
          nat_to_funbool (u "dim") i.val (c.recBase + (u "cb" + j))) (u "mx"))
        (bitWord (fun j ↦ nat_to_funbool (u "dim") i.val
          (c.recBase + (u "cb" + u "mx" +
            (u "mx" - 1) * (u "gradBits" - 1) + j))) (u "my")) ↔
      wordEv (recEv A r₀ u) u (keyL (W6 u) (labelOf (u "dim") i)) := by
  have e1 : bitWord (fun j ↦ nat_to_funbool (u "dim") i.val (c.recBase + (u "cb" + j)))
      (u "mx") = bitWord (fun j ↦ labelOf (u "dim") i (q1B u + j)) (u "mx") := by
    apply FormalRV.QParamSpec.Hoare.bitWord_congr
    intro j _
    show nat_to_funbool _ _ _ = nat_to_funbool _ _ _
    rw [hrb, q1B, Nat.add_assoc]
  have e2 : bitWord (fun j ↦ nat_to_funbool (u "dim") i.val
      (c.recBase + (u "cb" + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) + j))) (u "my") =
      bitWord (fun j ↦ labelOf (u "dim") i (q2B u + j)) (u "my") := by
    apply FormalRV.QParamSpec.Hoare.bitWord_congr
    intro j _
    show nat_to_funbool _ _ _ = nat_to_funbool _ _ _
    congr 1
    rw [hrb, q2B, q1B]
    omega
  have hw1 : bitWord (fun j ↦ labelOf (u "dim") i (q1B u + j)) (u "mx") < 2 ^ u "mx" :=
    bitWord_lt _ _
  rw [e1, e2, wordEv, recEv, keyL_W6, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw1,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hw1, zero_add]

section distOf
variable (c : Ctx) (T : Tables) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (N : TopNum u) (CA CM CP C1 C2 : BaseCom (u "dim"))
  (FM : Nat) (cM : Ctx) (hvM : HoareMzFramedRow.Values cM (vM u))
  (hblockM : Block HoareMzFramedRow.mzRow gDefs FM cM (u "dim") CM)
  (FP : Nat) (cP : Ctx) (hvP : GradientPrepFramed.Vals (u "dim") (u "gradBase") (u "gradBits") cP)
  (hblockP : Block GradientPrepFramed.row gDefs FP cP (u "dim") CP)
  (F1 : Nat) (c1 : Ctx) (hc1 : HoareQftMeasureValues.RowCtx (v1 u) c1)
  (hrow1 : SourceRow QftMeasureFramed.mrow gDefs (F1 + 2) c1 (u "dim") C1)
  (F2 : Nat) (c2 : Ctx) (hc2 : HoareQftMeasureValues.RowCtx (v2 u) c2)
  (hrow2 : SourceRow QftMeasureFramed.mrow gDefs (F2 + 2) c2 (u "dim") C2)
  (I2 : StartInv T u CA)
include hu N hvM hblockM hvP hblockP hc1 hrow1 hc2 hrow2 I2

/-- the recoverable outcome at the top's output is a bound on the record distribution -/
theorem rec_top_outcome_iff_of (F3 : Nat) (hrb : c.recBase = u "top")
    (hm : 2 ≤ u "mx" - u "my") (A r₀ : Nat) (b : SExpr) (bv : ℝ)
    (hb : (SExpr.evalF gDefs (F3 + 3) c b).re = bv) :
    specOutcomes (trowRec A r₀ b) gDefs (F3 + 3) c (u "dim") (ρ6 u CA CM CP C1 C2) ↔
      bv ≤ ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")),
        if wordEv (recEv A r₀ u) u M then topDist T u M else 0 := by
  have hrecs := N.recs; have hrtop := N.recTop; have hrd := N.recDim
  have hg2 := N.g2
  rw [rec_source_outcome_iff F3 (u "dim") c u hu hm (by omega) (by rw [hrb]; omega) _ A r₀ b bv
    hb]
  have hW6lt : ∀ w ∈ W6 u, w < u "dim" := by
    intro w hw
    unfold W6 at hw
    have hcb := cb_eq u N; have hmx := N.mx1
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨j, hj, rfl⟩ := (QftMeasureFramed.mem_Wr _ _ w).mp (by simpa using! h)
      simp only [Q1, HoareQftMeasureValues.inst, v1, q1B] at hj ⊢; simp at hj ⊢; omega
    · obtain ⟨j, hj, rfl⟩ := (QftMeasureFramed.mem_Wr _ _ w).mp h
      simp only [Q2, HoareQftMeasureValues.inst, v2, q2B, q1B] at hj ⊢; simp at hj ⊢; omega
  have hsum : (∑ i : Fin (2 ^ u "dim"),
      if Recoverable (u "my") (u "mx" - u "my") (u "ehLogD") A r₀
        (bitWord (fun j ↦
          nat_to_funbool (u "dim") i.val (c.recBase + (u "cb" + j))) (u "mx"))
        (bitWord (fun j ↦ nat_to_funbool (u "dim") i.val
          (c.recBase + (u "cb" + u "mx" +
            (u "mx" - 1) * (u "gradBits" - 1) + j))) (u "my"))
      then (ρ6 u CA CM CP C1 C2 i i).re else 0) =
      ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")),
        if wordEv (recEv A r₀ u) u M then topDist T u M else 0 := by
    rw [Finset.sum_congr rfl (fun i _ ↦ if_congr (rec_event_key u c hrb A r₀ i) rfl rfl),
      event_branches (W6 u) hW6lt (wordEv (recEv A r₀ u) u) _, W6_length]
    refine Finset.sum_congr rfl (fun M hM ↦ ?_)
    split_ifs
    · rw [branch_trace_of T u N CA CM CP C1 C2 FM cM hvM hblockM FP cP hvP hblockP
        F1 c1 hc1 hrow1 F2 c2 hc2 hrow2 I2 M (Finset.mem_range.mp hM)]
      rfl
    · rfl
  rw [hsum]

end distOf

section dist
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hTab : T.At c)
  (N : TopNum u) (CA CM CP C1 C2 : BaseCom (u "dim"))
  (hra : SProp'.holds gDefs (ApproxFramed.aFuel F (uA u)) (cA c u) ApproxFramed.arow.requires)
  (hrowA : SourceRow ApproxFramed.arow gDefs (ApproxFramed.aFuel F (uA u)) (cA c u) (u "dim") CA)
  (FM : Nat) (cM : Ctx) (hvM : HoareMzFramedRow.Values cM (vM u))
  (hblockM : Block HoareMzFramedRow.mzRow gDefs FM cM (u "dim") CM)
  (FP : Nat) (cP : Ctx) (hvP : GradientPrepFramed.Vals (u "dim") (u "gradBase") (u "gradBits") cP)
  (hblockP : Block GradientPrepFramed.row gDefs FP cP (u "dim") CP)
  (F1 : Nat) (c1 : Ctx) (hc1 : HoareQftMeasureValues.RowCtx (v1 u) c1)
  (hrow1 : SourceRow QftMeasureFramed.mrow gDefs (F1 + 2) c1 (u "dim") C1)
  (F2 : Nat) (c2 : Ctx) (hc2 : HoareQftMeasureValues.RowCtx (v2 u) c2)
  (hrow2 : SourceRow QftMeasureFramed.mrow gDefs (F2 + 2) c2 (u "dim") C2)
include hu hTab N hra hrowA hvM hblockM hvP hblockP hc1 hrow1 hc2 hrow2

/-- the recoverable outcome at the top's output is a bound on the record distribution -/
theorem rec_top_outcome_iff (F3 : Nat) (hrb : c.recBase = u "top")
    (hm : 2 ≤ u "mx" - u "my") (A r₀ : Nat) (b : SExpr) (bv : ℝ)
    (hb : (SExpr.evalF gDefs (F3 + 3) c b).re = bv) :
    specOutcomes (trowRec A r₀ b) gDefs (F3 + 3) c (u "dim") (ρ6 u CA CM CP C1 C2) ↔
      bv ≤ ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")),
        if wordEv (recEv A r₀ u) u M then topDist T u M else 0 :=
  rec_top_outcome_iff_of c T u hu N CA CM CP C1 C2 FM cM hvM hblockM FP cP hvP hblockP F1 c1 hc1
    hrow1 F2 c2 hc2 hrow2 (start_inv F c T u hu hTab N CA hra hrowA) F3 hrb hm A r₀ b bv hb

end dist

section topOf
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hrb : c.recBase = u "top") (CA : BaseCom (u "dim")) (I2 : StartInv T u CA)
include hu hrb I2

/-- the recoverable outcome column at `topCmd` of any approximate modexp with the start
invariant, from `|0⟩`, is the bound `b ≤ progMassOn (recoverable)` -/
theorem rec_top_outcomes_iff_of (hr : SProp'.holds gDefs (topFuel F u) c trow.requires)
    (A r₀ : Nat) (b : SExpr) (bv : ℝ) (hbv : (SExpr.evalF gDefs (topFuel F u) c b).re = bv) :
    specOutcomes (trowRec A r₀ b) gDefs (topFuel F u) c (u "dim")
        (c_eval (topCmd u CA) (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false))) ↔
      bv ≤ progMassOn (wordEv (recEv A r₀ u) u) T u := by
  have N := top_num _ c u hu hr
  obtain ⟨F3, hF3⟩ : ∃ F3, topFuel F u = F3 + 3 :=
    ⟨topFuel F u - 3, by have := topFuel_three F u; omega⟩
  rw [hF3] at hbv
  rw [top_output u N, hF3, progMassOn_eq_sum]
  exact rec_top_outcome_iff_of c T u hu N _ _ _ _ _ 0 (cM c u)
    (cM_values c u hu) (mz_block 0 c u hu) 0 (cP c u) (cP_vals c u hu)
    (GradientPrepFramed.block 0 (u "dim") (u "gradBase") (u "gradBits") (cP c u) (cP_vals c u hu))
    0 (cQ1 c u) (cQ1_row c u hu hrb) (q1_row 0 c u hu hrb)
    0 (cQ2 c u) (cQ2_row c u hu hrb) (q2_row 0 c u hu hrb) I2 F3 hrb
    (analytic_top _ c u hu hr).1 A r₀ b bv hbv

end topOf

section top
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
  (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
  (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
  (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
include hu hrb ht hb hTab hPmA hPm1A hT hv

/-- the recoverable outcome column at the program's output from `|0⟩` is the bound
`b ≤ progMassOn (recoverable)` on the explicit record distribution -/
theorem rec_top_outcomes_iff (hr : SProp'.holds gDefs (topFuel F u) c trow.requires)
    (A r₀ : Nat) (b : SExpr) (bv : ℝ) (hbv : (SExpr.evalF gDefs (topFuel F u) c b).re = bv) :
    specOutcomes (trowRec A r₀ b) gDefs (topFuel F u) c (u "dim")
        (c_eval (topCmd u (aCmd T (uA u) aenv tb))
          (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false))) ↔
      bv ≤ progMassOn (wordEv (recEv A r₀ u) u) T u := by
  have N := top_num _ c u hu hr
  obtain ⟨hra, -, hrowA⟩ := approx_at F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr 0
  exact rec_top_outcomes_iff_of F c T u hu hrb _ (start_inv (F + 1) c T u hu hTab N _ hra hrowA) hr
    A r₀ b bv hbv

/-- **The recoverable outcome column holds at the lowered program** under the paper's
Assumption 2 for the recoverable event and a margin for `b`'s value. -/
theorem rec_top_outcomes (hr : SProp'.holds gDefs (topFuel F u) c trow.requires)
    (A r₀ : Nat) (h5 : 5 ≤ u "mx") (hA : 0 < A) (hr0 : 0 < r₀)
    (hr' : r₀ ≤ 2 ^ (u "mx" - u "my")) (htail : ehTail (u "my") (u "mx" - u "my") A r₀ ≤ 1)
    (hA2 : Assumption2On (recEv A r₀ u) u) (b : SExpr) (bv : ℝ)
    (hbv : (SExpr.evalF gDefs (topFuel F u) c b).re = bv) (hmargin : RecMargin A r₀ u bv) :
    specOutcomesOf (trowRec A r₀ b) gDefs (topFuel F u) c (u "dim")
      (topCmd u (aCmd T (uA u) aenv tb)) := by
  have hmass : bv ≤ progMassOn (wordEv (recEv A r₀ u) u) T u :=
    progMassOn_recEv_ge (topFuel F u) c T u hu hrb hTab hr A r₀ h5 hA hr0 hr' htail
      (residue_fuel_le (F + 1) u) hA2 bv hmargin
  unfold specOutcomesOf
  show ∀ _, _
  intro _
  show specOutcomes (trowRec A r₀ b) gDefs (topFuel F u) c (u "dim") (c_eval _
    (Ket.toVec gDefs (topFuel F u) c (u "dim") (.w (.ketConst false (.range .q (.lit 0)
      (.var "dim")))) * (Ket.toVec gDefs (topFuel F u) c (u "dim") (.w (.ketConst false
        (.range .q (.lit 0) (.var "dim")))))ᴴ))
  rw [toVec_ketConst_false]
  exact (rec_top_outcomes_iff F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr A r₀ b bv
    hbv).mpr hmass

end top

#verify_clean rec_source_outcome_iff
#verify_clean rec_top_outcomes_iff_of
#verify_clean rec_top_outcomes_iff
#verify_clean rec_top_outcomes

end FormalRV.Audit.Gidney2025.TopFramed
