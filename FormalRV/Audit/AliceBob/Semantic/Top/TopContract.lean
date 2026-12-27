import FormalRV.Audit.AliceBob.Semantic.Top.TopReq
import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopRow4
import FormalRV.Descent.Passes.Ground.GroundChannel

/-!
# The row `alicebob` at any approximate modexp with the start invariant

This module states the row `alicebob` (`abtrow`) at Gidney2025's top command `topCmd u CA`, for any
command `CA` in the place of the approximate modexp whose state after the Hadamards is Gidney2025's
start invariant `StartInv T u CA`. Everything after the approximate modexp is Gidney2025's, and the
row's `assumes`, `ensures` and `outcomes` are Gidney2025's top row's; the top `requires` is read
through the numeric layout `ab_top_num` (`Success/TopClauses`) only, and the bound `2 ≤ mx - my` on the
readout widths is a hypothesis of `ab_outcome_iff_of`.

* `ab_outcome_iff_of`: the row's `outcomes` column at the top's output state `ρ6` is the bound
  `1/8 ≤ Σ_M [goodM M] · topDist M` on the record distribution. It follows Gidney2025's
  `top_outcome_iff` (`Composition/Top/TopDist2`), with the branch traces read from the start
  invariant (`branch_trace_of`).
* `ab_top_semantic_of_outcomes_at`: the row with any `outcomes` column as a semantic contract,
  under trace preservation of the lowered program. It follows Gidney2025's
  `top_semantic_of_outcomes_at` (`Compilation/TopSemantic`), with the rails read by
  `top_ensures_of`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.AliceBob.Semantic.Top

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.Descent.Passes (TracePres)
open HoareLoop3Coherent (BrInv keyL keyBranch)
open ResourceProof (gDefs)
open HoareMzFramedRow (mzRow)
open QftMeasureFramed (mrow Wr Bn)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Audit.AliceBob.Semantic.Success (ab_top_num)

/-! ### The `outcomes` column -/

section dist
variable (c : Ctx) (T : Tables) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (N : TopNum u) (CA CM CP C1 C2 : BaseCom (u "dim"))
  (FM : Nat) (cM : Ctx) (hvM : HoareMzFramedRow.Values cM (vM u))
  (hblockM : Block mzRow gDefs FM cM (u "dim") CM)
  (FP : Nat) (cP : Ctx) (hvP : GradientPrepFramed.Vals (u "dim") (u "gradBase") (u "gradBits") cP)
  (hblockP : Block GradientPrepFramed.row gDefs FP cP (u "dim") CP)
  (F1 : Nat) (c1 : Ctx) (hc1 : HoareQftMeasureValues.RowCtx (v1 u) c1)
  (hrow1 : SourceRow mrow gDefs (F1 + 2) c1 (u "dim") C1)
  (F2 : Nat) (c2 : Ctx) (hc2 : HoareQftMeasureValues.RowCtx (v2 u) c2)
  (hrow2 : SourceRow mrow gDefs (F2 + 2) c2 (u "dim") C2)
  (I2 : StartInv T u CA)
include hu N hvM hblockM hvP hblockP hc1 hrow1 hc2 hrow2 I2

/-- the row's `outcomes` column at the top's output is a bound on the record distribution, for
any approximate modexp with the start invariant -/
theorem ab_outcome_iff_of (F3 : Nat) (hrb : c.recBase = u "top")
    (hm : 2 ≤ u "mx" - u "my") :
    specOutcomes abtrow gDefs (F3 + 3) c (u "dim") (ρ6 u CA CM CP C1 C2) ↔
      (1 / 8 : ℝ) ≤ ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")),
        if goodM u M then topDist T u M else 0 := by
  have hspec : specOutcomes abtrow gDefs (F3 + 3) c (u "dim") (ρ6 u CA CM CP C1 C2) ↔
      specOutcomes trow gDefs (F3 + 3) c (u "dim") (ρ6 u CA CM CP C1 C2) := by
    unfold specOutcomes
    rw [abtrow_outcomes]
  rw [hspec]
  have hrecs := N.recs; have hrtop := N.recTop; have hrd := N.recDim
  have hg2 := N.g2
  rw [t_source_outcome_iff F3 (u "dim") c u hu hm (by omega) (by rw [hrb]; omega)]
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
      if EHGoodPair (u "mx" - u "my") (u "my") (u "ehLogD")
        (bitWord (fun j ↦
          nat_to_funbool (u "dim") i.val (c.recBase + (u "cb" + j))) (u "mx"))
        (bitWord (fun j ↦ nat_to_funbool (u "dim") i.val
          (c.recBase + (u "cb" + u "mx" +
            (u "mx" - 1) * (u "gradBits" - 1) + j))) (u "my")) ∧
        bitWord (fun j ↦
          nat_to_funbool (u "dim") i.val (c.recBase + (u "cb" + j))) (u "mx") ≠ 0
      then (ρ6 u CA CM CP C1 C2 i i).re else 0) =
      ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")), if goodM u M then topDist T u M else 0 := by
    rw [Finset.sum_congr rfl (fun i _ ↦ if_congr (event_key u c hrb i) rfl rfl),
      event_branches (W6 u) hW6lt (goodM u) _, W6_length]
    refine Finset.sum_congr rfl (fun M hM ↦ ?_)
    split_ifs
    · rw [branch_trace_of T u N CA CM CP C1 C2 FM cM hvM hblockM FP cP hvP hblockP
        F1 c1 hc1 hrow1 F2 c2 hc2 hrow2 I2 M (Finset.mem_range.mp hM)]
      rfl
    · rfl
  rw [hsum]

end dist

/-! ### The row as a semantic contract -/

section topAt
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hrb : c.recBase = u "top")
include hu hrb

/-- **The `alicebob` row with any `outcomes` column as a semantic contract** at `topCmd` of any
approximate modexp with the start invariant: its `assumes` and `ensures` are the parsed row's, and
the column holds at the program's output from `|0⟩` (`hO`), under trace preservation of the
lowered program. -/
theorem ab_top_semantic_of_outcomes_at (CA : BaseCom (u "dim")) (I2 : StartInv T u CA)
    (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires)
    (O : Outcomes)
    (hO : specOutcomes { abtrow with outcomes := O } gDefs (topFuel F u) c (u "dim")
      (c_eval (topCmd u CA)
        (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false))))
    (htp : TracePres (topCmd u CA)) :
    SemanticAt { abtrow with outcomes := O } gDefs (topFuel F u) c (u "dim")
      (topCmd u CA) := by
  refine ⟨⟨_, abtrow_assumes.trans TopFramed.trow_assumes, rfl⟩,
    ⟨_, abtrow_ensures.trans TopFramed.trow_ensures, rfl⟩, fun ρ hp ↦ ?_⟩
  obtain ⟨hvalid, hpre⟩ := hp
  set C := topCmd u CA with hC
  -- the input is the all-zero state
  have hrange : Band.wires gDefs (topFuel F u) c (.range .q (.lit 0) (.var "dim")) =
      List.range (u "dim") := by
    rw [wires_range_q _ _ _ _ _ 0 (u "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hu "dim")),
      Nat.sub_zero, strideWires_zero_one]
  have hAs : AssertionHolds gDefs (topFuel F u) c (u "dim") trow.assumes ρ := by
    rw [← abtrow_assumes]
    exact hpre.1
  have hρ' : bandProj (u "dim") (List.range (u "dim")) (fun _ ↦ false) * ρ *
      (bandProj (u "dim") (List.range (u "dim")) (fun _ ↦ false))ᴴ = ρ := by
    have h := hAs
    unfold AssertionHolds at h
    rw [TopFramed.trow_assumes] at h
    change satisfiesWriter gDefs (topFuel F u) c (u "dim")
      (.ketConst false (.range .q (.lit 0) (.var "dim"))) ρ at h
    unfold satisfiesWriter at h
    simp only [Writer.proj, hrange] at h
    exact h
  have hin := clean_input (u "dim") ρ hρ'
  set a := ρ ⟨0, Nat.two_pow_pos _⟩ ⟨0, Nat.two_pow_pos _⟩ with ha
  have hout1 : Matrix.trace (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false)) = 1 :=
    FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf _ _
  have ha1 : a = 1 := by
    have h1 := hvalid.2
    rw [hin, Matrix.trace_smul, hout1, smul_eq_mul, mul_one] at h1
    exact h1
  have hρ0 : ρ = outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false) := by
    rw [hin, ha1, one_smul]
  subst hρ0
  -- the output
  refine ⟨⟨c_eval_psd_preserving C _ hvalid.1, (htp _).trans hvalid.2⟩, ⟨?_, ?_⟩, ?_⟩
  · -- the quantum `ensures`: both rails read zero
    have h := top_ensures_of F c T u hu hrb (ab_top_num _ c u hu hr) CA I2 _ hAs
    rw [← abtrow_ensures] at h
    exact h
  · -- the classical `ensures` names no record
    rw [abtrow_ensures, TopFramed.trow_ensures]
    intro p hp
    simp at hp
  · -- the `outcomes` column
    exact hO

end topAt

#verify_clean ab_outcome_iff_of
#verify_clean ab_top_semantic_of_outcomes_at

end FormalRV.Audit.AliceBob.Semantic.Top
