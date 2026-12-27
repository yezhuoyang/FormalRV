import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopDist

/-!
# Parsed `outcomes` column as a bound on the record distribution

This module proves `top_outcome_iff`: the parsed `outcomes` column of `gidney2025` at the top's output
state is the bound `1/8 ≤ Σ_M [goodM M] · topDist M` on the explicit record distribution. `event_key`
reads the parsed event on a basis index as `goodM` of the index's key.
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
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open HoareLoop3Coherent (BrInv keyL keyBranch)
open ResourceProof (gDefs)
open HoareMzFramedRow (mzRow)
open QftMeasureFramed (mrow Wr Bn)
open ApproxFramed (arow aFuel)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)

/-- the parsed event read on a basis index is `goodM` of the index's key -/
theorem event_key (u : String → Nat) (c : Ctx) (hrb : c.recBase = u "top")
    (i : Fin (2 ^ u "dim")) :
    (EHGoodPair (u "mx" - u "my") (u "my") (u "ehLogD")
        (bitWord (fun j ↦
          nat_to_funbool (u "dim") i.val (c.recBase + (u "cb" + j))) (u "mx"))
        (bitWord (fun j ↦ nat_to_funbool (u "dim") i.val
          (c.recBase + (u "cb" + u "mx" +
            (u "mx" - 1) * (u "gradBits" - 1) + j))) (u "my")) ∧
        bitWord (fun j ↦
          nat_to_funbool (u "dim") i.val (c.recBase + (u "cb" + j))) (u "mx") ≠ 0) ↔
      goodM u (keyL (W6 u) (labelOf (u "dim") i)) := by
  have e1 : bitWord (fun j ↦ nat_to_funbool (u "dim") i.val (c.recBase + (u "cb" + j)))
      (u "mx") = bitWord (fun j ↦ labelOf (u "dim") i (q1B u + j)) (u "mx") := by
    apply bitWord_congr
    intro j _
    show nat_to_funbool _ _ _ = nat_to_funbool _ _ _
    rw [hrb, q1B, Nat.add_assoc]
  have e2 : bitWord (fun j ↦ nat_to_funbool (u "dim") i.val
      (c.recBase + (u "cb" + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) + j))) (u "my") =
      bitWord (fun j ↦ labelOf (u "dim") i (q2B u + j)) (u "my") := by
    apply bitWord_congr
    intro j _
    show nat_to_funbool _ _ _ = nat_to_funbool _ _ _
    congr 1
    rw [hrb, q2B, q1B]
    omega
  have hw1 : bitWord (fun j ↦ labelOf (u "dim") i (q1B u + j)) (u "mx") < 2 ^ u "mx" :=
    bitWord_lt _ _
  rw [e1, e2, goodM, keyL_W6, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw1,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hw1, zero_add]

section dist
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hTab : T.At c)
  (N : TopNum u) (CA CM CP C1 C2 : BaseCom (u "dim"))
  (hra : SProp'.holds gDefs (aFuel F (uA u)) (cA c u) arow.requires)
  (hrowA : SourceRow arow gDefs (aFuel F (uA u)) (cA c u) (u "dim") CA)
  (FM : Nat) (cM : Ctx) (hvM : HoareMzFramedRow.Values cM (vM u))
  (hblockM : Block mzRow gDefs FM cM (u "dim") CM)
  (FP : Nat) (cP : Ctx) (hvP : GradientPrepFramed.Vals (u "dim") (u "gradBase") (u "gradBits") cP)
  (hblockP : Block GradientPrepFramed.row gDefs FP cP (u "dim") CP)
  (F1 : Nat) (c1 : Ctx) (hc1 : HoareQftMeasureValues.RowCtx (v1 u) c1)
  (hrow1 : SourceRow mrow gDefs (F1 + 2) c1 (u "dim") C1)
  (F2 : Nat) (c2 : Ctx) (hc2 : HoareQftMeasureValues.RowCtx (v2 u) c2)
  (hrow2 : SourceRow mrow gDefs (F2 + 2) c2 (u "dim") C2)
include hu hTab N hra hrowA hvM hblockM hvP hblockP hc1 hrow1 hc2 hrow2

/-- the parsed `outcomes` column at the top's output is a bound on the record
distribution -/
theorem top_outcome_iff (F3 : Nat) (hrb : c.recBase = u "top")
    (hm : 2 ≤ u "mx" - u "my") :
    specOutcomes trow gDefs (F3 + 3) c (u "dim") (ρ6 u CA CM CP C1 C2) ↔
      (1 / 8 : ℝ) ≤ ∑ M ∈ Finset.range (2 ^ (u "mx" + u "my")),
        if goodM u M then topDist T u M else 0 := by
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
    · rw [branch_trace F c T u hu hTab N CA CM CP C1 C2 hra hrowA FM cM hvM hblockM FP cP hvP hblockP
        F1 c1 hc1 hrow1 F2 c2 hc2 hrow2 M (Finset.mem_range.mp hM)]
      rfl
    · rfl
  rw [hsum]

end dist

#verify_clean top_outcome_iff

end FormalRV.Audit.Gidney2025.TopFramed
