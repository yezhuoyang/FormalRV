import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopChain3
import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopOutcome

/-!
# Record distribution of `gidney2025`

This module computes the record distribution of `gidney2025` from the composed invariant. The
probability of the parsed `outcomes` event `goodM` on the program's actual output state `ρ6` is the sum,
over the readout words the event accepts, of the explicit branch weights `topDist T u M`: the trace of
branch `M`'s family, the uniform exponent and mask weighted by `c0 · qφ₁ · qφ₂`, with the measured
accumulator word recorded (`event_branches`, `branch_trace`).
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
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open HoareLoop3Coherent (BrInv keyL keyBranch)
open ResourceProof (gDefs)
open HoareMzFramedRow (mzRow)
open QftMeasureFramed (mrow Wr Bn)
open ApproxFramed (arow aFuel)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)

/-- the parsed event on the two readout words `M % 2^mx` and `M / 2^mx`, as recorded: the
Ekerå–Håstad good-pair test at the two measured frequencies, the first nonzero (finding S14: no
bit reversal of the record words) -/
def goodM (u : String → Nat) (M : Nat) : Prop :=
  EHGoodPair (u "mx" - u "my") (u "my") (u "ehLogD") (M % 2 ^ u "mx") (M / 2 ^ u "mx") ∧
    M % 2 ^ u "mx" ≠ 0

/-- the weight of the readout words `M`: the trace of branch `M`'s family -/
noncomputable def topDist (T : Tables) (u : String → Nat) (M : Nat) : ℝ :=
  (Matrix.trace (superOf (u "dim") (PrimesFramed.SxQ u) (amp6 T u M) (lab6 T u M))).re

/-- the top's output state -/
noncomputable def ρ6 (u : String → Nat) (CA CM CP C1 C2 : BaseCom (u "dim")) :
    DensityMat (u "dim") :=
  c_eval C2 (c_eval C1 (c_eval CP (c_eval CM (c_eval CA (ψ1 u * (ψ1 u)ᴴ)))))

/-- the trace of a record branch is the diagonal mass reading its key -/
theorem trace_keyBranch {dim : Nat} (ws : List Nat) (hws : ∀ w ∈ ws, w < dim) (M : Nat)
    (hM : M < 2 ^ ws.length) (X : DensityMat dim) :
    Matrix.trace (keyBranch dim ws M X) =
      ∑ i : Fin (2 ^ dim), if keyL ws (labelOf dim i) = M then X i i else 0 := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Matrix.diag_apply, HoareLoop3Coherent.keyBranch_apply ws hws M X i i]
  by_cases h : keyL ws (labelOf dim i) = M
  · rw [ite_eq_left ((HoareLoop3Coherent.key_pattern_iff ws _ M hM).mpr h), ite_eq_left h]; ring
  · rw [ite_eq_right (fun h' ↦ h ((HoareLoop3Coherent.key_pattern_iff ws _ M hM).mp h')), ite_eq_right h]
    ring

/-- an event on the key is the sum of its branches' traces -/
theorem event_branches {dim : Nat} (ws : List Nat) (hws : ∀ w ∈ ws, w < dim)
    (P : Nat → Prop) (X : DensityMat dim) :
    (∑ i : Fin (2 ^ dim), if P (keyL ws (labelOf dim i)) then (X i i).re else 0) =
      ∑ M ∈ Finset.range (2 ^ ws.length),
        if P M then (Matrix.trace (keyBranch dim ws M X)).re else 0 := by
  have hr (M : Nat) (hM : M ∈ Finset.range (2 ^ ws.length)) :
      (if P M then (Matrix.trace (keyBranch dim ws M X)).re else 0) =
        ∑ i : Fin (2 ^ dim), if keyL ws (labelOf dim i) = M ∧ P M then (X i i).re else 0 := by
    rw [trace_keyBranch ws hws M (Finset.mem_range.mp hM), Complex.re_sum]
    split_ifs with hP
    · refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      by_cases h : keyL ws (labelOf dim i) = M
      · rw [ite_eq_left h, ite_eq_left ⟨h, hP⟩]
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.1), Complex.zero_re]
    · exact (Finset.sum_eq_zero (fun i _ ↦ ite_eq_right (fun h' ↦ hP h'.2))).symm
  rw [Finset.sum_congr rfl hr, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have hk : keyL ws (labelOf dim i) < 2 ^ ws.length := bitWord_lt _ _
  rw [Finset.sum_eq_single_of_mem (keyL ws (labelOf dim i)) (Finset.mem_range.mpr hk)
    (fun M _ hne ↦ ite_eq_right (fun h' ↦ hne h'.1.symm))]
  by_cases hP : P (keyL ws (labelOf dim i))
  · rw [ite_eq_left hP, ite_eq_left ⟨rfl, hP⟩]
  · rw [ite_eq_right hP, ite_eq_right (fun h' ↦ hP h'.2)]

/-- the key of the two readout words -/
theorem keyL_Wr (Q : HoareQftMeasureState.Inst) (n : Nat) (f : Nat → Bool) :
    keyL (Wr Q n) f = bitWord (fun j ↦ f (Q.cb + j)) n := by
  unfold keyL
  rw [QftMeasureFramed.Wr_length]
  apply bitWord_congr
  intro j hj
  simp [Wr, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]

theorem keyL_W6 (u : String → Nat) (f : Nat → Bool) :
    keyL (W6 u) f = bitWord (fun j ↦ f (q1B u + j)) (u "mx") +
      2 ^ u "mx" * bitWord (fun j ↦ f (q2B u + j)) (u "my") := by
  unfold W6
  rw [HoareLoop3Coherent.keyL_append, List.nil_append, keyL_Wr, keyL_Wr,
    QftMeasureFramed.Wr_length]
  rfl

theorem W6_length (u : String → Nat) : (W6 u).length = u "mx" + u "my" := by
  simp [W6, QftMeasureFramed.Wr_length]

section distOf
variable (T : Tables) (u : String → Nat)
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
include N hvM hblockM hvP hblockP hc1 hrow1 hc2 hrow2 I2

/-- the trace of the output's branch `M` is the weight `topDist T u M` -/
theorem branch_trace_of (M : Nat) (hM : M < 2 ^ (u "mx" + u "my")) :
    Matrix.trace (keyBranch (u "dim") (W6 u) M (ρ6 u CA CM CP C1 C2)) =
      Matrix.trace (superOf (u "dim") (PrimesFramed.SxQ u) (amp6 T u M) (lab6 T u M)) := by
  have I := chain_inv_of T u N CA CM CP C1 C2 FM cM hvM hblockM FP cP hvP hblockP
    F1 c1 hc1 hrow1 F2 c2 hc2 hrow2 I2
  have hed := N.expDlog; have hda := N.dlogAcc; have har := N.accRes
  have hrt := res_top u N; have hrecs := N.recs; have hrtop := N.recTop; have hrd := N.recDim
  have hcb := cb_eq u N; have hg2 := N.g2; have hgb := N.gb; have hgD := N.gD; have htd := N.topDim
  have hmx := N.mx1; have hmy := N.my1; have hmxy := N.mxy
  have hmzB : mzB u = u "top" + cWA u := rfl
  have hq1 : q1B u = u "top" + u "cb" := rfl
  have hq2 : q2B u = q1B u + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) := rfl
  have hfit : ∀ i, i < u "gradBits" → u "gradBase" + 1 + 3 * i < u "dim" := by
    intro i hi; omega
  obtain ⟨hUU, hUU'⟩ := gU_unitary (u "dim") (u "gradBase") (u "gradBits") hfit
  have G1 := qgeo (v1 u) (v1_num u N) 0 (Nat.two_pow_pos _)
  have G2 := qgeo (v2 u) (v2_num u N) 0 (Nat.two_pow_pos _)
  -- every forgotten wire is on the device, every record wire off the gradient band
  have hB6 : ∀ w ∈ B6 u, w < u "dim" := by
    intro w hw
    unfold B6 at hw
    rcases List.mem_append.mp hw with h | h
    · have := (QftMeasureFramed.mem_Bn_iff _ G2 _ w).mp h
      simp only [HoareQftMeasureValues.inst, v2] at this; simp at this; omega
    rcases List.mem_append.mp h with h | h
    · have := (QftMeasureFramed.mem_Bn_iff _ G1 _ w).mp h
      simp only [HoareQftMeasureValues.inst, v1] at this; simp at this; omega
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k, hk, rfl⟩ := (mem_mzR (vM u) w).mp h
      simp only [vM] at hk ⊢; simp at hk ⊢; omega
    · exact ((mem_RAw u w).mp h).1
  have hW6 : ∀ q ∈ W6 u, ∀ i, i < u "gradBits" → u "gradBase" + 1 + 3 * i ≠ q := by
    intro q hq i hi
    unfold W6 at hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨j, hj, rfl⟩ := (QftMeasureFramed.mem_Wr _ _ q).mp (by simpa using! h)
      simp only [Q1, HoareQftMeasureValues.inst, v1] at hj ⊢; simp at hj ⊢; omega
    · obtain ⟨j, hj, rfl⟩ := (QftMeasureFramed.mem_Wr _ _ q).mp h
      simp only [Q2, HoareQftMeasureValues.inst, v2] at hj ⊢; simp at hj ⊢; omega
  have hbr := I.br M (by rw [W6_length]; exact hM)
  have ht := congrArg Matrix.trace hbr
  rw [FormalRV.QParamSpec.BasisForget.trace_forgetRest _ _ hB6,
    FormalRV.QParamSpec.BasisForget.trace_forgetRest _ _ hB6,
    gU_keyBranch' _ _ _ _ hW6] at ht
  rw [← ht, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
  rfl

end distOf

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

/-- the trace of the output's branch `M` is the weight `topDist T u M` -/
theorem branch_trace (M : Nat) (hM : M < 2 ^ (u "mx" + u "my")) :
    Matrix.trace (keyBranch (u "dim") (W6 u) M (ρ6 u CA CM CP C1 C2)) =
      Matrix.trace (superOf (u "dim") (PrimesFramed.SxQ u) (amp6 T u M) (lab6 T u M)) :=
  branch_trace_of T u N CA CM CP C1 C2 FM cM hvM hblockM FP cP hvP hblockP F1 c1 hc1 hrow1 F2 c2 hc2
    hrow2 (start_inv F c T u hu hTab N CA hra hrowA) M hM

end dist

end FormalRV.Audit.Gidney2025.TopFramed
