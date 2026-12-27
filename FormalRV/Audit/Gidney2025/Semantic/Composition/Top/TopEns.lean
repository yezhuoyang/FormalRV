import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopDist2

/-!
# `ensures` column of `gidney2025` at the top's output

This module proves the `ensures` column of `gidney2025` at the top's output: the discrete-log rail above
the gradient, which sits on the rail's first `gradBits` cells, and the accumulator rail read zero
(`top_rails_of`, `top_rails`). Every branch of the composed invariant is a family whose labels hold zero
there (`lab6_adm`), and these wires are neither forgotten nor in the gradient frame, so the output is
supported on them reading zero (the projector `Pe`).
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
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLoop3Coherent (BrInv keyL keyBranch)
open ResourceProof (gDefs)
open HoareMzFramedRow (mzRow)
open QftMeasureFramed (mrow Wr Bn Named)
open ApproxFramed (arow aFuel)
open ReadoutGraphSupport (Supported)

/-- the `ensures` bands -/
def eb1 : Band := .strided .q
  (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul (.var "gradBits"))).add (.lit 1))
  (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul (.var "D"))).add (.lit 1)) (.lit 3)
def eb2 : Band := .strided .q ((SExpr.var "accBase").add (.lit 1))
  (((SExpr.var "accBase").add ((SExpr.lit 3).mul ((SExpr.var "f").add (.lit 1)))).add (.lit 1))
  (.lit 3)

theorem trow_assumes :
    trow.assumes = some { ket := .w (.ketConst false (.range .q (.lit 0) (.var "dim"))) } := rfl
theorem trow_ensures :
    trow.ensures = some { ket := .w ((Writer.ketConst false eb1).tensor (.ketConst false eb2)) } :=
  rfl

/-- the two rails -/
def rail1W (u : String → Nat) : List Nat :=
  strideWires (u "dlogBase" + 3 * u "gradBits" + 1) 3 (u "D" - u "gradBits")
def rail2W (u : String → Nat) : List Nat := strideWires (u "accBase" + 1) 3 (u "f" + 1)

theorem eb_wires (FL : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) :
    eb1.wires gDefs FL c = rail1W u ∧ eb2.wires gDefs FL c = rail2W u := by
  have V (s : String) := valN_var gDefs FL c s (u s) (hu s)
  constructor
  · rw [eb1, wires_strided_q _ _ _ _ _ _ (u "dlogBase" + 3 * u "gradBits" + 1)
      (u "dlogBase" + 3 * u "D" + 1) 3
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "dlogBase")
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (V "gradBits"))) (evalF_lit_any _ _ _ _))
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "dlogBase")
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (V "D"))) (evalF_lit_any _ _ _ _))
      (evalF_lit_any _ _ _ _) (by norm_num), rail1W]
    congr 1
    rw [show u "dlogBase" + 3 * u "D" + 1 - (u "dlogBase" + 3 * u "gradBits" + 1) =
      3 * (u "D" - u "gradBits") by omega]
    exact stride_cells _ _ (by norm_num)
  · rw [eb2, wires_strided_q _ _ _ _ _ _ (u "accBase" + 1) (u "accBase" + 3 * (u "f" + 1) + 1) 3
      (evalF_add_nat _ _ _ _ _ _ _ (V "accBase") (evalF_lit_any _ _ _ _))
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "accBase")
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (evalF_add_nat _ _ _ _ _ _ _ (V "f")
          (evalF_lit_any _ _ _ _)))) (evalF_lit_any _ _ _ _))
      (evalF_lit_any _ _ _ _) (by norm_num), rail2W]
    congr 1
    rw [show u "accBase" + 3 * (u "f" + 1) + 1 - (u "accBase" + 1) = 3 * (u "f" + 1) by omega]
    exact stride_cells _ _ (by norm_num)

/-- a label with both rails reading zero -/
def AdmR (u : String → Nat) (f : Nat → Bool) : Prop :=
  (∀ w ∈ rail1W u, f w = false) ∧ (∀ w ∈ rail2W u, f w = false)

theorem mem_stride3 (a n q : Nat) : q ∈ strideWires a 3 n ↔ ∃ k < n, q = a + 3 * k := by
  simp only [strideWires, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

section labels
variable (T : Tables) (u : String → Nat) (N : TopNum u)
include N

/-- every branch label of the composed invariant reads zero on both rails -/
theorem lab6_adm (M : Nat) (x : Nat × Nat) : AdmR u (lab6 T u M x) := by
  have hed := N.expDlog; have hda := N.dlogAcc; have har := N.accRes
  have hrt := res_top u N; have hgD := N.gD; have hacd := N.accDim
  have hrecs := N.recs; have hrd := N.recDim; have hrtop := N.recTop
  have hmxy := N.mxy; have hmx := N.mx1; have hmy := N.my1; have hg2 := N.g2; have hgb := N.gb
  have htm : u "top" ≤ mzB u := Nat.le_add_right _ _
  have hq1 : q1B u = u "top" + u "cb" := rfl
  have hq2 : q2B u = q1B u + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) := rfl
  have hcb := cb_eq u N
  have hmzB : mzB u = u "top" + cWA u := rfl
  have hN1 (q : Nat) (hq : ¬ ((u "gradBase" ≤ q ∧ q < u "gradBase" + 3 * u "gradBits") ∨
      (u "expBase" ≤ q ∧ q < u "expBase" + u "mx") ∨
      (q1B u ≤ q ∧ q < q1B u + (u "mx" + (u "mx" - 1) * (u "gradBits" - 1))))) :
      ¬ Named (Q1 u) q := by
    unfold Named Q1 HoareQftMeasureValues.inst
    simp only [v1]; simp; omega
  have hN2 (q : Nat) (hq : ¬ ((u "gradBase" ≤ q ∧ q < u "gradBase" + 3 * u "gradBits") ∨
      (u "expBase" + u "mx" ≤ q ∧ q < u "expBase" + u "mx" + u "my") ∨
      (q2B u ≤ q ∧ q < q2B u + (u "my" + (u "my" - 1) * (u "gradBits" - 1))))) :
      ¬ Named (Q2 u) q := by
    unfold Named Q2 HoareQftMeasureValues.inst
    simp only [v2]; simp; omega
  have hoff (q : Nat) (h1 : u "gradBase" + 3 * u "gradBits" ≤ q) (h2 : q < u "resBase") :
      lab6 T u M x q = L3 T u x q := by
    unfold lab6
    rw [qπ_off _ _ _ q (by simp [Q2, HoareQftMeasureValues.inst, v2]; omega)
        (hN2 q (by omega)),
      qπ_off _ _ _ q (by simp [Q1, HoareQftMeasureValues.inst, v1]; omega) (hN1 q (by omega))]
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (mem_stride3 _ _ w).mp hw
    rw [hoff _ (by omega) (by omega)]
    unfold L3
    rw [mzOut_off (vM u) _ _ (by simp [vM]; omega) (fun j hj ↦ by
      simp only [vM] at hj ⊢; simp at hj ⊢; constructor <;> omega)]
    unfold L2
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · obtain ⟨k, hk, rfl⟩ := (mem_stride3 _ _ w).mp hw
    rw [hoff _ (by omega) (by omega)]
    unfold L3 mzOut
    have e := HoareMzFramedRow.lout_rail (vM u) (railW (vM u) (L2 u x.1 (eA T u x)))
      (bitWord (L2 u x.1 (eA T u x)) (vM u "dim")) k (by simpa [vM] using! hk)
    simp only [vM] at e; simp at e
    rw [show u "accBase" + 1 + 3 * k = u "accBase" + 1 + 3 * k from rfl] at *
    exact e

end labels

/-- the rails' projector -/
noncomputable def Pe (u : String → Nat) : Square (u "dim") :=
  bandProj (u "dim") (rail1W u) (fun _ ↦ false) * bandProj (u "dim") (rail2W u) (fun _ ↦ false)

theorem Pe_support (u : String → Nat) (hr1 : ∀ w ∈ rail1W u, w < u "dim")
    (hr2 : ∀ w ∈ rail2W u, w < u "dim") (σ : DensityMat (u "dim"))
    (hs : Supported (AdmR u) σ) : Pe u * σ = σ := by
  ext i j
  rw [Pe, Matrix.mul_assoc,
    FormalRV.QParamSpec.BasisReadoutEvent.bandProj_eq_diagonal _ _ _ hr1,
    FormalRV.QParamSpec.BasisReadoutEvent.bandProj_eq_diagonal _ _ _ hr2,
    Matrix.diagonal_mul, Matrix.diagonal_mul]
  by_cases h : σ i j = 0
  · simp [h]
  obtain ⟨hi, -⟩ := hs i j h
  have c1 : ∀ p ∈ (rail1W u).zipIdx, nat_to_funbool (u "dim") i.val p.1 = false :=
    fun p hp ↦ hi.1 p.1 (List.fst_mem_of_mem_zipIdx hp)
  have c2 : ∀ p ∈ (rail2W u).zipIdx, nat_to_funbool (u "dim") i.val p.1 = false :=
    fun p hp ↦ hi.2 p.1 (List.fst_mem_of_mem_zipIdx hp)
  rw [ite_eq_left c1, ite_eq_left c2]
  ring

theorem B6_lt (u : String → Nat) (N : TopNum u) : ∀ w ∈ B6 u, w < u "dim" := by
  have hrecs := N.recs; have hrtop := N.recTop; have hrd := N.recDim
  have hcb := cb_eq u N; have hmx := N.mx1; have hmy := N.my1
  have hmzB : mzB u = u "top" + cWA u := rfl
  have hq1 : q1B u = u "top" + u "cb" := rfl
  have hq2 : q2B u = q1B u + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) := rfl
  have G1 := qgeo (v1 u) (v1_num u N) 0 (Nat.two_pow_pos _)
  have G2 := qgeo (v2 u) (v2_num u N) 0 (Nat.two_pow_pos _)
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

theorem B6_off (u : String → Nat) (N : TopNum u) (w : Nat) (hw : w ∈ B6 u) :
    u "top" ≤ w := by
  have hcb := cb_eq u N; have hmx := N.mx1
  have hmzB : mzB u = u "top" + cWA u := rfl
  have hq1 : q1B u = u "top" + u "cb" := rfl
  have hq2 : q2B u = q1B u + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) := rfl
  have hrecs := N.recs
  have G1 := qgeo (v1 u) (v1_num u N) 0 (Nat.two_pow_pos _)
  have G2 := qgeo (v2 u) (v2_num u N) 0 (Nat.two_pow_pos _)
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
  · have := (mem_RAw u w).mp h
    omega

section ensOf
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

/-- the top's output reads zero on both rails -/
theorem top_rails_of : Pe u * ρ6 u CA CM CP C1 C2 = ρ6 u CA CM CP C1 C2 := by
  have I := chain_inv_of T u N CA CM CP C1 C2 FM cM hvM hblockM FP cP hvP hblockP
    F1 c1 hc1 hrow1 F2 c2 hc2 hrow2 I2
  have hed := N.expDlog; have hda := N.dlogAcc; have har := N.accRes
  have hrt := res_top u N; have hgD := N.gD; have hacd := N.accDim
  have hgb := N.gb
  have hfit : ∀ i, i < u "gradBits" → u "gradBase" + 1 + 3 * i < u "dim" := by
    intro i hi; omega
  obtain ⟨hUU, hUU'⟩ := gU_unitary (u "dim") (u "gradBase") (u "gradBits") hfit
  have hr1 : ∀ w ∈ rail1W u, w < u "dim" := by
    intro w hw; obtain ⟨k, hk, rfl⟩ := (mem_stride3 _ _ w).mp hw; omega
  have hr2 : ∀ w ∈ rail2W u, w < u "dim" := by
    intro w hw; obtain ⟨k, hk, rfl⟩ := (mem_stride3 _ _ w).mp hw; omega
  have hrailB (w : Nat) (hw : w ∈ rail1W u ∨ w ∈ rail2W u) : w ∉ B6 u := by
    intro hB
    have := B6_off u N w hB
    rcases hw with hw | hw <;> obtain ⟨k, hk, rfl⟩ := (mem_stride3 _ _ w).mp hw <;> omega
  have hAdm : ∀ f f', (∀ w, w < u "dim" → w ∉ B6 u → f w = f' w) → AdmR u f → AdmR u f' := by
    intro f f' hag hf
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [← hag w (hr1 w hw) (hrailB w (Or.inl hw))]; exact hf.1 w hw
    · rw [← hag w (hr2 w hw) (hrailB w (Or.inr hw))]; exact hf.2 w hw
  set ρ' := (gU (u "dim") (u "gradBase") (u "gradBits"))ᴴ * ρ6 u CA CM CP C1 C2 *
    gU (u "dim") (u "gradBase") (u "gradBits") with hρ'
  have hbr (M : Fin (2 ^ (W6 u).length)) :
      Pe u * keyBranch (u "dim") (W6 u) M.val ρ' = keyBranch (u "dim") (W6 u) M.val ρ' :=
    Pe_support u hr1 hr2 _ (HoareUnloop3Coherent.supported_of_family_off (B6 u) (B6_lt u N)
      (AdmR u) hAdm _ (I.pos.mul_mul_conjTranspose_same _) (PrimesFramed.SxQ u) (amp6 T u M.val) (lab6 T u M.val)
      (I.br M.val M.isLt) (fun x _ ↦ lab6_adm T u N M.val x))
  have hP' : Pe u * ρ' = ρ' := by
    conv_lhs => rw [HoareLoop3Coherent.sum_branches (W6 u) ρ' I.cl]
    rw [Matrix.mul_sum]
    conv_rhs => rw [HoareLoop3Coherent.sum_branches (W6 u) ρ' I.cl]
    exact Finset.sum_congr rfl (fun M _ ↦ hbr M)
  have hback : ρ6 u CA CM CP C1 C2 = gU (u "dim") (u "gradBase") (u "gradBits") * ρ' *
      (gU (u "dim") (u "gradBase") (u "gradBits"))ᴴ := by
    rw [hρ']
    simp only [← Matrix.mul_assoc]
    rw [hUU', Matrix.one_mul, Matrix.mul_assoc, hUU', Matrix.mul_one]
  have hcomm : Pe u * gU (u "dim") (u "gradBase") (u "gradBits") = gU (u "dim") (u "gradBase") (u "gradBits") * Pe u := by
    have hb (ws : List Nat) (hws : ∀ w ∈ ws, u "gradBase" + 3 * u "gradBits" ≤ w) :
        ∀ q ∈ ws, ∀ i, i < u "gradBits" → u "gradBase" + 1 + 3 * i ≠ q := by
      intro q hq i hi; have := hws q hq; omega
    rw [Pe, Matrix.mul_assoc, gU_bandProj _ _ _ _ _ (hb _ (fun w hw ↦ by
        obtain ⟨k, hk, rfl⟩ := (mem_stride3 _ _ w).mp hw; omega)),
      ← Matrix.mul_assoc, gU_bandProj _ _ _ _ _ (hb _ (fun w hw ↦ by
        obtain ⟨k, hk, rfl⟩ := (mem_stride3 _ _ w).mp hw; omega)), Matrix.mul_assoc]
  rw [hback, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc _ (Pe u), hP']

end ensOf

section ens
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

/-- the top's output reads zero on both rails -/
theorem top_rails : Pe u * ρ6 u CA CM CP C1 C2 = ρ6 u CA CM CP C1 C2 :=
  top_rails_of T u N CA CM CP C1 C2 FM cM hvM hblockM FP cP hvP hblockP F1 c1 hc1 hrow1 F2 c2 hc2
    hrow2 (start_inv F c T u hu hTab N CA hra hrowA)

end ens

#verify_clean top_rails_of
#verify_clean top_rails

end FormalRV.Audit.Gidney2025.TopFramed
