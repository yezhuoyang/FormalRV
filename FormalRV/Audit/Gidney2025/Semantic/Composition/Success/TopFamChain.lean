import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopChain3

/-!
# Top readout chain on any admitted family

This module runs the top's readout chain on any admitted family (finding S2, stage 6, towards theorem
T6). `TopChain3.chain_inv` composes the top's statements on the branch invariant for the program's own
state, the family of `start_inv` with the word `eA`. Nothing after the approximate modexp reads that
word: the measured accumulator, the gradient preparation and the two readouts act label by label, and
all they need of a label is that its discrete-log band and its records are clear (`Clean`).
`fam_chain_inv` is the same composition for any state whose marginal is a family `(S, a, L)` of such
labels: branch `M` of the two readout words is the family with member `x` weighted by `ampK u a L M x`
(its amplitude times its two readout phases) and labelled `labK u L M x`.

`amp6` and `lab6` are `ampK` and `labK` at the program's family (`amp6_eq_ampK`, `lab6_eq_labK`), and a
label `L2 u y e` is `Clean` whatever its word (`L2_clean`). This is what lets the readout be applied to
the ideal word family and to the difference of two families (`TopFamComplete`, `TopWordMass`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3Coherent (BrInv)
open ResourceProof (gDefs)
open HoareMzFramedRow (mzRow)
open QftMeasureFramed (mrow Wr Bn Named Qr labZ)

/-- a label the readout chain admits: clear on the discrete-log band (the gradient's home) and
on every wire from `top` up (the records) -/
def Clean (u : String → Nat) (f : Nat → Bool) : Prop :=
  (∀ q, u "top" ≤ q → f q = false) ∧
    (∀ q, u "dlogBase" ≤ q → q < u "dlogBase" + 3 * (u "D" + 2) → f q = false)

/-- the weight of a member at the readout words `M`: its amplitude times its two readout
phases -/
noncomputable def ampK (u : String → Nat) {ι : Type} (a : ι → ℂ) (L : ι → Nat → Bool) (M : Nat)
    (x : ι) : ℂ :=
  a x * qφ (Q1 u) (M % 2 ^ u "mx") (mzOut (vM u) (L x)) *
    qφ (Q2 u) (M / 2 ^ u "mx") (qπ (Q1 u) (M % 2 ^ u "mx") (mzOut (vM u) (L x)))

/-- the label of a member after the readout words `M` are read -/
noncomputable def labK (u : String → Nat) {ι : Type} (L : ι → Nat → Bool) (M : Nat) (x : ι) :
    Nat → Bool :=
  qπ (Q2 u) (M / 2 ^ u "mx") (qπ (Q1 u) (M % 2 ^ u "mx") (mzOut (vM u) (L x)))

/-- the program's branch weights and labels are those of the family of `start_inv` -/
theorem amp6_eq_ampK (T : HoareDlogTables.Tables) (u : String → Nat) :
    amp6 T u = ampK u (fun _ ↦ c0 u) (fun x ↦ L2 u x.1 (eA T u x)) := rfl

theorem lab6_eq_labK (T : HoareDlogTables.Tables) (u : String → Nat) :
    lab6 T u = labK u (fun x ↦ L2 u x.1 (eA T u x)) := rfl

/-- a label of the approximate modexp's output is admitted, whatever its word -/
theorem L2_clean (u : String → Nat) (N : TopNum u) (y e : Nat) : Clean u (L2 u y e) :=
  ⟨fun q hq ↦ L2_high u N y e q hq, fun q h1 h2 ↦ L2_dlog u N y e q h1 h2⟩

section labels
variable (u : String → Nat) (N : TopNum u)
include N

/-- the measured stage leaves every wire above its records alone -/
theorem mzOut_high (f : Nat → Bool) (q : Nat) (hq : mzB u + (u "f" + 1) ≤ q)
    (hqd : q < u "dim") : mzOut (vM u) f q = f q := by
  have := N.accRes; have := res_top u N
  have : u "top" ≤ mzB u := Nat.le_add_right _ _
  refine mzOut_off (vM u) _ q (by simpa [vM] using! hqd) (fun k hk ↦ ?_)
  simp only [vM] at hk ⊢; simp at hk ⊢
  constructor <;> omega

/-- the measured stage leaves every wire below the accumulator alone (the discrete-log band
among them) -/
theorem mzOut_low (f : Nat → Bool) (q : Nat) (hq : q < u "dlogBase" + 3 * (u "D" + 2))
    (hqd : q < u "dim") : mzOut (vM u) f q = f q := by
  have := N.expDlog; have := N.dlogAcc; have := res_top u N; have := N.accRes
  refine mzOut_off (vM u) _ q (by simpa [vM] using! hqd) (fun k hk ↦ ?_)
  simp only [vM, mzB] at hk ⊢; simp at hk ⊢
  constructor <;> omega

end labels

section chain
variable (u : String → Nat) (N : TopNum u) (CM CP C1 C2 : BaseCom (u "dim"))
  (FM : Nat) (cM : Ctx) (hvM : HoareMzFramedRow.Values cM (vM u))
  (hblockM : Block mzRow gDefs FM cM (u "dim") CM)
  (FP : Nat) (cP : Ctx) (hvP : GradientPrepFramed.Vals (u "dim") (u "gradBase") (u "gradBits") cP)
  (hblockP : Block GradientPrepFramed.row gDefs FP cP (u "dim") CP)
  (F1 : Nat) (c1 : Ctx) (hc1 : HoareQftMeasureValues.RowCtx (v1 u) c1)
  (hrow1 : SourceRow mrow gDefs (F1 + 2) c1 (u "dim") C1)
  (F2 : Nat) (c2 : Ctx) (hc2 : HoareQftMeasureValues.RowCtx (v2 u) c2)
  (hrow2 : SourceRow mrow gDefs (F2 + 2) c2 (u "dim") C2)
include N hvM hblockM hvP hblockP hc1 hrow1 hc2 hrow2

/-- **The readout chain on any admitted family.** From a state whose marginal (the
approximate modexp's records forgotten) is a family of admitted labels, the measured accumulator,
the gradient preparation and the two readouts give, branch by branch of the two readout words,
the same family with every member weighted by its two readout phases. `TopChain3.chain_inv` is
this at the family of `start_inv`. -/
theorem fam_chain_inv {ι : Type} (S : Finset ι) (a : ι → ℂ) (L : ι → Nat → Bool)
    (hL : ∀ x ∈ S, Clean u (L x)) (ρ : DensityMat (u "dim"))
    (I2 : BrInv [] (RAw u) S (fun _ ↦ a) (fun _ ↦ L) ρ) :
    BrInv (W6 u) (B6 u) S (ampK u a L) (labK u L)
      ((gU (u "dim") (u "gradBase") (u "gradBits"))ᴴ *
        c_eval C2 (c_eval C1 (c_eval CP (c_eval CM ρ))) *
        gU (u "dim") (u "gradBase") (u "gradBits")) := by
  have hed := N.expDlog; have hda := N.dlogAcc; have har := N.accRes
  have hrt := res_top u N; have hrecs := N.recs; have hrtop := N.recTop; have hrd := N.recDim
  have hcb := cb_eq u N; have hmxy := N.mxy; have hmx := N.mx1; have hmy := N.my1
  have hg2 := N.g2; have hgb := N.gb; have hgD := N.gD; have htd := N.topDim
  have hdd := N.dlogDim
  have hacd := N.accDim
  have htm : u "top" ≤ mzB u := Nat.le_add_right _ _
  have hmzB : mzB u = u "top" + cWA u := rfl
  have hcwa : cWA u = u "P" * OnePrimeFramed.pW u + HoareTailRow.tailWidth u := rfl
  have hq1 : q1B u = u "top" + u "cb" := rfl
  have hq2 : q2B u = q1B u + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) := rfl
  have hmzq : mzB u + (u "f" + 1) = q1B u := by unfold q1B mzB; rw [hcb]; ring
  have hfit : ∀ i, i < u "gradBits" → u "gradBase" + 1 + 3 * i < u "dim" := by
    intro i hi; omega
  -- stage 2: the measured accumulator, its records forgotten
  have hRA (q : Nat) (hq : q ∈ RAw u) : q < u "dim" ∧ ((u "top" ≤ q ∧ q < mzB u) ∨
      (u "recBase" ≤ q ∧ q < u "recTop")) := by
    have := (mem_RAw u q).mp hq; exact this
  have I3 := mz_stage gDefs FM cM (vM u) hvM (vM_geo u N) CM hblockM [] (RAw u)
    (fun w hw ↦ absurd hw List.not_mem_nil) (fun w hw ↦ by simpa [vM] using! (hRA w hw).1)
    (fun _ _ q hq ↦ absurd hq List.not_mem_nil) (fun _ _ q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq k hk ↦ by
      rcases hq with hq | hq
      · exact absurd hq List.not_mem_nil
      · have := hRA q hq
        simp only [vM] at hk ⊢; simp at hk ⊢
        constructor <;> omega)
    S _ _ _ I2
    (fun _ _ x hx k hk ↦ (hL x hx).1 _ (by simp only [vM] at hk ⊢; simp; omega))
  -- stage 3: into the gradient frame
  have hmzR (q : Nat) (hq : q ∈ mzR (vM u)) : mzB u ≤ q ∧ q < q1B u := by
    obtain ⟨k, hk, rfl⟩ := (mem_mzR (vM u) q).mp hq
    simp only [vM] at hk ⊢; simp at hk ⊢; omega
  have hB3 (q : Nat) (hq : q ∈ mzR (vM u) ++ RAw u) : q < u "dim" ∧ u "top" ≤ q ∧
      (q < q1B u ∨ (u "recBase" ≤ q ∧ q < u "recTop")) := by
    rcases List.mem_append.mp hq with h | h
    · have := hmzR q h; exact ⟨by omega, by omega, Or.inl this.2⟩
    · have := hRA q h
      rcases this.2 with h2 | h2
      · exact ⟨this.1, h2.1, Or.inl (by omega)⟩
      · exact ⟨this.1, by omega, Or.inr h2⟩
  have I4 := prep_stage FP (u "dim") (u "gradBase") (u "gradBits") cP hvP (by omega) hfit CP hblockP
    [] (mzR (vM u) ++ RAw u) (fun w hw ↦ absurd hw List.not_mem_nil)
    (fun w hw ↦ (hB3 w hw).1) (fun _ _ q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq i hi ↦ by
      have := hB3 q hq; unfold ScatterBandFramed.wire; omega)
    S _ _ _ I3
    (fun _ _ x hx i hi ↦ by
      show mzOut (vM u) (L x) (ScatterBandFramed.wire (u "gradBase") i) = false
      unfold ScatterBandFramed.wire
      rw [mzOut_low u N _ _ (by omega) (by omega)]
      exact (hL x hx).2 _ (by omega) (by omega))
  -- stage 4: the first readout
  have G1 := qgeo (v1 u) (v1_num u N) 0 (Nat.two_pow_pos _)
  have G2 := qgeo (v2 u) (v2_num u N) 0 (Nat.two_pow_pos _)
  have hN1 (q : Nat) : Named (Q1 u) q ↔
      (u "gradBase" ≤ q ∧ q < u "gradBase" + 3 * u "gradBits") ∨
      (u "expBase" ≤ q ∧ q < u "expBase" + u "mx") ∨
      (q1B u ≤ q ∧ q < q1B u + (u "mx" + (u "mx" - 1) * (u "gradBits" - 1))) := by
    unfold Named Q1 HoareQftMeasureValues.inst
    simp only [v1]; simp
  have hN2 (q : Nat) : Named (Q2 u) q ↔
      (u "gradBase" ≤ q ∧ q < u "gradBase" + 3 * u "gradBits") ∨
      (u "expBase" + u "mx" ≤ q ∧ q < u "expBase" + u "mx" + u "my") ∨
      (q2B u ≤ q ∧ q < q2B u + (u "my" + (u "my" - 1) * (u "gradBits" - 1))) := by
    unfold Named Q2 HoareQftMeasureValues.inst
    simp only [v2]; simp
  have I5 := qft_stage F1 (v1 u) c1 hc1 (v1_num u N) C1 hrow1 [] (mzR (vM u) ++ RAw u)
    (fun q hq ↦ by
      rcases hq with hq | hq
      · exact absurd hq List.not_mem_nil
      · have := hB3 q hq
        refine ⟨by simpa [v1] using! this.1, fun hn ↦ ?_⟩
        have hn' := (hN1 q).mp hn
        omega)
    (fun _ _ q hq ↦ absurd hq List.not_mem_nil) S _ _ _ I4
    (fun _ _ x hx ↦ by
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · simp only [HoareQftMeasureValues.inst, v1] at hj ⊢; simp at hj ⊢
        show mzOut (vM u) (L x) (u "gradBase" + j) = false
        rw [mzOut_low u N _ _ (by omega) (by omega)]
        exact (hL x hx).2 _ (by omega) (by omega)
      · simp only [HoareQftMeasureValues.inst, v1] at hj ⊢; simp at hj ⊢
        show mzOut (vM u) (L x) (q1B u + j) = false
        rw [mzOut_high u N _ _ (by omega) (by omega)]
        exact (hL x hx).1 _ (by omega))
  -- stage 5: the second readout
  have hW5 (q : Nat) (hq : q ∈ [] ++ Wr (HoareQftMeasureValues.inst (v1 u) 0) (v1 u "w")) :
      q1B u ≤ q ∧ q < q1B u + u "mx" := by
    obtain ⟨j, hj, rfl⟩ := (QftMeasureFramed.mem_Wr _ _ q).mp (by simpa using! hq)
    simp only [HoareQftMeasureValues.inst, v1] at hj ⊢; simp at hj ⊢; omega
  have hA5 (q : Nat) (hq : q ∈ Bn (HoareQftMeasureValues.inst (v1 u) 0) (v1 u "w" - 1)) :
      q1B u + u "mx" ≤ q ∧ q < q2B u := by
    have := (QftMeasureFramed.mem_Bn_iff _ G1 _ q).mp hq
    simp only [HoareQftMeasureValues.inst, v1] at this ⊢; simp at this ⊢; omega
  have I6 := qft_stage F2 (v2 u) c2 hc2 (v2_num u N) C2 hrow2
    ([] ++ Wr (HoareQftMeasureValues.inst (v1 u) 0) (v1 u "w"))
    (Bn (HoareQftMeasureValues.inst (v1 u) 0) (v1 u "w" - 1) ++ (mzR (vM u) ++ RAw u))
    (fun q hq ↦ by
      have hd : q < u "dim" ∧ (u "top" ≤ q ∧ q < q2B u ∨
          (u "recBase" ≤ q ∧ q < u "recTop")) := by
        rcases hq with hq | hq
        · have := hW5 q hq; exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
        · rcases List.mem_append.mp hq with h | h
          · have := hA5 q h; exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
          · have := hB3 q h
            rcases this.2.2 with h2 | h2
            · exact ⟨this.1, Or.inl ⟨this.2.1, by omega⟩⟩
            · exact ⟨this.1, Or.inr h2⟩
      refine ⟨by simpa [v2] using! hd.1, fun hn ↦ ?_⟩
      have hn' := (hN2 q).mp hn
      omega)
    (fun w hw q hq he ↦ by
      subst he
      have h1 := hW5 q hq
      rcases List.mem_append.mp hw with h | h
      · have := hA5 q h; omega
      · have := hB3 q h; omega)
    S _ _ _ I5
    (fun m _ x hx ↦ by
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · simp only [HoareQftMeasureValues.inst, v2] at hj ⊢; simp at hj ⊢
        exact qπ_grad _ G1 _ _ _ (by simp [HoareQftMeasureValues.inst, v1])
          (by simp [HoareQftMeasureValues.inst, v1]; omega)
      · simp only [HoareQftMeasureValues.inst, v2] at hj ⊢; simp at hj ⊢
        have hq : q2B u + j < u "dim" := by omega
        rw [qπ_off _ _ _ _ (by simpa [HoareQftMeasureValues.inst, v1] using! hq)
          (fun hn ↦ by have := (hN1 _).mp hn; omega)]
        show mzOut (vM u) (L x) (q2B u + j) = false
        rw [mzOut_high u N _ _ (by omega) hq]
        exact (hL x hx).1 _ (by omega))
  -- the state, the keys and the weights
  have hlen : ([] ++ Wr (HoareQftMeasureValues.inst (v1 u) 0) (v1 u "w")).length = u "mx" := by
    simp [QftMeasureFramed.Wr_length, v1]
  have hWlt : ∀ w ∈ W6 u, w < u "dim" := by
    intro w hw
    unfold W6 at hw
    rcases List.mem_append.mp hw with h | h
    · have := hW5 w h; omega
    · obtain ⟨j, hj, rfl⟩ := (QftMeasureFramed.mem_Wr _ _ w).mp h
      simp only [Q2, HoareQftMeasureValues.inst, v2] at hj ⊢; simp at hj ⊢; omega
  have key := FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr (amp' := ampK u a L) (lab' := labK u L) I6
    (by simpa [W6, Q1, Q2] using! hWlt)
    (fun M _ x _ ↦ by
      rw [hlen]
      simp only [List.length_nil, pow_zero, Nat.div_one, ampK]
      rfl)
    (fun M _ x _ q _ ↦ by
      rw [hlen]
      simp only [List.length_nil, pow_zero, Nat.div_one, labK]
      rfl)
  have hstate : frameL (u "dim") (u "gradBase") (u "gradBits") C2
      (frameL (u "dim") (u "gradBase") (u "gradBits") C1
        (frameP (u "dim") (u "gradBase") (u "gradBits") CP (c_eval CM ρ))) =
      (gU (u "dim") (u "gradBase") (u "gradBits"))ᴴ *
        c_eval C2 (c_eval C1 (c_eval CP (c_eval CM ρ))) *
        gU (u "dim") (u "gradBase") (u "gradBits") :=
    frames_collapse (u "dim") (u "gradBase") (u "gradBits") hfit CP C1 C2 _
  rw [← hstate]
  exact key

end chain

#verify_clean fam_chain_inv

end FormalRV.Audit.Gidney2025.TopFramed
