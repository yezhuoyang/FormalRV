import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopChain2

/-!
# Top-level chain on the branch invariant

This module composes the top's six statements on the branch invariant from the callees' parsed rows:
keyed on the two readout words, forgetting every record but those words, read in the gradient frame.
Each branch is the uniform family over the exponent `y` and the mask `s`, member `(y, s)` weighted by
`c0 · qφ₁ · qφ₂` and labelled with its measured accumulator word. `chain_inv_of` proves the invariant
after the whole top body from the start invariant `StartInv` of any approximate modexp, and `chain_inv`
proves it for the program's.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3Coherent (BrInv)
open ResourceProof (gDefs)
open HoareMzFramedRow (mzRow)
open QftMeasureFramed (mrow Wr Bn Named Qr labZ)
open ApproxFramed (arow aFuel)
open HoareQftMeasureState (lab)

/-- a read label's gradient band is clear -/
theorem qπ_grad (Q : HoareQftMeasureState.Inst) (G : HoareQftMeasureState.Geo Q)
    (r : Nat) (f : Nat → Bool) (q : Nat) (hq1 : Q.gradBase ≤ q)
    (hq2 : q < Q.gradBase + 3 * Q.g) : qπ Q r f q = false := by
  have := G.grad_sep; have := G.base_cb
  unfold qπ
  rw [QftMeasureFramed.labZ_named (Qr Q r) _ _ _ _ _ _
    (Or.inl ⟨by show Q.gradBase ≤ q; omega, by show q < Q.gradBase + 3 * Q.g; omega⟩)]
  change (if Q.gradBase ≤ q ∧ q < Q.gradBase + 3 * Q.g ∧ (q - Q.gradBase) % 3 = 1 then
      (0 : Nat).testBit ((q - Q.gradBase) / 3)
    else if Q.base ≤ q ∧ q < Q.base + (Q.w - Q.w) then (0 : Nat).testBit (q - Q.base)
    else if Q.base + (Q.w - Q.w) ≤ q ∧ q < Q.base + Q.w then
      r.testBit (Q.w - 1 - (q - Q.base))
    else if Q.cb ≤ q ∧ q < Q.cb + Q.w then r.testBit (q - Q.cb) else false) = false
  split_ifs <;> first | exact Nat.zero_testBit _ | rfl | omega

/-- off the readout's wires a read label is the label -/
theorem qπ_off (Q : HoareQftMeasureState.Inst) (r : Nat) (f : Nat → Bool) (q : Nat)
    (hq : q < Q.dim) (hn : ¬ Named Q q) : qπ Q r f q = f q := by
  unfold qπ
  rw [QftMeasureFramed.labZ_spect (Qr Q r) _ _ _ _ _ q hq hn, testBit_bitWord f Q.dim q hq]

/-- the state after the Hadamards and an approximate modexp `CA`, its records forgotten: what the
rest of the top reads of `CA` (`start_inv` proves it for `gApproxModexp`'s lowering) -/
def StartInv (T : Tables) (u : String → Nat) (CA : BaseCom (u "dim")) : Prop :=
  BrInv [] (RAw u) (PrimesFramed.SxQ u) (fun _ _ ↦ c0 u) (fun _ x ↦ L2 u x.1 (eA T u x))
    (c_eval CA (ψ1 u * (ψ1 u)ᴴ))

section chainOf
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

/-- the invariant after the whole top body, from the start invariant of any approximate
modexp -/
theorem chain_inv_of :
    BrInv (W6 u) (B6 u) (PrimesFramed.SxQ u) (amp6 T u) (lab6 T u)
      ((gU (u "dim") (u "gradBase") (u "gradBits"))ᴴ *
        c_eval C2 (c_eval C1 (c_eval CP (c_eval CM (c_eval CA (ψ1 u * (ψ1 u)ᴴ))))) *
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
    (PrimesFramed.SxQ u) _ _ _ I2
    (fun _ _ x _ k hk ↦ L2_high u N _ _ _ (by simp only [vM] at hk ⊢; simp; omega))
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
    (PrimesFramed.SxQ u) _ _ _ I3
    (fun _ _ x _ i hi ↦ by
      show L3 T u x (ScatterBandFramed.wire (u "gradBase") i) = false
      unfold ScatterBandFramed.wire
      rw [mz_off_dlog T u N _ (by omega) (by omega) (by omega),
        L2_dlog u N _ _ _ (by omega) (by omega)])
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
    (fun _ _ q hq ↦ absurd hq List.not_mem_nil) (PrimesFramed.SxQ u) _ _ _ I4
    (fun _ _ x _ ↦ by
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · simp only [HoareQftMeasureValues.inst, v1] at hj ⊢; simp at hj ⊢
        show L3 T u x (u "gradBase" + j) = false
        rw [mz_off_dlog T u N _ (by omega) (by omega) (by omega),
          L2_dlog u N _ _ _ (by omega) (by omega)]
      · simp only [HoareQftMeasureValues.inst, v1] at hj ⊢; simp at hj ⊢
        show L3 T u x (q1B u + j) = false
        rw [mz_off_high T u N _ (by omega) (by omega), L2_high u N _ _ _ (by omega)])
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
    (PrimesFramed.SxQ u) _ _ _ I5
    (fun m _ x _ ↦ by
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · simp only [HoareQftMeasureValues.inst, v2] at hj ⊢; simp at hj ⊢
        exact qπ_grad _ G1 _ _ _ (by simp [HoareQftMeasureValues.inst, v1])
          (by simp [HoareQftMeasureValues.inst, v1]; omega)
      · simp only [HoareQftMeasureValues.inst, v2] at hj ⊢; simp at hj ⊢
        have hq : q2B u + j < u "dim" := by omega
        rw [qπ_off _ _ _ _ (by simpa [HoareQftMeasureValues.inst, v1] using! hq)
          (fun hn ↦ by have := (hN1 _).mp hn; omega)]
        show L3 T u x (q2B u + j) = false
        rw [mz_off_high T u N _ (by omega) hq, L2_high u N _ _ _ (by omega)])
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
  have key := FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr (amp' := amp6 T u) (lab' := lab6 T u) I6
    (by simpa [W6, Q1, Q2] using! hWlt)
    (fun M _ x _ ↦ by
      rw [hlen]
      simp only [List.length_nil, pow_zero, Nat.div_one, amp6]
      rfl)
    (fun M _ x _ q _ ↦ by
      rw [hlen]
      simp only [List.length_nil, pow_zero, Nat.div_one, lab6]
      rfl)
  have hstate : frameL (u "dim") (u "gradBase") (u "gradBits") C2 (frameL (u "dim") (u "gradBase") (u "gradBits") C1
      (frameP (u "dim") (u "gradBase") (u "gradBits") CP (c_eval CM (c_eval CA (ψ1 u * (ψ1 u)ᴴ))))) =
      (gU (u "dim") (u "gradBase") (u "gradBits"))ᴴ *
        c_eval C2 (c_eval C1 (c_eval CP (c_eval CM (c_eval CA (ψ1 u * (ψ1 u)ᴴ))))) *
        gU (u "dim") (u "gradBase") (u "gradBits") :=
    frames_collapse (u "dim") (u "gradBase") (u "gradBits") hfit CP C1 C2 _
  rw [← hstate]
  exact key

end chainOf

section chain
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

/-- the invariant after the whole top body -/
theorem chain_inv :
    BrInv (W6 u) (B6 u) (PrimesFramed.SxQ u) (amp6 T u) (lab6 T u)
      ((gU (u "dim") (u "gradBase") (u "gradBits"))ᴴ *
        c_eval C2 (c_eval C1 (c_eval CP (c_eval CM (c_eval CA (ψ1 u * (ψ1 u)ᴴ))))) *
        gU (u "dim") (u "gradBase") (u "gradBits")) :=
  chain_inv_of T u N CA CM CP C1 C2 FM cM hvM hblockM FP cP hvP hblockP F1 c1 hc1 hrow1 F2 c2 hc2
    hrow2 (start_inv F c T u hu hTab N CA hra hrowA)

end chain

#verify_clean chain_inv_of
#verify_clean chain_inv

end FormalRV.Audit.Gidney2025.TopFramed
