import FormalRV.QParamPPM.CczTeleport.Auto.AutoBody

/-!
# The `|AutoCCZ>` template as a channel

`autoCom` is the template as commands: reset its nine sites (three triples), then `autoBody`.  On
every input clean on its records it is `CCZ` on the data `a b c`, followed by `autoJunk`, which acts
on the sites and records only (`auto_channel`).
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.Compile.Passes.Fusion FormalRV.Compile.Passes.WireView

variable {dim : Nat}

/-- ★ **One reset triple**: the three sites land in `|0⟩`, and every other clean wire stays clean. -/
theorem reset3 {u v w : Fin dim} {ru rv rw : Nat} (huv : (u : Nat) ≠ v) (huw : (u : Nat) ≠ w)
    (hvw : (v : Nat) ≠ w) (hru : ru < dim) (hrv : rv < dim) (hrw : rw < dim)
    (h1 : ru ≠ rv) (h2 : ru ≠ rw) (h3 : rv ≠ rw)
    (uu : ru ≠ (u : Nat)) (uv : ru ≠ (v : Nat)) (uw : ru ≠ (w : Nat))
    (vu : rv ≠ (u : Nat)) (vv : rv ≠ (v : Nat)) (vw : rv ≠ (w : Nat))
    (wu : rw ≠ (u : Nat)) (wv : rw ≠ (v : Nat)) (ww : rw ≠ (w : Nat))
    (ρ : DensityMat dim) (hρu : SuppAt dim ru false ρ) (hρv : SuppAt dim rv false ρ)
    (hρw : SuppAt dim rw false ρ) :
    SuppAt dim u false (c_eval (resetCom u v w ru rv rw) ρ) ∧
      SuppAt dim v false (c_eval (resetCom u v w ru rv rw) ρ) ∧
      SuppAt dim w false (c_eval (resetCom u v w ru rv rw) ρ) ∧
      ∀ q, q < dim → q ≠ u → q ≠ v → q ≠ w → q ≠ ru → q ≠ rv → q ≠ rw →
        SuppAt dim q false ρ → SuppAt dim q false (c_eval (resetCom u v w ru rv rw) ρ) := by
  have e : c_eval (resetCom u v w ru rv rw) ρ = c_eval (mzIntoComC dim w rw)
      (c_eval (mzIntoComC dim v rv) (c_eval (mzIntoComC dim u ru) ρ)) := by
    simp only [resetCom, c_eval_useq_rw]
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact suppAt_c_eval_of_fresh u.isLt _ (mzInto_fresh huw (Ne.symm wu))
      (suppAt_c_eval_of_fresh u.isLt _ (mzInto_fresh huv (Ne.symm vu))
        (mzInto_lands_clean dim u ru u.isLt hru (Ne.symm uu) ρ hρu))
  · exact suppAt_c_eval_of_fresh v.isLt _ (mzInto_fresh hvw (Ne.symm wv))
      (mzInto_lands_clean dim v rv v.isLt hrv (Ne.symm vv) _
        (suppAt_c_eval_of_fresh hrv _ (mzInto_fresh vu (Ne.symm h1)) hρv))
  · exact mzInto_lands_clean dim w rw w.isLt hrw (Ne.symm ww) _
      (suppAt_c_eval_of_fresh hrw _ (mzInto_fresh wv (Ne.symm h3))
        (suppAt_c_eval_of_fresh hrw _ (mzInto_fresh wu (Ne.symm h2)) hρw))
  · intro q hq q1 q2 q3 q4 q5 q6 hρq
    exact suppAt_c_eval_of_fresh hq _ (mzInto_fresh q3 q6) (suppAt_c_eval_of_fresh hq _
      (mzInto_fresh q2 q5) (suppAt_c_eval_of_fresh hq _ (mzInto_fresh q1 q4) hρq))

theorem pairT_conj {z1 z2 x1 x2 : Nat} {U : Square dim} (hU : ∀ r ∈ [z1, z2, x1, x2], CommutesAt U r)
    (c s1 s2 : Bool) (T : DensityMat dim) :
    conjBy U (pairT z1 z2 x1 x2 c s1 s2 T) = pairT z1 z2 x1 x2 c s1 s2 (conjBy U T) := by
  unfold pairT; split
  · rw [flip_comm (hU z2 (by simp)), flip_comm (hU z1 (by simp))]
  · rw [flip_comm (hU x2 (by simp)), flip_comm (hU x1 (by simp))]

theorem allRecs_conj {m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat}
    {U : Square dim}
    (hU : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂],
      CommutesAt U r) (i : AIdx) (τ : DensityMat dim) :
    conjBy U (allRecs m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ i τ) =
      allRecs m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ i (conjBy U τ) := by
  unfold allRecs
  have m4 : ∀ {l : List Nat}, (∀ r ∈ l, r ∈ [m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁,
      xb₂, zc₁, zc₂, xc₁, xc₂]) → ∀ r ∈ l, CommutesAt U r := fun hl r hr ↦ hU r (hl r hr)
  have hc : ∀ r ∈ [zc₁, zc₂, xc₁, xc₂], CommutesAt U r := m4 (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp)
  have hb : ∀ r ∈ [zb₁, zb₂, xb₁, xb₂], CommutesAt U r := m4 (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp)
  have ha : ∀ r ∈ [za₁, za₂, xa₁, xa₂], CommutesAt U r := m4 (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp)
  have hr : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃], CommutesAt U r := m4 (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  rw [pairT_conj hc, pairT_conj hb, pairT_conj ha, recs_conj hr]

section template

variable (a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim) (rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ : Nat)
  (M m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat) (Fa Fb Fc : BaseCom dim)

/-- Reset the nine sites. -/
noncomputable def autoResetCom : BaseCom dim :=
  Com.useq (resetCom x y z rx ry rz) (Com.useq (resetCom p1 q1 p2 r₃ r₄ r₅) (resetCom q2 p3 q3 r₆ r₇ r₈))

/-- Set the nine reset records to `0` (the identity on admitted inputs). -/
noncomputable def autoCleanCom : BaseCom dim :=
  Com.useq (cleanCom rx ry rz) (Com.useq (cleanCom r₃ r₄ r₅) (cleanCom r₆ r₇ r₈))

/-- The whole `|AutoCCZ>` template (target coupled through `Z`). -/
noncomputable def autoCom : BaseCom dim :=
  Com.useq (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈)
    (autoBody a b c x y z p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂
      zc₁ zc₂ xc₁ xc₂ Fa Fb Fc)

/-- ★ **The template's junk**: for each branch, its weight, the ancillas' readout states and the
written records, after the reset. -/
noncomputable def autoJunk (σ : DensityMat dim) : DensityMat dim :=
  ∑ i : AIdx, (autoW i.base.ma i.base.mb i.base.mc i.base.sx i.base.sy i.base.sz i.s1 i.s2 i.t1 i.t2
      i.w1 i.w2 * star (autoW i.base.ma i.base.mb i.base.mc i.base.sx i.base.sy i.base.sz i.s1 i.s2
        i.t1 i.t2 i.w1 i.w2)) •
    conjBy (autoAnc x y z p1 q1 p2 q2 p3 q3 i.base.ma i.base.mb i.base.mc i.base.sx i.base.sy
        i.base.sz i.s1 i.s2 i.t1 i.t2 i.w1 i.w2)
      (allRecs m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ i
        (c_eval (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈)
          (c_eval (autoCleanCom rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) σ)))


theorem autoReset_conj {U : Square dim}
    (hU : ∀ w ∈ [(x : Nat), y, z, rx, ry, rz, (p1 : Nat), q1, p2, r₃, r₄, r₅, (q2 : Nat), p3, q3, r₆, r₇,
      r₈], CommutesAt U w) (ρ : DensityMat dim) :
    conjBy U (c_eval (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) ρ) =
      c_eval (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) (conjBy U ρ) := by
  unfold autoResetCom
  simp only [c_eval_useq_rw]
  rw [resetCom_conj (fun w hw ↦ hU w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with h | h | h | h | h | h <;> simp [h])),
    resetCom_conj (fun w hw ↦ hU w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with h | h | h | h | h | h <;> simp [h])),
    resetCom_conj (fun w hw ↦ hU w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with h | h | h | h | h | h <;> simp [h]))]

theorem autoClean_id {σ : DensityMat dim}
    (h : ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈], SuppAt dim r false σ) :
    c_eval (autoCleanCom rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) σ = σ := by
  unfold autoCleanCom
  simp only [c_eval_useq_rw]
  rw [cleanCom_id (h rx (by simp)) (h ry (by simp)) (h rz (by simp)),
    cleanCom_id (h r₃ (by simp)) (h r₄ (by simp)) (h r₅ (by simp)),
    cleanCom_id (h r₆ (by simp)) (h r₇ (by simp)) (h r₈ (by simp))]

theorem commute_autoAnc {K : Square dim}
    (h : ∀ q : Fin dim, q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → CommutesAt K q)
    (ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 : Bool) :
    K * autoAnc x y z p1 q1 p2 q2 p3 q3 ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 =
      autoAnc x y z p1 q1 p2 q2 p3 q3 ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 * K := by
  have cw : ∀ q : Fin dim, q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → ∀ U,
      Commute K (rv dim (wireOp dim q U)) := by
    intro q hq U; rw [rv_wireOp]; exact h q hq U
  have cj : ∀ p q : Fin dim, p ∈ [x, y, z, p1, q1, p2, q2, p3, q3] →
      q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → ∀ c s1 s2 : Bool,
      Commute K (rv dim (junkP p q c s1 s2)) := by
    intro p q hp hq c s1 s2
    unfold junkP
    cases c
    · rw [if_neg Bool.false_ne_true, rv_mul]; exact (cw q hq _).mul_right (cw p hp _)
    · rw [if_pos rfl, rv_mul]; exact (cw q hq _).mul_right (cw p hp _)
  refine Commute.eq ?_
  unfold autoAnc
  rw [rv_mul, rv_mul, rv_mul, rv_mul, rv_mul]
  exact ((cw x (by simp) _).mul_right ((cw y (by simp) _).mul_right (cw z (by simp) _))).mul_right
    ((cj p3 q3 (by simp) (by simp) _ _ _).mul_right ((cj p2 q2 (by simp) (by simp) _ _ _).mul_right
      (cj p1 q1 (by simp) (by simp) _ _ _)))

end template

/-! ## The channel -/

set_option maxHeartbeats 0 in
/-- ★★ **The `|AutoCCZ⟩` template is `CCZ` followed by junk.**  On every input clean on the
template's records and reset records, the template's command is `CCZ` on the data `a b c`, followed
by `autoJunk`, which acts only on the sites and records. -/
theorem auto_channel (a b c x y z p1 q1 p2 q2 p3 q3 : Fin dim) (rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ : Nat)
    (M m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat) (Fa Fb Fc : BaseCom dim)
    (hD : [a, b, c, x, y, z, p1, q1, p2, q2, p3, q3].Nodup)
    (hR : [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂].Nodup)
    (hRlt : ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], r < dim)
    (hRD : ∀ r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], r ∉ [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3])
    (hFa : ∀ σ, c_eval Fa σ = conjBy (pad_u dim a σz) σ)
    (hFb : ∀ σ, c_eval Fb σ = conjBy (pad_u dim b σz) σ)
    (hFc : ∀ σ, c_eval Fc σ = conjBy (pad_u dim c σz) σ)
    (hFfresh : ∀ m ∈ [m₁, m₂, m₃], ComFresh m Fa ∧ ComFresh m Fb ∧ ComFresh m Fc)
    (ρ : DensityMat dim) (hρ : CleanOn dim [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] ρ) :
    c_eval (autoCom a b c x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ M m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc) ρ =
      autoJunk x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ (conjBy (cczP a b c) ρ) := by
  have hD' := hD
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hD'
  obtain ⟨⟨hw0_w1, hw0_w2, hw0_w3, hw0_w4, hw0_w5, hw0_w6, hw0_w7, hw0_w8, hw0_w9, hw0_w10, hw0_w11⟩, ⟨hw1_w2, hw1_w3, hw1_w4, hw1_w5, hw1_w6, hw1_w7, hw1_w8, hw1_w9, hw1_w10, hw1_w11⟩, ⟨hw2_w3, hw2_w4, hw2_w5, hw2_w6, hw2_w7, hw2_w8, hw2_w9, hw2_w10, hw2_w11⟩, ⟨hw3_w4, hw3_w5, hw3_w6, hw3_w7, hw3_w8, hw3_w9, hw3_w10, hw3_w11⟩, ⟨hw4_w5, hw4_w6, hw4_w7, hw4_w8, hw4_w9, hw4_w10, hw4_w11⟩, ⟨hw5_w6, hw5_w7, hw5_w8, hw5_w9, hw5_w10, hw5_w11⟩, ⟨hw6_w7, hw6_w8, hw6_w9, hw6_w10, hw6_w11⟩, ⟨hw7_w8, hw7_w9, hw7_w10, hw7_w11⟩, ⟨hw8_w9, hw8_w10, hw8_w11⟩, ⟨hw9_w10, hw9_w11⟩, hw10_w11, -⟩ := hD'
  have hR' := hR
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hR'
  obtain ⟨⟨hr0_r1, hr0_r2, hr0_r3, hr0_r4, hr0_r5, hr0_r6, hr0_r7, hr0_r8, hr0_r9, hr0_r10, hr0_r11, hr0_r12, hr0_r13, hr0_r14, hr0_r15, hr0_r16, hr0_r17, hr0_r18, hr0_r19, hr0_r20, hr0_r21, hr0_r22, hr0_r23, hr0_r24, hr0_r25, hr0_r26, hr0_r27⟩, ⟨hr1_r2, hr1_r3, hr1_r4, hr1_r5, hr1_r6, hr1_r7, hr1_r8, hr1_r9, hr1_r10, hr1_r11, hr1_r12, hr1_r13, hr1_r14, hr1_r15, hr1_r16, hr1_r17, hr1_r18, hr1_r19, hr1_r20, hr1_r21, hr1_r22, hr1_r23, hr1_r24, hr1_r25, hr1_r26, hr1_r27⟩, ⟨hr2_r3, hr2_r4, hr2_r5, hr2_r6, hr2_r7, hr2_r8, hr2_r9, hr2_r10, hr2_r11, hr2_r12, hr2_r13, hr2_r14, hr2_r15, hr2_r16, hr2_r17, hr2_r18, hr2_r19, hr2_r20, hr2_r21, hr2_r22, hr2_r23, hr2_r24, hr2_r25, hr2_r26, hr2_r27⟩, ⟨hr3_r4, hr3_r5, hr3_r6, hr3_r7, hr3_r8, hr3_r9, hr3_r10, hr3_r11, hr3_r12, hr3_r13, hr3_r14, hr3_r15, hr3_r16, hr3_r17, hr3_r18, hr3_r19, hr3_r20, hr3_r21, hr3_r22, hr3_r23, hr3_r24, hr3_r25, hr3_r26, hr3_r27⟩, ⟨hr4_r5, hr4_r6, hr4_r7, hr4_r8, hr4_r9, hr4_r10, hr4_r11, hr4_r12, hr4_r13, hr4_r14, hr4_r15, hr4_r16, hr4_r17, hr4_r18, hr4_r19, hr4_r20, hr4_r21, hr4_r22, hr4_r23, hr4_r24, hr4_r25, hr4_r26, hr4_r27⟩, ⟨hr5_r6, hr5_r7, hr5_r8, hr5_r9, hr5_r10, hr5_r11, hr5_r12, hr5_r13, hr5_r14, hr5_r15, hr5_r16, hr5_r17, hr5_r18, hr5_r19, hr5_r20, hr5_r21, hr5_r22, hr5_r23, hr5_r24, hr5_r25, hr5_r26, hr5_r27⟩, ⟨hr6_r7, hr6_r8, hr6_r9, hr6_r10, hr6_r11, hr6_r12, hr6_r13, hr6_r14, hr6_r15, hr6_r16, hr6_r17, hr6_r18, hr6_r19, hr6_r20, hr6_r21, hr6_r22, hr6_r23, hr6_r24, hr6_r25, hr6_r26, hr6_r27⟩, ⟨hr7_r8, hr7_r9, hr7_r10, hr7_r11, hr7_r12, hr7_r13, hr7_r14, hr7_r15, hr7_r16, hr7_r17, hr7_r18, hr7_r19, hr7_r20, hr7_r21, hr7_r22, hr7_r23, hr7_r24, hr7_r25, hr7_r26, hr7_r27⟩, ⟨hr8_r9, hr8_r10, hr8_r11, hr8_r12, hr8_r13, hr8_r14, hr8_r15, hr8_r16, hr8_r17, hr8_r18, hr8_r19, hr8_r20, hr8_r21, hr8_r22, hr8_r23, hr8_r24, hr8_r25, hr8_r26, hr8_r27⟩, ⟨hr9_r10, hr9_r11, hr9_r12, hr9_r13, hr9_r14, hr9_r15, hr9_r16, hr9_r17, hr9_r18, hr9_r19, hr9_r20, hr9_r21, hr9_r22, hr9_r23, hr9_r24, hr9_r25, hr9_r26, hr9_r27⟩, ⟨hr10_r11, hr10_r12, hr10_r13, hr10_r14, hr10_r15, hr10_r16, hr10_r17, hr10_r18, hr10_r19, hr10_r20, hr10_r21, hr10_r22, hr10_r23, hr10_r24, hr10_r25, hr10_r26, hr10_r27⟩, ⟨hr11_r12, hr11_r13, hr11_r14, hr11_r15, hr11_r16, hr11_r17, hr11_r18, hr11_r19, hr11_r20, hr11_r21, hr11_r22, hr11_r23, hr11_r24, hr11_r25, hr11_r26, hr11_r27⟩, ⟨hr12_r13, hr12_r14, hr12_r15, hr12_r16, hr12_r17, hr12_r18, hr12_r19, hr12_r20, hr12_r21, hr12_r22, hr12_r23, hr12_r24, hr12_r25, hr12_r26, hr12_r27⟩, ⟨hr13_r14, hr13_r15, hr13_r16, hr13_r17, hr13_r18, hr13_r19, hr13_r20, hr13_r21, hr13_r22, hr13_r23, hr13_r24, hr13_r25, hr13_r26, hr13_r27⟩, ⟨hr14_r15, hr14_r16, hr14_r17, hr14_r18, hr14_r19, hr14_r20, hr14_r21, hr14_r22, hr14_r23, hr14_r24, hr14_r25, hr14_r26, hr14_r27⟩, ⟨hr15_r16, hr15_r17, hr15_r18, hr15_r19, hr15_r20, hr15_r21, hr15_r22, hr15_r23, hr15_r24, hr15_r25, hr15_r26, hr15_r27⟩, ⟨hr16_r17, hr16_r18, hr16_r19, hr16_r20, hr16_r21, hr16_r22, hr16_r23, hr16_r24, hr16_r25, hr16_r26, hr16_r27⟩, ⟨hr17_r18, hr17_r19, hr17_r20, hr17_r21, hr17_r22, hr17_r23, hr17_r24, hr17_r25, hr17_r26, hr17_r27⟩, ⟨hr18_r19, hr18_r20, hr18_r21, hr18_r22, hr18_r23, hr18_r24, hr18_r25, hr18_r26, hr18_r27⟩, ⟨hr19_r20, hr19_r21, hr19_r22, hr19_r23, hr19_r24, hr19_r25, hr19_r26, hr19_r27⟩, ⟨hr20_r21, hr20_r22, hr20_r23, hr20_r24, hr20_r25, hr20_r26, hr20_r27⟩, ⟨hr21_r22, hr21_r23, hr21_r24, hr21_r25, hr21_r26, hr21_r27⟩, ⟨hr22_r23, hr22_r24, hr22_r25, hr22_r26, hr22_r27⟩, ⟨hr23_r24, hr23_r25, hr23_r26, hr23_r27⟩, ⟨hr24_r25, hr24_r26, hr24_r27⟩, ⟨hr25_r26, hr25_r27⟩, hr26_r27, -⟩ := hR'
  have nx : ∀ {u v : Fin dim}, u ≠ v → (u : Nat) ≠ v := fun h e ↦ h (Fin.ext e)
  have inD : ∀ q : Fin dim, q ∈ [a, b, c, x, y, z, p1, q1, p2, q2, p3, q3] → (q : Nat) ∈ [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3] := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have wr : ∀ (w : Fin dim) (r : Nat), w ∈ [a, b, c, x, y, z, p1, q1, p2, q2, p3, q3] → r ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] →
      (w : Nat) ≠ r := fun w r hw hr e ↦ hRD r hr (e ▸ inD w hw)
  -- the reset
  have e : c_eval (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) ρ =
      c_eval (resetCom q2 p3 q3 r₆ r₇ r₈) (c_eval (resetCom p1 q1 p2 r₃ r₄ r₅)
        (c_eval (resetCom x y z rx ry rz) ρ)) := by
    simp only [autoResetCom, c_eval_useq_rw]
  obtain ⟨A1, A2, A3, A4⟩ := reset3 (u := x) (v := y) (w := z) (nx hw3_w4) (nx hw3_w5) (nx hw4_w5)
    (hRlt rx (by simp)) (hRlt ry (by simp)) (hRlt rz (by simp)) hr0_r1 hr0_r2 hr1_r2
    (Ne.symm (wr x rx (by simp) (by simp))) (Ne.symm (wr y rx (by simp) (by simp))) (Ne.symm (wr z rx (by simp) (by simp)))
    (Ne.symm (wr x ry (by simp) (by simp))) (Ne.symm (wr y ry (by simp) (by simp))) (Ne.symm (wr z ry (by simp) (by simp)))
    (Ne.symm (wr x rz (by simp) (by simp))) (Ne.symm (wr y rz (by simp) (by simp))) (Ne.symm (wr z rz (by simp) (by simp)))
    ρ
    (hρ rx (by simp))
    (hρ ry (by simp))
    (hρ rz (by simp))
  obtain ⟨B1, B2, B3, B4⟩ := reset3 (u := p1) (v := q1) (w := p2) (nx hw6_w7) (nx hw6_w8) (nx hw7_w8)
    (hRlt r₃ (by simp)) (hRlt r₄ (by simp)) (hRlt r₅ (by simp)) hr3_r4 hr3_r5 hr4_r5
    (Ne.symm (wr p1 r₃ (by simp) (by simp))) (Ne.symm (wr q1 r₃ (by simp) (by simp))) (Ne.symm (wr p2 r₃ (by simp) (by simp)))
    (Ne.symm (wr p1 r₄ (by simp) (by simp))) (Ne.symm (wr q1 r₄ (by simp) (by simp))) (Ne.symm (wr p2 r₄ (by simp) (by simp)))
    (Ne.symm (wr p1 r₅ (by simp) (by simp))) (Ne.symm (wr q1 r₅ (by simp) (by simp))) (Ne.symm (wr p2 r₅ (by simp) (by simp)))
    (c_eval (resetCom x y z rx ry rz) ρ)
    (A4 r₃ (hRlt r₃ (by simp)) (Ne.symm (wr x r₃ (by simp) (by simp))) (Ne.symm (wr y r₃ (by simp) (by simp))) (Ne.symm (wr z r₃ (by simp) (by simp))) (Ne.symm hr0_r3) (Ne.symm hr1_r3) (Ne.symm hr2_r3) (hρ r₃ (by simp)))
    (A4 r₄ (hRlt r₄ (by simp)) (Ne.symm (wr x r₄ (by simp) (by simp))) (Ne.symm (wr y r₄ (by simp) (by simp))) (Ne.symm (wr z r₄ (by simp) (by simp))) (Ne.symm hr0_r4) (Ne.symm hr1_r4) (Ne.symm hr2_r4) (hρ r₄ (by simp)))
    (A4 r₅ (hRlt r₅ (by simp)) (Ne.symm (wr x r₅ (by simp) (by simp))) (Ne.symm (wr y r₅ (by simp) (by simp))) (Ne.symm (wr z r₅ (by simp) (by simp))) (Ne.symm hr0_r5) (Ne.symm hr1_r5) (Ne.symm hr2_r5) (hρ r₅ (by simp)))
  obtain ⟨C1, C2, C3, C4⟩ := reset3 (u := q2) (v := p3) (w := q3) (nx hw9_w10) (nx hw9_w11) (nx hw10_w11)
    (hRlt r₆ (by simp)) (hRlt r₇ (by simp)) (hRlt r₈ (by simp)) hr6_r7 hr6_r8 hr7_r8
    (Ne.symm (wr q2 r₆ (by simp) (by simp))) (Ne.symm (wr p3 r₆ (by simp) (by simp))) (Ne.symm (wr q3 r₆ (by simp) (by simp)))
    (Ne.symm (wr q2 r₇ (by simp) (by simp))) (Ne.symm (wr p3 r₇ (by simp) (by simp))) (Ne.symm (wr q3 r₇ (by simp) (by simp)))
    (Ne.symm (wr q2 r₈ (by simp) (by simp))) (Ne.symm (wr p3 r₈ (by simp) (by simp))) (Ne.symm (wr q3 r₈ (by simp) (by simp)))
    (c_eval (resetCom p1 q1 p2 r₃ r₄ r₅) (c_eval (resetCom x y z rx ry rz) ρ))
    (B4 r₆ (hRlt r₆ (by simp)) (Ne.symm (wr p1 r₆ (by simp) (by simp))) (Ne.symm (wr q1 r₆ (by simp) (by simp))) (Ne.symm (wr p2 r₆ (by simp) (by simp))) (Ne.symm hr3_r6) (Ne.symm hr4_r6) (Ne.symm hr5_r6) (A4 r₆ (hRlt r₆ (by simp)) (Ne.symm (wr x r₆ (by simp) (by simp))) (Ne.symm (wr y r₆ (by simp) (by simp))) (Ne.symm (wr z r₆ (by simp) (by simp))) (Ne.symm hr0_r6) (Ne.symm hr1_r6) (Ne.symm hr2_r6) (hρ r₆ (by simp))))
    (B4 r₇ (hRlt r₇ (by simp)) (Ne.symm (wr p1 r₇ (by simp) (by simp))) (Ne.symm (wr q1 r₇ (by simp) (by simp))) (Ne.symm (wr p2 r₇ (by simp) (by simp))) (Ne.symm hr3_r7) (Ne.symm hr4_r7) (Ne.symm hr5_r7) (A4 r₇ (hRlt r₇ (by simp)) (Ne.symm (wr x r₇ (by simp) (by simp))) (Ne.symm (wr y r₇ (by simp) (by simp))) (Ne.symm (wr z r₇ (by simp) (by simp))) (Ne.symm hr0_r7) (Ne.symm hr1_r7) (Ne.symm hr2_r7) (hρ r₇ (by simp))))
    (B4 r₈ (hRlt r₈ (by simp)) (Ne.symm (wr p1 r₈ (by simp) (by simp))) (Ne.symm (wr q1 r₈ (by simp) (by simp))) (Ne.symm (wr p2 r₈ (by simp) (by simp))) (Ne.symm hr3_r8) (Ne.symm hr4_r8) (Ne.symm hr5_r8) (A4 r₈ (hRlt r₈ (by simp)) (Ne.symm (wr x r₈ (by simp) (by simp))) (Ne.symm (wr y r₈ (by simp) (by simp))) (Ne.symm (wr z r₈ (by simp) (by simp))) (Ne.symm hr0_r8) (Ne.symm hr1_r8) (Ne.symm hr2_r8) (hρ r₈ (by simp))))
  have hτS : ∀ q : Fin dim, q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] →
      SuppAt dim q false (c_eval (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) ρ) := by
    intro q hq; rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h | h
    · rw [h]; exact (C4 (x : Nat) x.isLt (nx hw3_w9) (nx hw3_w10) (nx hw3_w11) (wr x r₆ (by simp) (by simp)) (wr x r₇ (by simp) (by simp)) (wr x r₈ (by simp) (by simp)) (B4 (x : Nat) x.isLt (nx hw3_w6) (nx hw3_w7) (nx hw3_w8) (wr x r₃ (by simp) (by simp)) (wr x r₄ (by simp) (by simp)) (wr x r₅ (by simp) (by simp)) A1))
    · rw [h]; exact (C4 (y : Nat) y.isLt (nx hw4_w9) (nx hw4_w10) (nx hw4_w11) (wr y r₆ (by simp) (by simp)) (wr y r₇ (by simp) (by simp)) (wr y r₈ (by simp) (by simp)) (B4 (y : Nat) y.isLt (nx hw4_w6) (nx hw4_w7) (nx hw4_w8) (wr y r₃ (by simp) (by simp)) (wr y r₄ (by simp) (by simp)) (wr y r₅ (by simp) (by simp)) A2))
    · rw [h]; exact (C4 (z : Nat) z.isLt (nx hw5_w9) (nx hw5_w10) (nx hw5_w11) (wr z r₆ (by simp) (by simp)) (wr z r₇ (by simp) (by simp)) (wr z r₈ (by simp) (by simp)) (B4 (z : Nat) z.isLt (nx hw5_w6) (nx hw5_w7) (nx hw5_w8) (wr z r₃ (by simp) (by simp)) (wr z r₄ (by simp) (by simp)) (wr z r₅ (by simp) (by simp)) A3))
    · rw [h]; exact (C4 (p1 : Nat) p1.isLt (nx hw6_w9) (nx hw6_w10) (nx hw6_w11) (wr p1 r₆ (by simp) (by simp)) (wr p1 r₇ (by simp) (by simp)) (wr p1 r₈ (by simp) (by simp)) B1)
    · rw [h]; exact (C4 (q1 : Nat) q1.isLt (nx hw7_w9) (nx hw7_w10) (nx hw7_w11) (wr q1 r₆ (by simp) (by simp)) (wr q1 r₇ (by simp) (by simp)) (wr q1 r₈ (by simp) (by simp)) B2)
    · rw [h]; exact (C4 (p2 : Nat) p2.isLt (nx hw8_w9) (nx hw8_w10) (nx hw8_w11) (wr p2 r₆ (by simp) (by simp)) (wr p2 r₇ (by simp) (by simp)) (wr p2 r₈ (by simp) (by simp)) B3)
    · rw [h]; exact C1
    · rw [h]; exact C2
    · rw [h]; exact C3
  have hτR : CleanOn dim [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] (c_eval (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) ρ) := by
    intro r hr; rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact (C4 M (hRlt M (by simp)) (Ne.symm (wr q2 M (by simp) (by simp))) (Ne.symm (wr p3 M (by simp) (by simp))) (Ne.symm (wr q3 M (by simp) (by simp))) (Ne.symm hr6_r9) (Ne.symm hr7_r9) (Ne.symm hr8_r9) (B4 M (hRlt M (by simp)) (Ne.symm (wr p1 M (by simp) (by simp))) (Ne.symm (wr q1 M (by simp) (by simp))) (Ne.symm (wr p2 M (by simp) (by simp))) (Ne.symm hr3_r9) (Ne.symm hr4_r9) (Ne.symm hr5_r9) (A4 M (hRlt M (by simp)) (Ne.symm (wr x M (by simp) (by simp))) (Ne.symm (wr y M (by simp) (by simp))) (Ne.symm (wr z M (by simp) (by simp))) (Ne.symm hr0_r9) (Ne.symm hr1_r9) (Ne.symm hr2_r9) (hρ M (by simp)))))
    · rw [h]; exact (C4 m₁ (hRlt m₁ (by simp)) (Ne.symm (wr q2 m₁ (by simp) (by simp))) (Ne.symm (wr p3 m₁ (by simp) (by simp))) (Ne.symm (wr q3 m₁ (by simp) (by simp))) (Ne.symm hr6_r10) (Ne.symm hr7_r10) (Ne.symm hr8_r10) (B4 m₁ (hRlt m₁ (by simp)) (Ne.symm (wr p1 m₁ (by simp) (by simp))) (Ne.symm (wr q1 m₁ (by simp) (by simp))) (Ne.symm (wr p2 m₁ (by simp) (by simp))) (Ne.symm hr3_r10) (Ne.symm hr4_r10) (Ne.symm hr5_r10) (A4 m₁ (hRlt m₁ (by simp)) (Ne.symm (wr x m₁ (by simp) (by simp))) (Ne.symm (wr y m₁ (by simp) (by simp))) (Ne.symm (wr z m₁ (by simp) (by simp))) (Ne.symm hr0_r10) (Ne.symm hr1_r10) (Ne.symm hr2_r10) (hρ m₁ (by simp)))))
    · rw [h]; exact (C4 m₂ (hRlt m₂ (by simp)) (Ne.symm (wr q2 m₂ (by simp) (by simp))) (Ne.symm (wr p3 m₂ (by simp) (by simp))) (Ne.symm (wr q3 m₂ (by simp) (by simp))) (Ne.symm hr6_r11) (Ne.symm hr7_r11) (Ne.symm hr8_r11) (B4 m₂ (hRlt m₂ (by simp)) (Ne.symm (wr p1 m₂ (by simp) (by simp))) (Ne.symm (wr q1 m₂ (by simp) (by simp))) (Ne.symm (wr p2 m₂ (by simp) (by simp))) (Ne.symm hr3_r11) (Ne.symm hr4_r11) (Ne.symm hr5_r11) (A4 m₂ (hRlt m₂ (by simp)) (Ne.symm (wr x m₂ (by simp) (by simp))) (Ne.symm (wr y m₂ (by simp) (by simp))) (Ne.symm (wr z m₂ (by simp) (by simp))) (Ne.symm hr0_r11) (Ne.symm hr1_r11) (Ne.symm hr2_r11) (hρ m₂ (by simp)))))
    · rw [h]; exact (C4 m₃ (hRlt m₃ (by simp)) (Ne.symm (wr q2 m₃ (by simp) (by simp))) (Ne.symm (wr p3 m₃ (by simp) (by simp))) (Ne.symm (wr q3 m₃ (by simp) (by simp))) (Ne.symm hr6_r12) (Ne.symm hr7_r12) (Ne.symm hr8_r12) (B4 m₃ (hRlt m₃ (by simp)) (Ne.symm (wr p1 m₃ (by simp) (by simp))) (Ne.symm (wr q1 m₃ (by simp) (by simp))) (Ne.symm (wr p2 m₃ (by simp) (by simp))) (Ne.symm hr3_r12) (Ne.symm hr4_r12) (Ne.symm hr5_r12) (A4 m₃ (hRlt m₃ (by simp)) (Ne.symm (wr x m₃ (by simp) (by simp))) (Ne.symm (wr y m₃ (by simp) (by simp))) (Ne.symm (wr z m₃ (by simp) (by simp))) (Ne.symm hr0_r12) (Ne.symm hr1_r12) (Ne.symm hr2_r12) (hρ m₃ (by simp)))))
    · rw [h]; exact (C4 s₁ (hRlt s₁ (by simp)) (Ne.symm (wr q2 s₁ (by simp) (by simp))) (Ne.symm (wr p3 s₁ (by simp) (by simp))) (Ne.symm (wr q3 s₁ (by simp) (by simp))) (Ne.symm hr6_r13) (Ne.symm hr7_r13) (Ne.symm hr8_r13) (B4 s₁ (hRlt s₁ (by simp)) (Ne.symm (wr p1 s₁ (by simp) (by simp))) (Ne.symm (wr q1 s₁ (by simp) (by simp))) (Ne.symm (wr p2 s₁ (by simp) (by simp))) (Ne.symm hr3_r13) (Ne.symm hr4_r13) (Ne.symm hr5_r13) (A4 s₁ (hRlt s₁ (by simp)) (Ne.symm (wr x s₁ (by simp) (by simp))) (Ne.symm (wr y s₁ (by simp) (by simp))) (Ne.symm (wr z s₁ (by simp) (by simp))) (Ne.symm hr0_r13) (Ne.symm hr1_r13) (Ne.symm hr2_r13) (hρ s₁ (by simp)))))
    · rw [h]; exact (C4 s₂ (hRlt s₂ (by simp)) (Ne.symm (wr q2 s₂ (by simp) (by simp))) (Ne.symm (wr p3 s₂ (by simp) (by simp))) (Ne.symm (wr q3 s₂ (by simp) (by simp))) (Ne.symm hr6_r14) (Ne.symm hr7_r14) (Ne.symm hr8_r14) (B4 s₂ (hRlt s₂ (by simp)) (Ne.symm (wr p1 s₂ (by simp) (by simp))) (Ne.symm (wr q1 s₂ (by simp) (by simp))) (Ne.symm (wr p2 s₂ (by simp) (by simp))) (Ne.symm hr3_r14) (Ne.symm hr4_r14) (Ne.symm hr5_r14) (A4 s₂ (hRlt s₂ (by simp)) (Ne.symm (wr x s₂ (by simp) (by simp))) (Ne.symm (wr y s₂ (by simp) (by simp))) (Ne.symm (wr z s₂ (by simp) (by simp))) (Ne.symm hr0_r14) (Ne.symm hr1_r14) (Ne.symm hr2_r14) (hρ s₂ (by simp)))))
    · rw [h]; exact (C4 s₃ (hRlt s₃ (by simp)) (Ne.symm (wr q2 s₃ (by simp) (by simp))) (Ne.symm (wr p3 s₃ (by simp) (by simp))) (Ne.symm (wr q3 s₃ (by simp) (by simp))) (Ne.symm hr6_r15) (Ne.symm hr7_r15) (Ne.symm hr8_r15) (B4 s₃ (hRlt s₃ (by simp)) (Ne.symm (wr p1 s₃ (by simp) (by simp))) (Ne.symm (wr q1 s₃ (by simp) (by simp))) (Ne.symm (wr p2 s₃ (by simp) (by simp))) (Ne.symm hr3_r15) (Ne.symm hr4_r15) (Ne.symm hr5_r15) (A4 s₃ (hRlt s₃ (by simp)) (Ne.symm (wr x s₃ (by simp) (by simp))) (Ne.symm (wr y s₃ (by simp) (by simp))) (Ne.symm (wr z s₃ (by simp) (by simp))) (Ne.symm hr0_r15) (Ne.symm hr1_r15) (Ne.symm hr2_r15) (hρ s₃ (by simp)))))
    · rw [h]; exact (C4 za₁ (hRlt za₁ (by simp)) (Ne.symm (wr q2 za₁ (by simp) (by simp))) (Ne.symm (wr p3 za₁ (by simp) (by simp))) (Ne.symm (wr q3 za₁ (by simp) (by simp))) (Ne.symm hr6_r16) (Ne.symm hr7_r16) (Ne.symm hr8_r16) (B4 za₁ (hRlt za₁ (by simp)) (Ne.symm (wr p1 za₁ (by simp) (by simp))) (Ne.symm (wr q1 za₁ (by simp) (by simp))) (Ne.symm (wr p2 za₁ (by simp) (by simp))) (Ne.symm hr3_r16) (Ne.symm hr4_r16) (Ne.symm hr5_r16) (A4 za₁ (hRlt za₁ (by simp)) (Ne.symm (wr x za₁ (by simp) (by simp))) (Ne.symm (wr y za₁ (by simp) (by simp))) (Ne.symm (wr z za₁ (by simp) (by simp))) (Ne.symm hr0_r16) (Ne.symm hr1_r16) (Ne.symm hr2_r16) (hρ za₁ (by simp)))))
    · rw [h]; exact (C4 za₂ (hRlt za₂ (by simp)) (Ne.symm (wr q2 za₂ (by simp) (by simp))) (Ne.symm (wr p3 za₂ (by simp) (by simp))) (Ne.symm (wr q3 za₂ (by simp) (by simp))) (Ne.symm hr6_r17) (Ne.symm hr7_r17) (Ne.symm hr8_r17) (B4 za₂ (hRlt za₂ (by simp)) (Ne.symm (wr p1 za₂ (by simp) (by simp))) (Ne.symm (wr q1 za₂ (by simp) (by simp))) (Ne.symm (wr p2 za₂ (by simp) (by simp))) (Ne.symm hr3_r17) (Ne.symm hr4_r17) (Ne.symm hr5_r17) (A4 za₂ (hRlt za₂ (by simp)) (Ne.symm (wr x za₂ (by simp) (by simp))) (Ne.symm (wr y za₂ (by simp) (by simp))) (Ne.symm (wr z za₂ (by simp) (by simp))) (Ne.symm hr0_r17) (Ne.symm hr1_r17) (Ne.symm hr2_r17) (hρ za₂ (by simp)))))
    · rw [h]; exact (C4 xa₁ (hRlt xa₁ (by simp)) (Ne.symm (wr q2 xa₁ (by simp) (by simp))) (Ne.symm (wr p3 xa₁ (by simp) (by simp))) (Ne.symm (wr q3 xa₁ (by simp) (by simp))) (Ne.symm hr6_r18) (Ne.symm hr7_r18) (Ne.symm hr8_r18) (B4 xa₁ (hRlt xa₁ (by simp)) (Ne.symm (wr p1 xa₁ (by simp) (by simp))) (Ne.symm (wr q1 xa₁ (by simp) (by simp))) (Ne.symm (wr p2 xa₁ (by simp) (by simp))) (Ne.symm hr3_r18) (Ne.symm hr4_r18) (Ne.symm hr5_r18) (A4 xa₁ (hRlt xa₁ (by simp)) (Ne.symm (wr x xa₁ (by simp) (by simp))) (Ne.symm (wr y xa₁ (by simp) (by simp))) (Ne.symm (wr z xa₁ (by simp) (by simp))) (Ne.symm hr0_r18) (Ne.symm hr1_r18) (Ne.symm hr2_r18) (hρ xa₁ (by simp)))))
    · rw [h]; exact (C4 xa₂ (hRlt xa₂ (by simp)) (Ne.symm (wr q2 xa₂ (by simp) (by simp))) (Ne.symm (wr p3 xa₂ (by simp) (by simp))) (Ne.symm (wr q3 xa₂ (by simp) (by simp))) (Ne.symm hr6_r19) (Ne.symm hr7_r19) (Ne.symm hr8_r19) (B4 xa₂ (hRlt xa₂ (by simp)) (Ne.symm (wr p1 xa₂ (by simp) (by simp))) (Ne.symm (wr q1 xa₂ (by simp) (by simp))) (Ne.symm (wr p2 xa₂ (by simp) (by simp))) (Ne.symm hr3_r19) (Ne.symm hr4_r19) (Ne.symm hr5_r19) (A4 xa₂ (hRlt xa₂ (by simp)) (Ne.symm (wr x xa₂ (by simp) (by simp))) (Ne.symm (wr y xa₂ (by simp) (by simp))) (Ne.symm (wr z xa₂ (by simp) (by simp))) (Ne.symm hr0_r19) (Ne.symm hr1_r19) (Ne.symm hr2_r19) (hρ xa₂ (by simp)))))
    · rw [h]; exact (C4 zb₁ (hRlt zb₁ (by simp)) (Ne.symm (wr q2 zb₁ (by simp) (by simp))) (Ne.symm (wr p3 zb₁ (by simp) (by simp))) (Ne.symm (wr q3 zb₁ (by simp) (by simp))) (Ne.symm hr6_r20) (Ne.symm hr7_r20) (Ne.symm hr8_r20) (B4 zb₁ (hRlt zb₁ (by simp)) (Ne.symm (wr p1 zb₁ (by simp) (by simp))) (Ne.symm (wr q1 zb₁ (by simp) (by simp))) (Ne.symm (wr p2 zb₁ (by simp) (by simp))) (Ne.symm hr3_r20) (Ne.symm hr4_r20) (Ne.symm hr5_r20) (A4 zb₁ (hRlt zb₁ (by simp)) (Ne.symm (wr x zb₁ (by simp) (by simp))) (Ne.symm (wr y zb₁ (by simp) (by simp))) (Ne.symm (wr z zb₁ (by simp) (by simp))) (Ne.symm hr0_r20) (Ne.symm hr1_r20) (Ne.symm hr2_r20) (hρ zb₁ (by simp)))))
    · rw [h]; exact (C4 zb₂ (hRlt zb₂ (by simp)) (Ne.symm (wr q2 zb₂ (by simp) (by simp))) (Ne.symm (wr p3 zb₂ (by simp) (by simp))) (Ne.symm (wr q3 zb₂ (by simp) (by simp))) (Ne.symm hr6_r21) (Ne.symm hr7_r21) (Ne.symm hr8_r21) (B4 zb₂ (hRlt zb₂ (by simp)) (Ne.symm (wr p1 zb₂ (by simp) (by simp))) (Ne.symm (wr q1 zb₂ (by simp) (by simp))) (Ne.symm (wr p2 zb₂ (by simp) (by simp))) (Ne.symm hr3_r21) (Ne.symm hr4_r21) (Ne.symm hr5_r21) (A4 zb₂ (hRlt zb₂ (by simp)) (Ne.symm (wr x zb₂ (by simp) (by simp))) (Ne.symm (wr y zb₂ (by simp) (by simp))) (Ne.symm (wr z zb₂ (by simp) (by simp))) (Ne.symm hr0_r21) (Ne.symm hr1_r21) (Ne.symm hr2_r21) (hρ zb₂ (by simp)))))
    · rw [h]; exact (C4 xb₁ (hRlt xb₁ (by simp)) (Ne.symm (wr q2 xb₁ (by simp) (by simp))) (Ne.symm (wr p3 xb₁ (by simp) (by simp))) (Ne.symm (wr q3 xb₁ (by simp) (by simp))) (Ne.symm hr6_r22) (Ne.symm hr7_r22) (Ne.symm hr8_r22) (B4 xb₁ (hRlt xb₁ (by simp)) (Ne.symm (wr p1 xb₁ (by simp) (by simp))) (Ne.symm (wr q1 xb₁ (by simp) (by simp))) (Ne.symm (wr p2 xb₁ (by simp) (by simp))) (Ne.symm hr3_r22) (Ne.symm hr4_r22) (Ne.symm hr5_r22) (A4 xb₁ (hRlt xb₁ (by simp)) (Ne.symm (wr x xb₁ (by simp) (by simp))) (Ne.symm (wr y xb₁ (by simp) (by simp))) (Ne.symm (wr z xb₁ (by simp) (by simp))) (Ne.symm hr0_r22) (Ne.symm hr1_r22) (Ne.symm hr2_r22) (hρ xb₁ (by simp)))))
    · rw [h]; exact (C4 xb₂ (hRlt xb₂ (by simp)) (Ne.symm (wr q2 xb₂ (by simp) (by simp))) (Ne.symm (wr p3 xb₂ (by simp) (by simp))) (Ne.symm (wr q3 xb₂ (by simp) (by simp))) (Ne.symm hr6_r23) (Ne.symm hr7_r23) (Ne.symm hr8_r23) (B4 xb₂ (hRlt xb₂ (by simp)) (Ne.symm (wr p1 xb₂ (by simp) (by simp))) (Ne.symm (wr q1 xb₂ (by simp) (by simp))) (Ne.symm (wr p2 xb₂ (by simp) (by simp))) (Ne.symm hr3_r23) (Ne.symm hr4_r23) (Ne.symm hr5_r23) (A4 xb₂ (hRlt xb₂ (by simp)) (Ne.symm (wr x xb₂ (by simp) (by simp))) (Ne.symm (wr y xb₂ (by simp) (by simp))) (Ne.symm (wr z xb₂ (by simp) (by simp))) (Ne.symm hr0_r23) (Ne.symm hr1_r23) (Ne.symm hr2_r23) (hρ xb₂ (by simp)))))
    · rw [h]; exact (C4 zc₁ (hRlt zc₁ (by simp)) (Ne.symm (wr q2 zc₁ (by simp) (by simp))) (Ne.symm (wr p3 zc₁ (by simp) (by simp))) (Ne.symm (wr q3 zc₁ (by simp) (by simp))) (Ne.symm hr6_r24) (Ne.symm hr7_r24) (Ne.symm hr8_r24) (B4 zc₁ (hRlt zc₁ (by simp)) (Ne.symm (wr p1 zc₁ (by simp) (by simp))) (Ne.symm (wr q1 zc₁ (by simp) (by simp))) (Ne.symm (wr p2 zc₁ (by simp) (by simp))) (Ne.symm hr3_r24) (Ne.symm hr4_r24) (Ne.symm hr5_r24) (A4 zc₁ (hRlt zc₁ (by simp)) (Ne.symm (wr x zc₁ (by simp) (by simp))) (Ne.symm (wr y zc₁ (by simp) (by simp))) (Ne.symm (wr z zc₁ (by simp) (by simp))) (Ne.symm hr0_r24) (Ne.symm hr1_r24) (Ne.symm hr2_r24) (hρ zc₁ (by simp)))))
    · rw [h]; exact (C4 zc₂ (hRlt zc₂ (by simp)) (Ne.symm (wr q2 zc₂ (by simp) (by simp))) (Ne.symm (wr p3 zc₂ (by simp) (by simp))) (Ne.symm (wr q3 zc₂ (by simp) (by simp))) (Ne.symm hr6_r25) (Ne.symm hr7_r25) (Ne.symm hr8_r25) (B4 zc₂ (hRlt zc₂ (by simp)) (Ne.symm (wr p1 zc₂ (by simp) (by simp))) (Ne.symm (wr q1 zc₂ (by simp) (by simp))) (Ne.symm (wr p2 zc₂ (by simp) (by simp))) (Ne.symm hr3_r25) (Ne.symm hr4_r25) (Ne.symm hr5_r25) (A4 zc₂ (hRlt zc₂ (by simp)) (Ne.symm (wr x zc₂ (by simp) (by simp))) (Ne.symm (wr y zc₂ (by simp) (by simp))) (Ne.symm (wr z zc₂ (by simp) (by simp))) (Ne.symm hr0_r25) (Ne.symm hr1_r25) (Ne.symm hr2_r25) (hρ zc₂ (by simp)))))
    · rw [h]; exact (C4 xc₁ (hRlt xc₁ (by simp)) (Ne.symm (wr q2 xc₁ (by simp) (by simp))) (Ne.symm (wr p3 xc₁ (by simp) (by simp))) (Ne.symm (wr q3 xc₁ (by simp) (by simp))) (Ne.symm hr6_r26) (Ne.symm hr7_r26) (Ne.symm hr8_r26) (B4 xc₁ (hRlt xc₁ (by simp)) (Ne.symm (wr p1 xc₁ (by simp) (by simp))) (Ne.symm (wr q1 xc₁ (by simp) (by simp))) (Ne.symm (wr p2 xc₁ (by simp) (by simp))) (Ne.symm hr3_r26) (Ne.symm hr4_r26) (Ne.symm hr5_r26) (A4 xc₁ (hRlt xc₁ (by simp)) (Ne.symm (wr x xc₁ (by simp) (by simp))) (Ne.symm (wr y xc₁ (by simp) (by simp))) (Ne.symm (wr z xc₁ (by simp) (by simp))) (Ne.symm hr0_r26) (Ne.symm hr1_r26) (Ne.symm hr2_r26) (hρ xc₁ (by simp)))))
    · rw [h]; exact (C4 xc₂ (hRlt xc₂ (by simp)) (Ne.symm (wr q2 xc₂ (by simp) (by simp))) (Ne.symm (wr p3 xc₂ (by simp) (by simp))) (Ne.symm (wr q3 xc₂ (by simp) (by simp))) (Ne.symm hr6_r27) (Ne.symm hr7_r27) (Ne.symm hr8_r27) (B4 xc₂ (hRlt xc₂ (by simp)) (Ne.symm (wr p1 xc₂ (by simp) (by simp))) (Ne.symm (wr q1 xc₂ (by simp) (by simp))) (Ne.symm (wr p2 xc₂ (by simp) (by simp))) (Ne.symm hr3_r27) (Ne.symm hr4_r27) (Ne.symm hr5_r27) (A4 xc₂ (hRlt xc₂ (by simp)) (Ne.symm (wr x xc₂ (by simp) (by simp))) (Ne.symm (wr y xc₂ (by simp) (by simp))) (Ne.symm (wr z xc₂ (by simp) (by simp))) (Ne.symm hr0_r27) (Ne.symm hr1_r27) (Ne.symm hr2_r27) (hρ xc₂ (by simp)))))
  -- CCZ on the data commutes with everything else
  have Wccz : Within [(a : Nat), b, c] (cczP a b c) :=
    Within.diag3' (Within.pad (by simp) _) (Within.pad (by simp) _) (Within.pad (by simp) _) _
  have nabc : ∀ w, w ∉ [(a : Nat), b, c, x, y, z, p1, q1, p2, q2, p3, q3] → w ∉ [(a : Nat), b, c] := by
    intro w hw h; apply hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h <;> simp [h]
  have hcl : c_eval (autoCleanCom rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) (conjBy (cczP a b c) ρ) =
      conjBy (cczP a b c) ρ :=
    autoClean_id rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ (fun r hr ↦ suppAt_conjBy _
      ((Wccz r (nabc r (hRD r ((show ∀ w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈], w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr)))).proj false) (hρ r ((show ∀ w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈], w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr)))
  have hrc : ∀ r ∈ [m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], CommutesAt (cczP a b c) r :=
    fun r hr ↦ Wccz r (nabc r (hRD r ((show ∀ w ∈ [m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr)))
  have hxc : ∀ w ∈ [(x : Nat), (y : Nat), (z : Nat), rx, ry, rz, (p1 : Nat), (q1 : Nat), (p2 : Nat), r₃, r₄, r₅, (q2 : Nat), (p3 : Nat), (q3 : Nat), r₆, r₇, r₈], CommutesAt (cczP a b c) w := by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w3)), (nx (Ne.symm hw1_w3)), (nx (Ne.symm hw2_w3))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w4)), (nx (Ne.symm hw1_w4)), (nx (Ne.symm hw2_w4))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w5)), (nx (Ne.symm hw1_w5)), (nx (Ne.symm hw2_w5))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm (wr a rx (by simp) (by simp))), (Ne.symm (wr b rx (by simp) (by simp))), (Ne.symm (wr c rx (by simp) (by simp)))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm (wr a ry (by simp) (by simp))), (Ne.symm (wr b ry (by simp) (by simp))), (Ne.symm (wr c ry (by simp) (by simp)))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm (wr a rz (by simp) (by simp))), (Ne.symm (wr b rz (by simp) (by simp))), (Ne.symm (wr c rz (by simp) (by simp)))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w6)), (nx (Ne.symm hw1_w6)), (nx (Ne.symm hw2_w6))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w7)), (nx (Ne.symm hw1_w7)), (nx (Ne.symm hw2_w7))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w8)), (nx (Ne.symm hw1_w8)), (nx (Ne.symm hw2_w8))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm (wr a r₃ (by simp) (by simp))), (Ne.symm (wr b r₃ (by simp) (by simp))), (Ne.symm (wr c r₃ (by simp) (by simp)))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm (wr a r₄ (by simp) (by simp))), (Ne.symm (wr b r₄ (by simp) (by simp))), (Ne.symm (wr c r₄ (by simp) (by simp)))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm (wr a r₅ (by simp) (by simp))), (Ne.symm (wr b r₅ (by simp) (by simp))), (Ne.symm (wr c r₅ (by simp) (by simp)))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w9)), (nx (Ne.symm hw1_w9)), (nx (Ne.symm hw2_w9))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w10)), (nx (Ne.symm hw1_w10)), (nx (Ne.symm hw2_w10))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w11)), (nx (Ne.symm hw1_w11)), (nx (Ne.symm hw2_w11))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm (wr a r₆ (by simp) (by simp))), (Ne.symm (wr b r₆ (by simp) (by simp))), (Ne.symm (wr c r₆ (by simp) (by simp)))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm (wr a r₇ (by simp) (by simp))), (Ne.symm (wr b r₇ (by simp) (by simp))), (Ne.symm (wr c r₇ (by simp) (by simp)))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(Ne.symm (wr a r₈ (by simp) (by simp))), (Ne.symm (wr b r₈ (by simp) (by simp))), (Ne.symm (wr c r₈ (by simp) (by simp)))⟩)
  have hsc : ∀ q : Fin dim, q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → CommutesAt (cczP a b c) q := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h | h
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w3)), (nx (Ne.symm hw1_w3)), (nx (Ne.symm hw2_w3))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w4)), (nx (Ne.symm hw1_w4)), (nx (Ne.symm hw2_w4))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w5)), (nx (Ne.symm hw1_w5)), (nx (Ne.symm hw2_w5))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w6)), (nx (Ne.symm hw1_w6)), (nx (Ne.symm hw2_w6))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w7)), (nx (Ne.symm hw1_w7)), (nx (Ne.symm hw2_w7))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w8)), (nx (Ne.symm hw1_w8)), (nx (Ne.symm hw2_w8))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w9)), (nx (Ne.symm hw1_w9)), (nx (Ne.symm hw2_w9))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w10)), (nx (Ne.symm hw1_w10)), (nx (Ne.symm hw2_w10))⟩)
    · rw [h]; exact Wccz _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(nx (Ne.symm hw0_w11)), (nx (Ne.symm hw1_w11)), (nx (Ne.symm hw2_w11))⟩)
  have hR19 : [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂].Nodup := by
    have := (List.drop_sublist 9 _).nodup hR; exact this
  -- the run
  unfold autoCom
  rw [c_eval_useq_rw]
  generalize hτ : c_eval (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) ρ = τ at hτS hτR
  rw [auto_body a b c x y z p1 q1 p2 q2 p3 q3 M m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ Fa Fb Fc hD hR19
    (fun r hr ↦ hRlt r ((show ∀ w ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr))
    (fun r hr ↦ hRD r ((show ∀ w ∈ [M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂], w ∈ [rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈, M, m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂] from by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) r hr))
    hFa hFb hFc hFfresh τ hτS hτR]
  unfold autoJunk
  rw [hcl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [autoKI, autoK_eq hD, conjBy_smul, commute_autoAnc x y z p1 q1 p2 q2 p3 q3 hsc, conjBy_mul,
    allRecs_conj hrc, ← hτ, autoReset_conj x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ hxc]

end FormalRV.QParamPPM.CczTeleport
