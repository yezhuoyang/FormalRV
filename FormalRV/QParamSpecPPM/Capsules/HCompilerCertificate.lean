import FormalRV.QParamSpecPPM.Capsules.HCompilation
import FormalRV.QParamSpecPPM.Certificates.PendingCertificate

/-!
# A closed production H certificate assembled from the existing quarter leaves

Both composition boundaries use exact-zero rules. Resource separation supplies their
cleanliness and commutation premises; no enclosing H lowering relation is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace FormalRV.QParamSpecPPM.HCompilerCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.QParamPPM
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.PauliAlgebra
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.BuiltinRotationCapsules
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation
open FormalRV.QParamSpecPPM.HCompilation

theorem xz_blocked (q : GExpr) :
    commutesDExact [] [⟨q, .x, .q⟩] [⟨q, .z, .q⟩] = false := by
  simp [commutesDExact, commutesD?, factorAntiD?, sameWireD?]

theorem zx_blocked (q : GExpr) :
    commutesDExact [] [⟨q, .z, .q⟩] [⟨q, .x, .q⟩] = false := by
  simp [commutesDExact, commutesD?, factorAntiD?, sameWireD?]

theorem merge_h (q : GExpr) : RotMerge.mergeCliffords [] (hRotsSym q) = hRotsSym q := by
  simp [RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth, RotMerge.mergeRotsAux,
    RotMerge.mergeableAt, RotMerge.findPartner, hRotsSym, closedE, nexpr_eval,
    xz_blocked, zx_blocked]

def HAxis (q : GExpr) (P : List PFactorS) : Prop :=
  P = [⟨q, .z, .q⟩] ∨ P = [⟨q, .x, .q⟩]

theorem axes_commute (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat) (q : GExpr) :
    RotMergeSoundness.AxesCommute [] (HAxis q) dim env aenv off := by
  intro r s hr hs hc
  rcases hr with hr | hr <;> rcases hs with hs | hs
  · have he : r.axis = s.axis := hr.trans hs.symm
    simp only [RotSym.eval, he]
  · simp only [hr, hs, zx_blocked, Bool.false_eq_true] at hc
  · simp only [hr, hs, xz_blocked, Bool.false_eq_true] at hc
  · have he : r.axis = s.axis := hr.trans hs.symm
    simp only [RotSym.eval, he]

/-- A local exact quarter preserves every later pool disjoint from its own resources and Q.
The syndrome wire may belong to both clean pools. -/
theorem quarter_preserves {dim Q A M rr r0 r1 : Nat} {Cp : BaseCom dim}
    {U : BaseUCom dim} (h : EncapsulatesGateOn [M, rr, r0, r1] Cp U
      (qrJunk dim A rr r0 r1)) (hU : OnWire Q U) (hr0 : r0 < dim)
    (W : List Nat)
    (hw : ∀ w ∈ W, w < dim ∧ w ≠ A ∧ w ≠ rr ∧ w ≠ r0 ∧ w ≠ r1)
    (hq : ∀ w ∈ W, Q ≠ w) (ρ : DensityMat dim)
    (hρ : CleanOn dim [M, rr, r0, r1] ρ) (hW : CleanOn dim W ρ) :
    CleanOn dim W (c_eval Cp ρ) := by
  rw [h ρ hρ]
  obtain ⟨N, hN⟩ := hU
  apply qrJunk_keeps_clean hr0 hw
  change CleanOn dim W (conjBy (uc_eval U) ρ)
  rw [hN]
  exact cleanOn_conjBy_pad N hq hW

theorem z_commutes (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (q : GExpr) (A rr r0 r1 : Nat)
    (hQ : off + q.eval env aenv < dim)
    (hA : off + q.eval env aenv ≠ A) (hr : off + q.eval env aenv ≠ rr)
    (h0 : off + q.eval env aenv ≠ r0) (h1 : off + q.eval env aenv ≠ r1) :
    ∀ ρ, idealRotations dim env aenv off [⟨false, .lit 2, [⟨q, .z, .q⟩]⟩]
      (qrJunk dim A rr r0 r1 ρ) = qrJunk dim A rr r0 r1
        (idealRotations dim env aenv off [⟨false, .lit 2, [⟨q, .z, .q⟩]⟩] ρ) := by
  intro ρ
  rw [ideal_z dim env aenv off q (.lit 2) false hQ,
    ideal_z dim env aenv off q (.lit 2) false hQ]
  exact qrJunk_commutes_onWire hQ hA hr h0 h1 (onWire_Rz dim _ _) ρ

theorem x_commutes (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (q : GExpr) (A rr r0 r1 : Nat)
    (hQ : off + q.eval env aenv < dim)
    (hA : off + q.eval env aenv ≠ A) (hr : off + q.eval env aenv ≠ rr)
    (h0 : off + q.eval env aenv ≠ r0) (h1 : off + q.eval env aenv ≠ r1) :
    ∀ ρ, idealRotations dim env aenv off [⟨false, .lit 2, [⟨q, .x, .q⟩]⟩]
      (qrJunk dim A rr r0 r1 ρ) = qrJunk dim A rr r0 r1
        (idealRotations dim env aenv off [⟨false, .lit 2, [⟨q, .x, .q⟩]⟩] ρ) := by
  intro ρ
  rw [XRotationCapsules.ideal_quarter_x dim env aenv off q hQ,
    XRotationCapsules.ideal_quarter_x dim env aenv off q hQ]
  exact qrJunk_commutes_onWire hQ hA hr h0 h1
    (onWire_seq (onWire_H dim _)
      (onWire_seq (onWire_Rz dim _ _) (onWire_H dim _))) ρ

theorem h_wire_facts (dim Q M A₁ rr₁ r0₁ r1₁ A₂ rr₂ r0₂ r1₂ A₃ rr₃ r0₃ r1₃ : Nat)
    (hlt : ∀ w ∈ [Q, M, A₁, rr₁, r0₁, r1₁,
      A₂, rr₂, r0₂, r1₂, A₃, rr₃, r0₃, r1₃], w < dim)
    (hnd : [Q, M, A₁, rr₁, r0₁, r1₁,
      A₂, rr₂, r0₂, r1₂, A₃, rr₃, r0₃, r1₃].Nodup) :
    QuarterWires dim Q A₁ M rr₁ r0₁ r1₁ ∧
    QuarterWires dim Q A₂ M rr₂ r0₂ r1₂ ∧
    QuarterWires dim Q A₃ M rr₃ r0₃ r1₃ ∧
    (∀ w ∈ [M, rr₂, r0₂, r1₂],
      (w < dim ∧ w ≠ A₁ ∧ w ≠ rr₁ ∧ w ≠ r0₁ ∧ w ≠ r1₁) ∧ Q ≠ w) ∧
    (∀ w ∈ [M, rr₃, r0₃, r1₃],
      (w < dim ∧ w ≠ A₁ ∧ w ≠ rr₁ ∧ w ≠ r0₁ ∧ w ≠ r1₁) ∧ Q ≠ w) ∧
    (∀ w ∈ [M, rr₃, r0₃, r1₃],
      (w < dim ∧ w ≠ A₂ ∧ w ≠ rr₂ ∧ w ≠ r0₂ ∧ w ≠ r1₂) ∧ Q ≠ w) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
             forall_eq] at hlt
  obtain ⟨hQ, hM, hA1, hrr1, hr01, hr11, hA2, hrr2, hr02, hr12, hA3, hrr3, hr03, hr13⟩ := hlt
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
             not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hQM, hQA1, hQrr1, hQr01, hQr11, hQA2, hQrr2, hQr02, hQr12, hQA3, hQrr3, hQr03, hQr13⟩,
          ⟨hMA1, hMrr1, hMr01, hMr11, hMA2, hMrr2, hMr02, hMr12, hMA3, hMrr3, hMr03, hMr13⟩,
          ⟨hA1rr1, hA1r01, hA1r11, hA1A2, hA1rr2, hA1r02, hA1r12, hA1A3, hA1rr3, hA1r03, hA1r13⟩,
          ⟨hrr1r01, hrr1r11, hrr1A2, hrr1rr2, hrr1r02, hrr1r12, hrr1A3, hrr1rr3, hrr1r03, hrr1r13⟩,
          ⟨hr01r11, hr01A2, hr01rr2, hr01r02, hr01r12, hr01A3, hr01rr3, hr01r03, hr01r13⟩,
          ⟨hr11A2, hr11rr2, hr11r02, hr11r12, hr11A3, hr11rr3, hr11r03, hr11r13⟩,
          ⟨hA2rr2, hA2r02, hA2r12, hA2A3, hA2rr3, hA2r03, hA2r13⟩,
          ⟨hrr2r02, hrr2r12, hrr2A3, hrr2rr3, hrr2r03, hrr2r13⟩,
          ⟨hr02r12, hr02A3, hr02rr3, hr02r03, hr02r13⟩,
          ⟨hr12A3, hr12rr3, hr12r03, hr12r13⟩,
          ⟨hA3rr3, hA3r03, hA3r13⟩,
          ⟨hrr3r03, hrr3r13⟩,
          hr03r13⟩ := hnd
  refine ⟨⟨hQ, hA1, hM, hrr1, hr01, hr11, hQA1, hQM, hQrr1, hQr01, hQr11,
      Ne.symm hMA1, hA1rr1, hA1r01, hA1r11, hMrr1, hMr01, hMr11,
      hrr1r01, hrr1r11, hr01r11⟩,
    ⟨hQ, hA2, hM, hrr2, hr02, hr12, hQA2, hQM, hQrr2, hQr02, hQr12,
      Ne.symm hMA2, hA2rr2, hA2r02, hA2r12, hMrr2, hMr02, hMr12,
      hrr2r02, hrr2r12, hr02r12⟩,
    ⟨hQ, hA3, hM, hrr3, hr03, hr13, hQA3, hQM, hQrr3, hQr03, hQr13,
      Ne.symm hMA3, hA3rr3, hA3r03, hA3r13, hMrr3, hMr03, hMr13,
      hrr3r03, hrr3r13, hr03r13⟩, ?_, ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨⟨hM, hMA1, hMrr1, hMr01, hMr11⟩, hQM⟩
    · exact ⟨⟨hrr2, Ne.symm hA1rr2, Ne.symm hrr1rr2, Ne.symm hr01rr2,
        Ne.symm hr11rr2⟩, hQrr2⟩
    · exact ⟨⟨hr02, Ne.symm hA1r02, Ne.symm hrr1r02, Ne.symm hr01r02,
        Ne.symm hr11r02⟩, hQr02⟩
    · exact ⟨⟨hr12, Ne.symm hA1r12, Ne.symm hrr1r12, Ne.symm hr01r12,
        Ne.symm hr11r12⟩, hQr12⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨⟨hM, hMA1, hMrr1, hMr01, hMr11⟩, hQM⟩
    · exact ⟨⟨hrr3, Ne.symm hA1rr3, Ne.symm hrr1rr3, Ne.symm hr01rr3,
        Ne.symm hr11rr3⟩, hQrr3⟩
    · exact ⟨⟨hr03, Ne.symm hA1r03, Ne.symm hrr1r03, Ne.symm hr01r03,
        Ne.symm hr11r03⟩, hQr03⟩
    · exact ⟨⟨hr13, Ne.symm hA1r13, Ne.symm hrr1r13, Ne.symm hr01r13,
        Ne.symm hr11r13⟩, hQr13⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨⟨hM, hMA2, hMrr2, hMr02, hMr12⟩, hQM⟩
    · exact ⟨⟨hrr3, Ne.symm hA2rr3, Ne.symm hrr2rr3, Ne.symm hr02rr3,
        Ne.symm hr12rr3⟩, hQrr3⟩
    · exact ⟨⟨hr03, Ne.symm hA2r03, Ne.symm hrr2r03, Ne.symm hr02r03,
        Ne.symm hr12r03⟩, hQr03⟩
    · exact ⟨⟨hr13, Ne.symm hA2r13, Ne.symm hrr2r13, Ne.symm hr02r13,
        Ne.symm hr12r13⟩, hQr13⟩

#verify_clean FormalRV.QParamSpecPPM.HCompilerCertificate.h_wire_facts

theorem seq_assoc_eval {dim : Nat} (A B C : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.useq A (Com.useq B C)) ρ = c_eval (Com.useq (Com.useq A B) C) ρ := by
  rw [c_eval_useq_rw, c_eval_useq_rw, c_eval_useq_rw, c_eval_useq_rw]

theorem regroup_three {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {off : Nat}
    {rs : List RotSym} {W : List Nat} {A B C : BaseCom dim}
    {J₁ J₂ J₃ : DensityMat dim → DensityMat dim} {ε : ℝ}
    (h : FlushCertificate.Certificate dim env aenv off rs W
      (Com.useq (Com.useq A B) C) (J₃ ∘ (J₂ ∘ J₁)) ε) :
    FlushCertificate.Certificate dim env aenv off rs W
      (Com.useq A (Com.useq B C)) ((J₃ ∘ J₂) ∘ J₁) ε := by
  exact h.congr (Cq := Com.useq A (Com.useq B C)) (seq_assoc_eval A B C)

theorem h_capsule (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat) (q : GExpr)
    (M A₁ rr₁ r0₁ r1₁ A₂ rr₂ r0₂ r1₂ A₃ rr₃ r0₃ r1₃ : Nat)
    (hlt : ∀ w ∈ [off + q.eval env aenv, M, A₁, rr₁, r0₁, r1₁,
      A₂, rr₂, r0₂, r1₂, A₃, rr₃, r0₃, r1₃], w < dim)
    (hnd : [off + q.eval env aenv, M, A₁, rr₁, r0₁, r1₁,
      A₂, rr₂, r0₂, r1₂, A₃, rr₃, r0₃, r1₃].Nodup) :
    FlushCertificate.Certificate dim env aenv off (hRotsSym q)
      [M, rr₁, r0₁, r1₁, rr₂, r0₂, r1₂, rr₃, r0₃, r1₃]
      (hCellComC dim (off + q.eval env aenv) M A₁ rr₁ r0₁ r1₁
        A₂ rr₂ r0₂ r1₂ A₃ rr₃ r0₃ r1₃)
      (hCellJunk dim A₁ rr₁ r0₁ r1₁ A₂ rr₂ r0₂ r1₂ A₃ rr₃ r0₃ r1₃) 0 := by
  obtain ⟨w₁, w₂, w₃, hw₁₂, hw₁₃, hw₂₃⟩ :=
    h_wire_facts dim (off + q.eval env aenv) M A₁ rr₁ r0₁ r1₁
      A₂ rr₂ r0₂ r1₂ A₃ rr₃ r0₃ r1₃ hlt hnd
  have z₁ := quarter_z dim env aenv off q A₁ M rr₁ r0₁ r1₁ w₁
  have x₂ := XRotationCapsules.quarter_x dim env aenv off q A₂ M rr₂ r0₂ r1₂ w₂
  have z₃ := quarter_z dim env aenv off q A₃ M rr₃ r0₃ r1₃ w₃
  have e₁ := quarterRotZ_encapsulates dim (off + q.eval env aenv) A₁ M rr₁ r0₁ r1₁
    w₁.q_lt w₁.a_lt w₁.m_lt w₁.rr_lt w₁.r0_lt w₁.r1_lt
    w₁.qa w₁.qm w₁.qrr w₁.qr0 w₁.qr1 w₁.am w₁.arr w₁.ar0 w₁.ar1
    w₁.mrr w₁.mr0 w₁.mr1 w₁.rr0 w₁.rr1 w₁.r01
  have e₂ := quarterRotX_encapsulates dim (off + q.eval env aenv) A₂ M rr₂ r0₂ r1₂
    w₂.q_lt w₂.a_lt w₂.m_lt w₂.rr_lt w₂.r0_lt w₂.r1_lt
    w₂.qa w₂.qm w₂.qrr w₂.qr0 w₂.qr1 w₂.am w₂.arr w₂.ar0 w₂.ar1
    w₂.mrr w₂.mr0 w₂.mr1 w₂.rr0 w₂.rr1 w₂.r01
  have p₁₂ := quarter_preserves (dim := dim) (Q := off + q.eval env aenv)
    (A := A₁) (M := M) (rr := rr₁) (r0 := r0₁) (r1 := r1₁)
    (Cp := quarterRotZComC dim (off + q.eval env aenv) A₁ M rr₁ r0₁ r1₁)
    (U := BaseUCom.Rz (Real.pi / 2) (off + q.eval env aenv))
    e₁ (onWire_Rz dim _ _) w₁.r0_lt [M, rr₂, r0₂, r1₂]
    (fun w hw ↦ (hw₁₂ w hw).1) (fun w hw ↦ (hw₁₂ w hw).2)
  have p₁₃ := quarter_preserves (dim := dim) (Q := off + q.eval env aenv)
    (A := A₁) (M := M) (rr := rr₁) (r0 := r0₁) (r1 := r1₁)
    (Cp := quarterRotZComC dim (off + q.eval env aenv) A₁ M rr₁ r0₁ r1₁)
    (U := BaseUCom.Rz (Real.pi / 2) (off + q.eval env aenv))
    e₁ (onWire_Rz dim _ _) w₁.r0_lt [M, rr₃, r0₃, r1₃]
    (fun w hw ↦ (hw₁₃ w hw).1) (fun w hw ↦ (hw₁₃ w hw).2)
  have p₂₃ := quarter_preserves (dim := dim) (Q := off + q.eval env aenv)
    (A := A₂) (M := M) (rr := rr₂) (r0 := r0₂) (r1 := r1₂)
    (Cp := quarterRotXComC dim (off + q.eval env aenv) A₂ M rr₂ r0₂ r1₂)
    (U := UCom.seq (BaseUCom.H (off + q.eval env aenv))
      (UCom.seq (BaseUCom.Rz (Real.pi / 2) (off + q.eval env aenv))
        (BaseUCom.H (off + q.eval env aenv)))) e₂
    (onWire_seq (onWire_H dim _)
      (onWire_seq (onWire_Rz dim _ _) (onWire_H dim _))) w₂.r0_lt [M, rr₃, r0₃, r1₃]
    (fun w hw ↦ (hw₂₃ w hw).1) (fun w hw ↦ (hw₂₃ w hw).2)
  have sub₁ : ∀ ρ, CleanOn dim [M, rr₁, r0₁, r1₁, rr₂, r0₂, r1₂, rr₃, r0₃, r1₃] ρ →
      CleanOn dim [M, rr₁, r0₁, r1₁] ρ := by
    intro ρ hρ
    apply cleanOn_mono ?_ hρ
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp
  have sub₂ : ∀ ρ, CleanOn dim [M, rr₁, r0₁, r1₁, rr₂, r0₂, r1₂, rr₃, r0₃, r1₃] ρ →
      CleanOn dim [M, rr₂, r0₂, r1₂] ρ := by
    intro ρ hρ
    apply cleanOn_mono ?_ hρ
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp
  have sub₃ : ∀ ρ, CleanOn dim [M, rr₁, r0₁, r1₁, rr₂, r0₂, r1₂, rr₃, r0₃, r1₃] ρ →
      CleanOn dim [M, rr₃, r0₃, r1₃] ρ := by
    intro ρ hρ
    apply cleanOn_mono ?_ hρ
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp
  have zx := FlushCertificate.Certificate.snoc_exact
    (W := [M, rr₁, r0₁, r1₁, rr₂, r0₂, r1₂, rr₃, r0₃, r1₃]) _ z₁ x₂
    (x_commutes dim env aenv off q A₁ rr₁ r0₁ r1₁ w₁.q_lt w₁.qa w₁.qrr w₁.qr0 w₁.qr1)
    sub₁ (fun ρ hρ ↦ p₁₂ ρ (sub₁ ρ hρ) (sub₂ ρ hρ))
  have zc₁ := z_commutes dim env aenv off q A₁ rr₁ r0₁ r1₁
    w₁.q_lt w₁.qa w₁.qrr w₁.qr0 w₁.qr1
  have zc₂ := z_commutes dim env aenv off q A₂ rr₂ r0₂ r1₂
    w₂.q_lt w₂.qa w₂.qrr w₂.qr0 w₂.qr1
  have zxz := FlushCertificate.Certificate.snoc_exact
    (W := [M, rr₁, r0₁, r1₁, rr₂, r0₂, r1₂, rr₃, r0₃, r1₃]) _ zx z₃
    (fun ρ ↦ by simp only [Function.comp_apply, zc₂, zc₁])
    (fun _ h ↦ h)
    (fun ρ hρ ↦ by
      rw [c_eval_useq_rw]
      exact p₂₃ _ (p₁₂ ρ (sub₁ ρ hρ) (sub₂ ρ hρ))
        (p₁₃ ρ (sub₁ ρ hρ) (sub₃ ρ hρ)))
  exact regroup_three
    (A := quarterRotZComC dim (off + q.eval env aenv) A₁ M rr₁ r0₁ r1₁)
    (B := quarterRotXComC dim (off + q.eval env aenv) A₂ M rr₂ r0₂ r1₂)
    (C := quarterRotZComC dim (off + q.eval env aenv) A₃ M rr₃ r0₃ r1₃)
    (J₁ := qrJunk dim A₁ rr₁ r0₁ r1₁) (J₂ := qrJunk dim A₂ rr₂ r0₂ r1₂)
    (J₃ := qrJunk dim A₃ rr₃ r0₃ r1₃) zxz

theorem closed (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (site q : GExpr)
    (hlt : ∀ w ∈ wires cfg st env aenv site q, w < dim)
    (hnd : (wires cfg st env aenv site q).Nodup) :
    PendingCertificate.Certificate dim aenv (.closed site ⟨hRotsSym q, [], site⟩)
      env (cfg.dataOff.eval env aenv) (.H q) (axisBlock site q) (clean cfg st env aenv)
      (command cfg st env aenv dim site q)
      (Com.embedU (BaseUCom.H (cfg.dataOff.eval env aenv + q.eval env aenv)))
      (junk cfg st env aenv dim site) 0 := by
  have hq := hlt (cfg.dataOff.eval env aenv + q.eval env aenv) List.mem_cons_self
  have hs : RunDictionary.Certificate dim env aenv (cfg.dataOff.eval env aenv) (.H q)
      (hRotsSym q) []
      (Com.embedU (BaseUCom.H (cfg.dataOff.eval env aenv + q.eval env aenv))) :=
    .leaf _ _ _ rfl rfl (GateDictionary.ideal_h dim env aenv _ q hq)
  have hf : PendingCertificate.Flush dim env aenv (cfg.dataOff.eval env aenv)
      ⟨hRotsSym q, [], site⟩ (clean cfg st env aenv)
      (command cfg st env aenv dim site q) (junk cfg st env aenv dim site) 0 := by
    refine ⟨HAxis q, ?_, ?_, axes_commute dim env aenv _ q⟩
    · change FlushCertificate.Certificate dim env aenv _
        (RotMerge.mergeCliffords [] (hRotsSym q)) _ _ _ 0
      rw [merge_h]
      exact h_capsule dim env aenv (cfg.dataOff.eval env aenv) q (cfg.measAnc.eval env aenv)
        (ancilla cfg env aenv site 0) (record cfg st env aenv 0)
        (record cfg st env aenv 1) (record cfg st env aenv 2)
        (ancilla cfg env aenv site 1) (record cfg st env aenv 3)
        (record cfg st env aenv 4) (record cfg st env aenv 5)
        (ancilla cfg env aenv site 2) (record cfg st env aenv 6)
        (record cfg st env aenv 7) (record cfg st env aenv 8) hlt hnd
    · intro r hr
      simp only [hRotsSym, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  simpa only [PendingRun.flush, PendingRun.flushAt, merge_h, axisBlock] using
    PendingCertificate.Certificate.run_close hs hf

theorem source_compile (q : GExpr) :
    Circ.toQParamPPMAST (.H q) = some (axisBlock (.lit 0) q) := by
  simp only [Circ.toQParamPPMAST, Circ.toPPMPending, PendingRun.push, PendingRun.empty,
    PendingRun.emptyAt, List.nil_append, Circ.runDistinct, Option.map_some,
    QParamPPMAST.appS, PendingRun.flush, PendingRun.flushAt, merge_h, axisBlock]

/-- One source gate, its actual compiler result, and its actual allocation share the locally
assembled certificate. Every software correction is applied before this boundary. -/
theorem compiled (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (q : GExpr)
    (hlt : ∀ w ∈ wires cfg st env aenv (.lit 0) q, w < dim)
    (hnd : (wires cfg st env aenv (.lit 0) q).Nodup) :
    Circ.toQParamPPMAST (.H q) = some (axisBlock (.lit 0) q) ∧
    AllocatedAs cfg st (after cfg st) aenv dim env (axisBlock (.lit 0) q)
      (command cfg st env aenv dim (.lit 0) q) ∧
    PendingCertificate.Certificate dim aenv (.closed (.lit 0) ⟨hRotsSym q, [], .lit 0⟩)
      env (cfg.dataOff.eval env aenv) (.H q) (axisBlock (.lit 0) q) (clean cfg st env aenv)
      (command cfg st env aenv dim (.lit 0) q)
      (Com.embedU (BaseUCom.H (cfg.dataOff.eval env aenv + q.eval env aenv)))
      (junk cfg st env aenv dim (.lit 0)) 0 :=
  ⟨source_compile q, allocated cfg st env aenv dim (.lit 0) q,
    closed cfg st env aenv dim (.lit 0) q hlt hnd⟩

/-- A concrete admitted placement witnesses that the physical and certificate contracts can
be met: one data wire, one syndrome wire, three injection ancillas, and nine fresh records. -/
theorem nonvacuous :
    PendingCertificate.Certificate 14 [] (.closed (.lit 0) ⟨hRotsSym (.lit 0), [], .lit 0⟩)
      [] 0 (.H (.lit 0)) (axisBlock (.lit 0) (.lit 0))
      (clean ⟨.lit 2, .lit 5, .lit 1, .lit 0⟩ ⟨.lit 0, []⟩ [] [])
      (command ⟨.lit 2, .lit 5, .lit 1, .lit 0⟩ ⟨.lit 0, []⟩ [] [] 14 (.lit 0) (.lit 0))
      (Com.embedU (BaseUCom.H 0))
      (junk ⟨.lit 2, .lit 5, .lit 1, .lit 0⟩ ⟨.lit 0, []⟩ [] [] 14 (.lit 0)) 0 := by
  apply closed ⟨.lit 2, .lit 5, .lit 1, .lit 0⟩ ⟨.lit 0, []⟩ [] [] 14 (.lit 0) (.lit 0)
  · norm_num [wires, ancilla, record, nexpr_eval]
  · decide

end FormalRV.QParamSpecPPM.HCompilerCertificate

#verify_clean FormalRV.QParamSpecPPM.HCompilerCertificate.merge_h
#verify_clean FormalRV.QParamSpecPPM.HCompilerCertificate.axes_commute
#verify_clean FormalRV.QParamSpecPPM.HCompilerCertificate.quarter_preserves
#verify_clean FormalRV.QParamSpecPPM.HCompilerCertificate.h_capsule
#verify_clean FormalRV.QParamSpecPPM.HCompilerCertificate.closed
#verify_clean FormalRV.QParamSpecPPM.HCompilerCertificate.compiled
#verify_clean FormalRV.QParamSpecPPM.HCompilerCertificate.nonvacuous
