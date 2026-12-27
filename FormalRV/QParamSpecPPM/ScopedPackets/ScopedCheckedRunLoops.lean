import FormalRV.QParamSpecPPM.ScopedPackets.ScopedCheckedRunBackward
import FormalRV.QParamSpecPPM.AllocatorTransport.AllocatedNormalization

/-!
# Descending-loop producer for admitted coherent bodies

This module is a mechanical descending-loop producer for arbitrary admitted coherent bodies. One symbolic
family of syntax checks and scalar bounds (`BodySyntax`, `Bounds`) supplies every child packet, and the
actual allocator body pin is constructed even when the loop has zero iterations
(`BodySyntax.allocated`). `forRangeDown` is the main result: source execution, resource preservation,
applied frames and the parent error recurrence are its outputs, with `ideal`, `physical`, `resourceMap`
and `resourceAmp` naming the loop's parts.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedCheckedRunLoops

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParam
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.ScopedCheckedRun
open FormalRV.QParamSpecPPM.ScopedRunIntervals
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.ApproximateRegionComposition

def inside (st : Cursor) (v : String) (hi : GExpr) (p : QParamPPMAST) : Cursor :=
  ⟨.add st.base (.mul (.var v) (recordPitch v hi (mWidth p))), st.cmap⟩

def finish (st : Cursor) (v : String) (hi : GExpr) (p : QParamPPMAST) : Cursor :=
  ⟨.add st.base (.mul hi (recordPitch v hi (mWidth p))), st.cmap⟩

/-- Both permitted syntax forms are computed from the same scoped run. A printed body
may flatten its sequence association; it cannot replace an instruction. -/
inductive BodySyntax (raw : QParamPPMAST) : QParamPPMAST → Prop where
  | original : BodySyntax raw raw
  | normalized (h : AllocatedNormalization.runFragment raw = true) :
      BodySyntax raw (DJTransport.normApp raw)

theorem BodySyntax.allocated {raw p : QParamPPMAST} (h : BodySyntax raw p)
    {cfg : Placement} {before after : Cursor} {ae : ArrEnv} {env : VarEnv} {dim : Nat}
    {C : BaseCom dim} (ha : AllocatedAs cfg before after ae dim env raw C) :
    AllocatedAs cfg before after ae dim env p C := by
  cases h with
  | original => exact ha
  | normalized hp => exact AllocatedNormalization.normApp hp ha

/-- This names the existing source interpreter's result, with no alternate source semantics.
Successful interpretation is proved before the default can enter any client theorem. -/
noncomputable def ideal (gs : GadgetEnv) (sf : Nat) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (off : Nat) (body : Circ) : BaseCom dim :=
  ((elabAt gs ae sf env body).toBaseCom ae dim env off).getD Com.cskip

/-- All fields are executable checks or scalar arithmetic, quantified over runtime ordinals.
The record floor is separate from the current loop's first record, allowing nested scopes. -/
structure Bounds (cfg : Placement) (st : Cursor) (ae : ArrEnv) (env : VarEnv)
    (dim off D R M r pitch : Nat) (v : String) (hi base : GExpr) (body : Circ)
    (p : QParamPPMAST) : Prop where
  body_shape : BodySyntax (target base body) p
  layout : recordLayoutOK v hi p = true
  backend : ScopedCheckedRunIntervals.backendCheck body = true
  data_floor : D ≤ R
  record_floor : R ≤ r
  end_before_workspace : r + pitch * hi.eval env ae ≤ M
  workspace_bounded : M < dim
  record_width : 3 * preparationCount (merged body) = pitch
  source_check : ∀ k < hi.eval env ae,
    check D ((v, k) :: env) ae off body = true
  data_offset : ∀ k < hi.eval env ae, cfg.dataOff.eval ((v, k) :: env) ae = off
  workspace : ∀ k < hi.eval env ae, cfg.measAnc.eval ((v, k) :: env) ae = M
  ancillas_after_data : ∀ k < hi.eval env ae, D ≤ ancStart cfg ((v, k) :: env) ae base
  ancillas_before_records : ∀ k < hi.eval env ae,
    ancStart cfg ((v, k) :: env) ae base + preparationCount (merged body) ≤ R
  record_start : ∀ k < hi.eval env ae,
    recordStart cfg (inside st v hi p) ((v, k) :: env) ae = r + pitch*k

noncomputable def physical (cfg : Placement) (st : Cursor) (ae : ArrEnv) (env : VarEnv)
    (dim : Nat) (v : String) (hi base : GExpr) (body : Circ) (p : QParamPPMAST) (k : Nat) : BaseCom dim :=
  command cfg (inside st v hi p) ((v, k) :: env) ae dim base body

noncomputable def resourceMap (cfg : Placement) (st : Cursor) (ae : ArrEnv) (env : VarEnv)
    (dim : Nat) (v : String) (hi base : GExpr) (body : Circ) (p : QParamPPMAST) (k : Nat) :
    DensityMat dim → DensityMat dim :=
  junk cfg (inside st v hi p) ((v, k) :: env) ae dim base body

noncomputable def resourceAmp (cfg : Placement) (st : Cursor) (ae : ArrEnv) (env : VarEnv)
    (dim : Nat) (v : String) (hi base : GExpr) (body : Circ) (p : QParamPPMAST) (k : Nat) : ℝ :=
  runFactor cfg (inside st v hi p) ((v, k) :: env) ae dim base body

theorem zero_error (L K : Nat → ℝ) (xs : List Nat) (k : ℝ) :
    errorFoldL (fun _ ↦ 0) L K xs 0 k = 0 := by
  induction xs generalizing k with
  | nil => rfl
  | cons j js ih => simpa only [errorFoldL, mul_zero, zero_mul, add_zero] using! ih (K j * k)

/-- The only loop-specific inputs are `Bounds` and fuel. There is no child Packet,
body source-model equality, allocator pin, or whole-loop semantic premise in this API. -/
theorem forRangeDown (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (cfg : Placement) (st : Cursor) (ae : ArrEnv) (env : VarEnv)
    (dim off D R M r pitch : Nat) (v : String) (hi base : GExpr) (body : Circ) (p : QParamPPMAST)
    (hsf : depth body ≤ sf) (htf : (merged body).length + 16 ≤ tf)
    (h : Bounds cfg st ae env dim off D R M r pitch v hi base body p) :
    let F := physical cfg st ae env dim v hi base body p
    let S := fun k ↦ ideal gs sf ae dim ((v, k) :: env) off body
    let J := resourceMap cfg st ae env dim v hi base body p
    let B := resourceAmp cfg st ae env dim v hi base body p
    let ks := (List.range (hi.eval env ae)).reverse
    BackwardPacket gs (sf+1) cfg st (finish st v hi p) ae dim env off D R M r
      (r + pitch * hi.eval env ae) (.forRangeDown v hi body) (.forRangeDown v hi p)
      (ks.foldl (fun C k ↦ Com.useq C (F k)) Com.cskip)
      (ks.foldl (fun C k ↦ Com.useq C (S k)) Com.cskip) (junkFoldL J ks id) 0
      (ampFoldL (fun k ↦ ExactChannelBounds.factor (F k)) ks 1)
      (ampFoldL (fun k ↦ B k * ExactChannelBounds.factor (S k)) ks 1)
      (ampFoldL B ks 1) := by
  dsimp only
  obtain ⟨bodyCirc, actual, hsyntax, _, _⟩ :=
    h.body_shape.allocated (ScopedRunAllocation.allocated cfg (inside st v hi p) env ae dim
      base (merged body) (ScopedCheckedRunIntervals.backend_checked body h.backend))
  have hbody : ∀ k < hi.eval env ae,
      BackwardPacket gs sf cfg (inside st v hi p)
        (PrimitiveRunAllocation.after cfg (inside st v hi p) (merged body))
        ae dim ((v, k) :: env) off D R M (r + pitch*k) (r + pitch*(k+1))
        body p (physical cfg st ae env dim v hi base body p k)
        (ideal gs sf ae dim ((v, k) :: env) off body)
        (resourceMap cfg st ae env dim v hi base body p k) 0
        (ExactChannelBounds.factor (physical cfg st ae env dim v hi base body p k))
        (resourceAmp cfg st ae env dim v hi base body p k *
          ExactChannelBounds.factor (ideal gs sf ae dim ((v, k) :: env) off body))
        (resourceAmp cfg st ae env dim v hi base body p k) := by
    intro k hk
    have hkEnd : r + pitch * (k+1) ≤ M :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left pitch (by omega)) r).trans h.end_before_workspace
    obtain ⟨Cs, _, _, pk⟩ := ScopedCheckedRunBackward.packet gs sf pgs tf cfg
      (inside st v hi p) ((v, k) :: env) ae dim D R base (.lit 0) [] body
      hsf htf (by simpa only [h.data_offset k hk] using! h.source_check k hk) h.backend
      (h.ancillas_after_data k hk) (h.ancillas_before_records k hk)
      (by rw [h.record_start k hk]; exact h.record_floor.trans (Nat.le_add_right _ _))
      (by rw [h.record_start k hk, h.record_width, h.workspace k hk];
          simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using! hkEnd)
      (by rw [h.workspace k hk]; exact h.workspace_bounded)
    have hs : ideal gs sf ae dim ((v, k) :: env) off body = Cs := by
      unfold ideal
      rw [← h.data_offset k hk, pk.source.source]
      rfl
    rw [← hs] at pk
    have pkPrinted := BackwardPacket.mk pk.source (h.body_shape.allocated pk.allocated) pk.region
    simpa only [physical, resourceMap, resourceAmp, h.data_offset k hk, h.workspace k hk,
      h.record_start k hk, h.record_width, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using! pkPrinted
  have result := BackwardPacket.forRangeDown (gs := gs) (sf := sf) (cfg := cfg)
    (s0 := st) (ae := ae) (dim := dim) (env := env) (off := off) (D := D) (R := R) (M := M)
    (body := body) (target := p) v hi
    (PrimitiveRunAllocation.after cfg (inside st v hi p) (merged body)) bodyCirc
    r pitch (physical cfg st ae env dim v hi base body p)
    (fun k ↦ ideal gs sf ae dim ((v, k) :: env) off body)
    (resourceMap cfg st ae env dim v hi base body p) (fun _ ↦ 0)
    (fun k ↦ ExactChannelBounds.factor (physical cfg st ae env dim v hi base body p k))
    (fun k ↦ resourceAmp cfg st ae env dim v hi base body p k *
      ExactChannelBounds.factor (ideal gs sf ae dim ((v, k) :: env) off body))
    (resourceAmp cfg st ae env dim v hi base body p)
    h.layout hsyntax h.data_floor h.record_floor h.end_before_workspace h.workspace_bounded hbody
  simpa only [finish, zero_error] using! result

#verify_clean BodySyntax.allocated
#verify_clean zero_error
#verify_clean forRangeDown

end FormalRV.QParamSpecPPM.ScopedCheckedRunLoops
