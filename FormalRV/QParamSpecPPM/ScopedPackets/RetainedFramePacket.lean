import FormalRV.QParamSpecPPM.ScopedPackets.MeasurementPacket
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedGuardedPacket
import FormalRV.QParamSpecPPM.Capsules.GenericRotationAllocation

/-!
# Resource-free Pauli frames with retained classical controls

This module handles resource-free Pauli frames, including retained classical controls. A `Recipe` pairs a
source circuit with its target (`Recipe.source`, `Recipe.target`, `recognize`); the source and target
perform the same conditional channel on every input (`Recipe.execution`, `Recipe.allocated`,
`Recipe.fresh`, `packet`). Their resource map is the identity: no extra dephasing is introduced into the
junk map, and no classical-input invariant is needed for this fragment. The frame interpreter applies
every software frame locally.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.RetainedFramePacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.FrameDictionary
open FormalRV.QParamSpecPPM.ScopedProgramComposition FormalRV.QParamSpecPPM.Junk

inductive Recipe where
  | skip
  | x (q : GExpr)
  | z (q : GExpr)
  | seq (a b : Recipe)
  | cif (r : GExpr) (body : Recipe)

def Recipe.source : Recipe → Circ
  | .skip => .skip
  | .x q => .X q
  | .z q => .Z q
  | .seq a b => .seq a.source b.source
  | .cif r a => .cif r a.source

def Recipe.target : Recipe → QParamPPMAST
  | .skip => .nop
  | .x q => .frameP [⟨q, .x, .q⟩]
  | .z q => .frameP [⟨q, .z, .q⟩]
  | .seq a b => .app a.target b.target
  | .cif r a => .cond ⟨r, .c⟩ a.target

def Recipe.depth : Recipe → Nat
  | .skip | .x _ | .z _ => 1
  | .seq a b => max a.depth b.depth + 1
  | .cif _ a => a.depth + 1

noncomputable def Recipe.command (dim off : Nat) (env : VarEnv) (ae : ArrEnv) :
    Recipe → BaseCom dim
  | .skip => Com.cskip
  | .x q => Com.embedU (BaseUCom.X (off + q.eval env ae))
  | .z q => Com.embedU (BaseUCom.Rz (-(Real.pi / 2 ^ 0)) (off + q.eval env ae))
  | .seq a b => Com.useq (a.command dim off env ae) (b.command dim off env ae)
  | .cif r a => Com.meas (r.eval env ae) (a.command dim off env ae) Com.cskip

def Recipe.within (D off : Nat) (env : VarEnv) (ae : ArrEnv) : Recipe → Prop
  | .skip => True
  | .x q | .z q => off + q.eval env ae < D
  | .seq a b => a.within D off env ae ∧ b.within D off env ae
  | .cif r a => r.eval env ae < D ∧ a.within D off env ae

/-- Syntax only: unsupported gates cannot acquire a resource-free certificate. -/
def recognize : (s : Circ) → Option {r : Recipe // r.source = s}
  | .skip => some ⟨.skip, rfl⟩
  | .X q => some ⟨.x q, rfl⟩
  | .Z q => some ⟨.z q, rfl⟩
  | .seq a b => do
      let x ← recognize a
      let y ← recognize b
      return ⟨.seq x.val y.val, by simp only [Recipe.source, x.property, y.property]⟩
  | .cif r a => do
      let x ← recognize a
      return ⟨.cif r x.val, by simp only [Recipe.source, x.property]⟩
  | _ => none

theorem Recipe.execution (r : Recipe) (gs : GadgetEnv) (ae : ArrEnv) (dim off : Nat)
    (env : VarEnv) (sf : Nat) (hf : r.depth ≤ sf) :
    SourceExecution.At gs sf ae dim env off r.source (r.command dim off env ae) := by
  induction r generalizing sf with
  | skip => cases sf with
    | zero => simp [Recipe.depth] at hf
    | succ sf => exact SourceExecution.At.skip gs sf ae dim env off
  | x q => cases sf with
    | zero => simp [Recipe.depth] at hf
    | succ sf => exact fun _ ↦ rfl
  | z q => cases sf with
    | zero => simp [Recipe.depth] at hf
    | succ sf => exact fun _ ↦ rfl
  | seq a b ha hb =>
    cases sf with
    | zero => simp [Recipe.depth] at hf
    | succ sf =>
      apply (ha sf (by simp only [Recipe.depth] at hf; omega)).seq
        (hb sf (by simp only [Recipe.depth] at hf; omega))
  | cif r a ha =>
    cases sf with
    | zero => simp [Recipe.depth] at hf
    | succ sf => exact (ha sf (by simp only [Recipe.depth] at hf; omega)).cif r

theorem Recipe.allocated (r : Recipe) (cfg : Placement) (st : Cursor) (ae : ArrEnv)
    (dim : Nat) (env : VarEnv) :
    AllocatedAs cfg st st ae dim env r.target
      (r.command dim (cfg.dataOff.eval env ae) env ae) := by
  induction r with
  | skip => exact ⟨.skip, Com.cskip, rfl, rfl, fun _ ↦ rfl⟩
  | x q =>
    refine ⟨frameCirc cfg.ancBase cfg.dataOff [⟨q, .x, .q⟩],
      frameCom ae dim env cfg.ancBase cfg.dataOff [⟨q, .x, .q⟩], rfl,
      frameCirc_lower .., ?_⟩
    intro ρ
    simp only [frameCom, pauliCom, wireOf, nexpr_eval, List.foldl_cons, List.foldl_nil,
      Recipe.command, c_eval_useq, c_eval_skip]
  | z q =>
    refine ⟨frameCirc cfg.ancBase cfg.dataOff [⟨q, .z, .q⟩],
      frameCom ae dim env cfg.ancBase cfg.dataOff [⟨q, .z, .q⟩], rfl,
      frameCirc_lower .., ?_⟩
    intro ρ
    simp only [frameCom, pauliCom, wireOf, nexpr_eval, List.foldl_cons, List.foldl_nil,
      Recipe.command, c_eval_useq, c_eval_skip]
  | seq a b ha hb => exact ha.app hb
  | cif r a ha => exact ha.cond_c r

theorem Recipe.fresh (r : Recipe) (dim D off : Nat) (env : VarEnv) (ae : ArrEnv)
    (h : r.within D off env ae) (w : Nat) (hw : D ≤ w) :
    ComFresh w (r.command dim off env ae) := by
  induction r with
  | skip => trivial
  | x q => exact (BaseUCom.fresh_X w _).1 (by change off + q.eval env ae < D at h; omega)
  | z q =>
    change w ≠ off + q.eval env ae
    change off + q.eval env ae < D at h
    omega
  | seq a b ha hb => exact ⟨ha h.1, hb h.2⟩
  | cif r a ha => exact ⟨by have := h.1; omega, ha h.2, trivial⟩

theorem packet (r : Recipe) (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (D M cursor : Nat)
    (hf : r.depth ≤ sf) (hw : r.within D (cfg.dataOff.eval env ae) env ae)
    (hD : D ≤ cursor) (hc : cursor ≤ M) (hM : M < dim) :
    Packet gs sf cfg st st ae dim env (cfg.dataOff.eval env ae) D M cursor cursor
      r.source r.target (r.command dim (cfg.dataOff.eval env ae) env ae)
      (r.command dim (cfg.dataOff.eval env ae) env ae) id 0
      (ExactChannelBounds.factor (r.command dim (cfg.dataOff.eval env ae) env ae))
      (ExactChannelBounds.factor (r.command dim (cfg.dataOff.eval env ae) env ae)) 1 :=
  ⟨r.execution gs ae dim _ env sf hf, r.allocated cfg st ae dim env,
    MeasurementPacket.identity_region dim D M cursor cursor _ (le_refl _) hD hc hM
      (r.fresh dim D _ env ae hw)⟩

#verify_clean recognize
#verify_clean Recipe.execution
#verify_clean Recipe.allocated
#verify_clean Recipe.fresh
#verify_clean packet

end FormalRV.QParamSpecPPM.RetainedFramePacket
