import FormalRV.QParamSpecPPM.AllocatorTransport.AllocatedSequences
import FormalRV.QParamSpecPPM.Capsules.GenericQuarterCapsule

/-!
# Quarter gadgets with arbitrary printed SSA names

The printed SSA record names of a quarter gadget may be arbitrary distinct expressions. This module
shows that only their bindings change: preparation, measured operators, frames and fresh physical slots
remain those of the production quarter gadget already proved correct. It defines `instructions`,
`afterJoint` and `after`, and proves `append_frame_channel` and `allocated`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.NamedQuarterAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.FrameDictionary
open FormalRV.QParamSpecPPM.GenericRotationAllocation

def instructions (site m0 m1 : GExpr) (r : RotSym) : List QParamPPMAST :=
  [.prepMagic .yState site,
    .measP (r.axis ++ [⟨site, .z, .anc⟩]) ⟨m0, .m⟩,
    .measP [⟨site, .x, .anc⟩] ⟨m1, .m⟩,
    .cond ⟨m0, .m⟩ (.frameP r.axis), .cond ⟨m1, .m⟩ (.frameP r.axis)] ++
    if r.neg then [.frameP r.axis] else []

def afterJoint (cfg : Placement) (st : Cursor) (m0 : GExpr) : Cursor :=
  ⟨.add (afterPrep st).base (.lit 1), (m0, .add cfg.mBase (afterPrep st).base) :: st.cmap⟩

def after (cfg : Placement) (st : Cursor) (m0 m1 : GExpr) : Cursor :=
  ⟨.add (afterJoint cfg st m0).base (.lit 1),
    (m1, .add cfg.mBase (afterJoint cfg st m0).base) :: (afterJoint cfg st m0).cmap⟩

theorem append_frame_channel {dim : Nat} (A B C D E F : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.useq (Com.useq A (Com.useq B (Com.useq C (Com.useq D E)))) F) ρ =
      c_eval (Com.useq A (Com.useq B (Com.useq C (Com.useq D (Com.useq E F))))) ρ := by
  simp only [c_eval_useq]

theorem allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (site m0 m1 : GExpr) (hm : m0 ≠ m1) (r : RotSym) :
    AllocatedAs cfg st (after cfg st m0 m1) ae dim env
      (QParamPPMAST.seqAll (instructions site m0 m1 r))
      (GenericQuarterCapsule.signedQuarter cfg st ae dim env site r) := by
  have hp := prep_y_allocated cfg st ae dim env site
  have hj := meas_pauli_allocated cfg (afterPrep st) ae dim env
    (r.axis ++ [⟨site, .z, .anc⟩]) m0
  have hx := meas_pauli_allocated cfg (afterJoint cfg st m0) ae dim env
    [⟨site, .x, .anc⟩] m1
  have h0 := cond_frame_allocated cfg (after cfg st m0 m1) ae dim env r.axis m0
    (.add cfg.mBase (afterPrep st).base) (by simp [after, afterJoint, hm, Ne.symm hm])
  have h1 := cond_frame_allocated cfg (after cfg st m0 m1) ae dim env r.axis m1
    (.add cfg.mBase (afterJoint cfg st m0).base) (by simp [after])
  cases hn : r.neg with
  | false =>
    simpa only [instructions, hn, Bool.false_eq_true, ite_false, List.append_nil,
      QParamPPMAST.seqAll, GenericQuarterCapsule.signedQuarter, quarterCom,
      afterPrep, afterJoint, after, nexpr_eval] using! hp.app (hj.app (hx.app (h0.app h1)))
  | true =>
    have hf := frame_allocated cfg (after cfg st m0 m1) ae dim env r.axis
    have h := hp.app (hj.app (hx.app (h0.app (h1.app hf))))
    simp only [instructions, hn, ite_true, List.cons_append,
      List.nil_append, QParamPPMAST.seqAll]
    apply h.congr
    intro ρ
    simpa only [GenericQuarterCapsule.signedQuarter, hn, ite_true,
      quarterCom, afterPrep, afterJoint, after, nexpr_eval] using!
      append_frame_channel _ _ _ _ _ _ ρ

#verify_clean FormalRV.QParamSpecPPM.NamedQuarterAllocation.allocated

end FormalRV.QParamSpecPPM.NamedQuarterAllocation
