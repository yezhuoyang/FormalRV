import FormalRV.QParamPPM.Pauli.PauliBasisPin
import FormalRV.QParamSpecPPM.GateDictionary.FrameDictionary
import FormalRV.QParamSpecPPM.Capsules.BuiltinRotationCapsules
import FormalRV.QParamPPM.T.TInjectionPin

/-!
# Arbitrary-axis rotation gadgets at the actual SSA allocator boundary

These structural pins construct the production compiler's returned commands. The two local
record names are explicitly required to differ; their physical slots are fresh and sequential.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GenericRotationAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.Descent FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.FrameDictionary

theorem frame_allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (P : List PFactorS) :
    AllocatedAs cfg st st aenv dim env (.frameP P)
      (frameCom aenv dim env cfg.ancBase cfg.dataOff P) :=
  ⟨_, _, rfl, frameCirc_lower aenv dim env cfg.ancBase cfg.dataOff P, fun _ ↦ rfl⟩

theorem cond_frame_allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (P : List PFactorS) (name wire : GExpr)
    (hlookup : (st.cmap.find? (fun e ↦ e.1 == name)).map Prod.snd = some wire) :
    AllocatedAs cfg st st aenv dim env (.cond ⟨name, .m⟩ (.frameP P))
      (Com.meas (wire.eval env aenv) (frameCom aenv dim env cfg.ancBase cfg.dataOff P) Com.cskip) := by
  refine ⟨Circ.cif wire (frameCirc cfg.ancBase cfg.dataOff P), _, ?_, ?_, fun _ ↦ rfl⟩
  · simp only [allocCircAt, hlookup, Option.map_some]
  · simp only [Circ.toBaseCom, frameCirc_lower, Nat.zero_add]

theorem prep_y_allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (site : GExpr) :
    AllocatedAs cfg st ⟨.add st.base (.lit 1), st.cmap⟩ aenv dim env (.prepMagic .yState site)
      (Com.useq (mzIntoComC dim (cfg.ancBase.eval env aenv + site.eval env aenv)
        (cfg.mBase.eval env aenv + st.base.eval env aenv))
        (prepYComC dim (cfg.ancBase.eval env aenv + site.eval env aenv))) := by
  refine ⟨_, _, rfl, ?_, fun _ ↦ rfl⟩
  simp [Circ.mzInto, ToCirc.sGate, ToCirc.zGate, sdgGate, Circ.toBaseCom, nexpr_eval,
    mzIntoComC, prepYComC]

def afterPrep (st : Cursor) : Cursor := ⟨.add st.base (.lit 1), st.cmap⟩
def afterJoint (cfg : Placement) (st : Cursor) (m0 : Nat) : Cursor :=
  ⟨.add (afterPrep st).base (.lit 1),
    (.lit m0, .add cfg.mBase (afterPrep st).base) :: st.cmap⟩
def afterQuarter (cfg : Placement) (st : Cursor) (m0 m1 : Nat) : Cursor :=
  ⟨.add (afterJoint cfg st m0).base (.lit 1),
    (.lit m1, .add cfg.mBase (afterJoint cfg st m0).base) :: (afterJoint cfg st m0).cmap⟩

noncomputable def quarterCom (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (site : GExpr) (P : List PFactorS) : BaseCom dim :=
  let A := cfg.ancBase.eval env aenv + site.eval env aenv
  let M := cfg.measAnc.eval env aenv
  let rr := cfg.mBase.eval env aenv + st.base.eval env aenv
  let r0 := cfg.mBase.eval env aenv + (st.base.eval env aenv + 1)
  let r1 := cfg.mBase.eval env aenv + ((st.base.eval env aenv + 1) + 1)
  let F := frameCom aenv dim env cfg.ancBase cfg.dataOff P
  Com.useq (Com.useq (mzIntoComC dim A rr) (prepYComC dim A))
    (Com.useq (measurementCom dim M r0 (groundAxis cfg.ancBase cfg.dataOff aenv env
      (P ++ [⟨site, .z, .anc⟩])))
      (Com.useq (measurementCom dim M r1 (groundAxis cfg.ancBase cfg.dataOff aenv env
        [⟨site, .x, .anc⟩]))
        (Com.useq (Com.meas r0 F Com.cskip) (Com.meas r1 F Com.cskip))))

/-- Every symbolic axis, at every placement: the positive quarter gadget's actual allocation.
The outcome-name inequality is essential, since the later binding otherwise shadows the first. -/
theorem quarter_positive_allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (site exp : GExpr) (P : List PFactorS) (m0 m1 : Nat) (hm : m0 ≠ m1) :
    AllocatedAs cfg st (afterQuarter cfg st m0 m1) aenv dim env
      (quarterRot site m0 m1 ⟨false, exp, P⟩) (quarterCom cfg st aenv dim env site P) := by
  have hp := prep_y_allocated cfg st aenv dim env site
  have hj := meas_pauli_allocated cfg (afterPrep st) aenv dim env
    (P ++ [⟨site, .z, .anc⟩]) (.lit m0)
  have hx := meas_pauli_allocated cfg (afterJoint cfg st m0) aenv dim env
    [⟨site, .x, .anc⟩] (.lit m1)
  have h0 := cond_frame_allocated cfg (afterQuarter cfg st m0 m1) aenv dim env P
    (.lit m0) (.add cfg.mBase (afterPrep st).base) (by
      simp [afterQuarter, afterJoint, afterPrep, hm, Ne.symm hm])
  have h1 := cond_frame_allocated cfg (afterQuarter cfg st m0 m1) aenv dim env P
    (.lit m1) (.add cfg.mBase (afterJoint cfg st m0).base) (by
      simp [afterQuarter])
  simpa only [quarterRot, QParamPPMAST.seqAll, Bool.false_eq_true, ite_false,
    List.append_nil, quarterCom, afterPrep, afterJoint, afterQuarter, nexpr_eval] using!
    hp.app (hj.app (hx.app (h0.app h1)))

/-- Both signs reuse the compiler's existing exact `quarter_alloc` pin. The negative frame is
part of the returned command's channel, before the local gadget boundary. -/
theorem quarter_signed_allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (site : GExpr) (m0 m1 : Nat) (r : RotSym) (hm : m0 ≠ m1) :
    AllocatedAs cfg st (TInjectionPin.quarterCursor cfg st m0 m1) aenv dim env
      (quarterRot site m0 m1 r)
      (if r.neg then Com.useq (quarterCom cfg st aenv dim env site r.axis)
        (frameCom aenv dim env cfg.ancBase cfg.dataOff r.axis)
      else quarterCom cfg st aenv dim env site r.axis) := by
  obtain ⟨J, hdJ, heJ⟩ := meas_pauli_pin cfg.ancBase cfg.dataOff cfg.measAnc
    (TInjectionPin.record cfg st.base 1) aenv dim env (r.axis ++ [⟨site, .z, .anc⟩])
  obtain ⟨X, hdX, heX⟩ := meas_pauli_pin cfg.ancBase cfg.dataOff cfg.measAnc
    (TInjectionPin.record cfg st.base 2) aenv dim env [⟨site, .x, .anc⟩]
  let A := cfg.ancBase.eval env aenv + site.eval env aenv
  let rr := cfg.mBase.eval env aenv + st.base.eval env aenv
  let r0 := cfg.mBase.eval env aenv + (st.base.eval env aenv + 1)
  let r1 := cfg.mBase.eval env aenv + ((st.base.eval env aenv + 1) + 1)
  let F := frameCom aenv dim env cfg.ancBase cfg.dataOff r.axis
  let tail := Com.meas r1 F Com.cskip
  let C := Com.useq (Com.useq (mzIntoComC dim A rr) (prepYComC dim A))
    (Com.useq J (Com.useq X (Com.useq (Com.meas r0 F Com.cskip)
      (if r.neg then Com.useq tail F else tail))))
  refine ⟨TInjectionPin.quarterCirc cfg st.base site r.axis r.neg, C,
    TInjectionPin.quarter_alloc cfg st site m0 m1 hm r, ?_, ?_⟩
  · cases hn : r.neg <;>
      simp only [TInjectionPin.quarterCirc, hn, Bool.false_eq_true, ite_false, ite_true,
        Circ.toBaseCom, hdJ, hdX, frameCirc_lower]
    all_goals simp [Circ.mzInto, ToCirc.sGate, ToCirc.zGate, sdgGate, Circ.toBaseCom,
      TInjectionPin.record, TInjectionPin.advance, nexpr_eval, C, tail, A, rr, r0, r1, F,
      mzIntoComC, prepYComC, hn]
  · intro ρ
    cases hn : r.neg <;>
      simp only [C, tail, hn, Bool.false_eq_true, ite_false, ite_true, quarterCom,
        c_eval_useq, heJ, heX, TInjectionPin.record, TInjectionPin.advance, nexpr_eval,
        A, rr, r0, r1, F]

#verify_clean FormalRV.QParamSpecPPM.GenericRotationAllocation.frame_allocated
#verify_clean FormalRV.QParamSpecPPM.GenericRotationAllocation.cond_frame_allocated
#verify_clean FormalRV.QParamSpecPPM.GenericRotationAllocation.prep_y_allocated
#verify_clean FormalRV.QParamSpecPPM.GenericRotationAllocation.quarter_positive_allocated
#verify_clean FormalRV.QParamSpecPPM.GenericRotationAllocation.quarter_signed_allocated

end FormalRV.QParamSpecPPM.GenericRotationAllocation
