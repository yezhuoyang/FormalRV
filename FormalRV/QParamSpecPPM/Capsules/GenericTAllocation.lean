import FormalRV.QParamSpecPPM.Capsules.GenericRotationAllocation
import FormalRV.QParamPPM.T.TPreparation

/-!
# The production T allocator, represented by the actual component commands

The existing exact injection pin supplies its six/nine SSA slots. The measurement and quarter
pins supply their real `BaseCom` witnesses. The representation changes sequence association
only; both conditional and negative quarter gadgets remain in the returned command.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GenericTAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.TInjectionPin FormalRV.QParamPPM.TPreparation
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.FrameDictionary
open FormalRV.QParamSpecPPM.GenericRotationAllocation

noncomputable def prefixCommand (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (a : GExpr) (P : List PFactorS) : BaseCom dim :=
  let A := (GExpr.add cfg.ancBase a).eval env aenv
  let M := cfg.measAnc.eval env aenv
  let rr := (record cfg st.base 0).eval env aenv
  let r0 := (record cfg st.base 1).eval env aenv
  let r1 := (record cfg st.base 2).eval env aenv
  let F := frameCom aenv dim env cfg.ancBase cfg.dataOff P
  Com.useq (Com.useq (mzIntoComC dim A rr) (prepTCom dim A))
    (Com.useq (measurementCom dim M r0
      (groundAxis cfg.ancBase cfg.dataOff aenv env (P ++ [⟨a, .z, .anc⟩])))
      (Com.useq (measurementCom dim M r1
        (groundAxis cfg.ancBase cfg.dataOff aenv env [⟨a, .x, .anc⟩]))
        (Com.meas r1 F Com.cskip)))

noncomputable def injectionCommand (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (a b c : GExpr) (r : RotSym) : BaseCom dim :=
  let s3 := prefixCursor cfg st
  let s6 := quarterCursor cfg s3 2 3
  let Qb := quarterCom cfg s3 aenv dim env b r.axis
  let Qc := Com.useq (quarterCom cfg s6 aenv dim env c r.axis)
    (frameCom aenv dim env cfg.ancBase cfg.dataOff r.axis)
  let correction := Com.meas ((record cfg st.base 1).eval env aenv) Qb Com.cskip
  Com.useq (prefixCommand cfg st aenv dim env a r.axis)
    (if r.neg then Com.useq correction Qc else correction)

/-- Extract the exact source-language quarter circuit witness from the existing allocation
theorem, using uniqueness of the deterministic allocator result. -/
theorem quarterCirc_pin (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (site : GExpr) (r : RotSym) :
    ∃ actual : BaseCom dim,
      (quarterCirc cfg st.base site r.axis r.neg).toBaseCom aenv dim env 0 = some actual ∧
      ∀ ρ, c_eval actual ρ = c_eval
        (if r.neg then Com.useq (quarterCom cfg st aenv dim env site r.axis)
          (frameCom aenv dim env cfg.ancBase cfg.dataOff r.axis)
        else quarterCom cfg st aenv dim env site r.axis) ρ := by
  obtain ⟨circ, actual, ha, hd, he⟩ :=
    quarter_signed_allocated cfg st aenv dim env site 0 1 r (by decide)
  rw [quarter_alloc cfg st site 0 1 (by decide) r] at ha
  have hc := congrArg (fun x : Option (Circ × GExpr × CMap) ↦ x.map Prod.fst) ha
  simp only [Option.map_some, Option.some.injEq] at hc
  cases hc
  exact ⟨actual, hd, he⟩

/-- The complete actual injection allocation, including both child quarter gadgets.
No synthesis policy, input state or quantum approximation premise enters this structural pin. -/
theorem injection_allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (a b c : GExpr) (r : RotSym) :
    AllocatedAs cfg st (injectionCursor cfg st r.neg) aenv dim env
      (injectTRot a b c r) (injectionCommand cfg st aenv dim env a b c r) := by
  obtain ⟨J, hdJ, heJ⟩ := meas_pauli_pin cfg.ancBase cfg.dataOff cfg.measAnc
    (record cfg st.base 1) aenv dim env (r.axis ++ [⟨a, .z, .anc⟩])
  obtain ⟨X, hdX, heX⟩ := meas_pauli_pin cfg.ancBase cfg.dataOff cfg.measAnc
    (record cfg st.base 2) aenv dim env [⟨a, .x, .anc⟩]
  obtain ⟨Qb, hdB, heB⟩ := quarterCirc_pin cfg (prefixCursor cfg st) aenv dim env b
    ⟨false, .lit 2, r.axis⟩
  obtain ⟨Qc, hdC, heC⟩ := quarterCirc_pin cfg
    (quarterCursor cfg (prefixCursor cfg st) 2 3) aenv dim env c ⟨true, .lit 2, r.axis⟩
  simp only [Bool.false_eq_true, if_false, if_true] at hdB heB hdC heC
  let A := (GExpr.add cfg.ancBase a).eval env aenv
  let rr := (record cfg st.base 0).eval env aenv
  let r0 := (record cfg st.base 1).eval env aenv
  let r1 := (record cfg st.base 2).eval env aenv
  let F := frameCom aenv dim env cfg.ancBase cfg.dataOff r.axis
  let correction := Com.meas r0 Qb Com.cskip
  let tail := if r.neg then Com.useq correction Qc else correction
  let actual := Com.useq (Com.useq (mzIntoComC dim A rr) (prepTCom dim A))
    (Com.useq J (Com.useq X (Com.useq (Com.meas r1 F Com.cskip) tail)))
  refine ⟨injectionCirc cfg st a b c r, actual, injection_alloc cfg st a b c r, ?_, ?_⟩
  · cases hn : r.neg <;>
      simp only [injectionCirc, hn, Bool.false_eq_true, if_false, if_true,
        Circ.toBaseCom, hdJ, hdX, hdB, hdC, frameCirc_lower]
    all_goals
      simp [Circ.mzInto, ToCirc.tGate, ToCirc.tdgGate, ToCirc.sGate, ToCirc.zGate,
        sdgGate, Circ.toBaseCom, actual, tail, correction, A, rr, r0, r1, F,
        mzIntoComC, prepTCom, hn, nexpr_eval]
  · intro ρ
    cases hn : r.neg <;>
      simp only [actual, tail, correction, hn, Bool.false_eq_true, if_false, if_true,
        injectionCommand, prefixCommand, c_eval_useq_rw, heJ, heX, A, rr, r0, r1, F]
    all_goals
      simp only [c_eval_meas, heB, heC, c_eval_useq_rw, c_eval_skip]

#verify_clean FormalRV.QParamSpecPPM.GenericTAllocation.quarterCirc_pin
#verify_clean FormalRV.QParamSpecPPM.GenericTAllocation.injection_allocated

end FormalRV.QParamSpecPPM.GenericTAllocation
