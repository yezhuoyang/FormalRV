import FormalRV.QParamSpecPPM.Capsules.GenericTAllocation
import FormalRV.QParamSpecPPM.AllocatorTransport.NamedQuarterAllocation
import FormalRV.QParamSpecPPM.Capsules.GenericTLayout

/-!
# T injection with arbitrary printed SSA names

This module covers the actual T injection with arbitrary printed SSA names. It defines `instructions` and
the final cursor `after` (`after_base`), and proves `model`, `allocation_pin` and `allocated`. The
deterministic allocation pin reuses the injection circuit and its channel proof, including the
conditional quarter correction and the final negative quarter correction.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.NamedTAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.TInjectionPin
open FormalRV.QParamSpecPPM.ContextualAllocation

def instructions (a b c m0 m1 m2 m3 m4 m5 : GExpr) (r : RotSym) : List QParamPPMAST :=
  [.prepMagic .tState a,
    .measP (r.axis ++ [⟨a, .z, .anc⟩]) ⟨m0, .m⟩,
    .measP [⟨a, .x, .anc⟩] ⟨m1, .m⟩,
    .cond ⟨m1, .m⟩ (.frameP r.axis),
    .cond ⟨m0, .m⟩ (QParamPPMAST.seqAll
      (NamedQuarterAllocation.instructions b m2 m3 ⟨false, .lit 2, r.axis⟩))] ++
    if r.neg then NamedQuarterAllocation.instructions c m4 m5 ⟨true, .lit 2, r.axis⟩
    else []

def after (cfg : Placement) (st : Cursor) (m0 m1 m2 m3 m4 m5 : GExpr)
    (neg : Bool) : Cursor :=
  let s3 := NamedQuarterAllocation.after cfg st m0 m1
  let s6 := NamedQuarterAllocation.after cfg s3 m2 m3
  if neg then NamedQuarterAllocation.after cfg s6 m4 m5 else s6

theorem after_base (cfg : Placement) (st : Cursor) (ae : ArrEnv) (env : VarEnv)
    (m0 m1 m2 m3 m4 m5 : GExpr) (neg : Bool) :
    (after cfg st m0 m1 m2 m3 m4 m5 neg).base.eval env ae =
      st.base.eval env ae + (if neg then 9 else 6) := by
  cases neg <;>
    simp [after,NamedQuarterAllocation.after,NamedQuarterAllocation.afterJoint,
      GenericRotationAllocation.afterPrep,nexpr_eval]

/-- The semantic model depends on evaluated locations, not on printed SSA names or the
unevaluated arithmetic expression used for a fresh site. The third site is used only
by negative injections. -/
theorem model (cfg : Placement) (st s : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (a b c a' b' c' : GExpr) (r : RotSym)
    (hbase : st.base.eval env ae = s.base.eval env ae)
    (ha : a.eval env ae = a'.eval env ae) (hb : b.eval env ae = b'.eval env ae)
    (hc : r.neg = true → c.eval env ae = c'.eval env ae) (ρ : DensityMat dim) :
    c_eval (GenericTAllocation.injectionCommand cfg st ae dim env a b c r) ρ =
      c_eval (GenericTAllocation.injectionCommand cfg s ae dim env a' b' c' r) ρ := by
  cases hn : r.neg with
  | false =>
    rw [GenericTLayout.injection_positive_eq cfg st ae dim env a b c r hn,
      GenericTLayout.injection_positive_eq cfg s ae dim env a' b' c' r hn]
    simp only [nexpr_eval,GenericTLayout.record_eval,hbase,ha,hb]
  | true =>
    rw [GenericTLayout.injection_negative_channel cfg st ae dim env a b c r hn,
      GenericTLayout.injection_negative_channel cfg s ae dim env a' b' c' r hn]
    simp only [nexpr_eval,GenericTLayout.record_eval,hbase,ha,hb,hc hn]

theorem allocation_pin (cfg : Placement) (st : Cursor)
    (a b c m0 m1 m2 m3 m4 m5 : GExpr)
    (h01 : m0 ≠ m1) (h23 : m2 ≠ m3) (h45 : m4 ≠ m5) (r : RotSym) :
    allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff st.base st.cmap
      (QParamPPMAST.seqAll (instructions a b c m0 m1 m2 m3 m4 m5 r)) =
      some (injectionCirc cfg st a b c r,
        (after cfg st m0 m1 m2 m3 m4 m5 r.neg).base,
        (after cfg st m0 m1 m2 m3 m4 m5 r.neg).cmap) := by
  cases hn : r.neg <;>
    simp [instructions, NamedQuarterAllocation.instructions, QParamPPMAST.seqAll,
      hn, allocCircAt, prepCirc, injectionCirc, quarterCirc, prefixCursor,
      quarterCursor, advance, record, after, NamedQuarterAllocation.after,
      NamedQuarterAllocation.afterJoint, GenericRotationAllocation.afterPrep,
      h01, Ne.symm h01, h23, Ne.symm h23, h45, Ne.symm h45]

/-- Arbitrary local names change bindings only, preserving the entire proved injection. -/
theorem allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (a b c m0 m1 m2 m3 m4 m5 : GExpr)
    (h01 : m0 ≠ m1) (h23 : m2 ≠ m3) (h45 : m4 ≠ m5) (r : RotSym) :
    AllocatedAs cfg st (after cfg st m0 m1 m2 m3 m4 m5 r.neg) ae dim env
      (QParamPPMAST.seqAll (instructions a b c m0 m1 m2 m3 m4 m5 r))
      (GenericTAllocation.injectionCommand cfg st ae dim env a b c r) := by
  obtain ⟨circ, actual, ha, hd, he⟩ :=
    GenericTAllocation.injection_allocated cfg st ae dim env a b c r
  rw [injection_alloc cfg st a b c r] at ha
  have hc := congrArg (fun x : Option (Circ × GExpr × CMap) ↦ x.map Prod.fst) ha
  simp only [Option.map_some, Option.some.injEq] at hc
  cases hc
  exact ⟨_, actual, allocation_pin cfg st a b c m0 m1 m2 m3 m4 m5 h01 h23 h45 r, hd, he⟩

#verify_clean allocation_pin
#verify_clean allocated
#verify_clean after_base
#verify_clean model

end FormalRV.QParamSpecPPM.NamedTAllocation
