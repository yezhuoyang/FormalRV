import FormalRV.QParamSpecPPM.AllocatorTransport.NamedQuarterAllocation
import FormalRV.QParamSpecPPM.Capsules.CXCompilerCertificate

/-!
# Printed CX blocks with named measurement records

This module shows that printed CX blocks reuse the checked compiler model while keeping every
symbolic measurement name in the actual allocator's map. Evaluated site equations only relocate
fresh resource wires; the data operators and their frames are unchanged. The main results are
`quarter_model`, `named_base` and `allocated`, with the final cursor `after`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.NamedCXAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CXCompilerCertificate

theorem quarter_model (cfg : Placement) (s t : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (a b : GExpr) (r : RotSym)
    (hbase : s.base.eval env ae = t.base.eval env ae)
    (hsite : a.eval env ae = b.eval env ae) :
    GenericQuarterCapsule.signedQuarter cfg s ae dim env a r =
      GenericQuarterCapsule.signedQuarter cfg t ae dim env b r := by
  simp only [GenericQuarterCapsule.signedQuarter, GenericQuarterCapsule.quarterCom_eq, hbase, hsite]

theorem named_base (cfg : Placement) (s : Cursor) (ae : ArrEnv) (env : VarEnv)
    (m0 m1 : GExpr) : (NamedQuarterAllocation.after cfg s m0 m1).base.eval env ae =
      s.base.eval env ae + 3 := by
  simp [NamedQuarterAllocation.after, NamedQuarterAllocation.afterJoint,
    GenericRotationAllocation.afterPrep, nexpr_eval]

def after (cfg : Placement) (s : Cursor) (m0 m1 m2 m3 m4 m5 : GExpr) : Cursor :=
  NamedQuarterAllocation.after cfg
    (NamedQuarterAllocation.after cfg (NamedQuarterAllocation.after cfg s m0 m1) m2 m3) m4 m5

theorem allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (a0 a1 a2 m0 m1 m2 m3 m4 m5 c t : GExpr)
    (hm01 : m0 ≠ m1) (hm23 : m2 ≠ m3) (hm45 : m4 ≠ m5)
    (ha1 : a1.eval env ae = a0.eval env ae + 1)
    (ha2 : a2.eval env ae = a0.eval env ae + 2) :
    AllocatedAs cfg st (after cfg st m0 m1 m2 m3 m4 m5) ae dim env
      (.seqAll (NamedQuarterAllocation.instructions a0 m0 m1 (joint c t) ++
        NamedQuarterAllocation.instructions a1 m2 m3 (control c) ++
        NamedQuarterAllocation.instructions a2 m4 m5 (target t)))
      (command cfg st env ae dim a0 c t) := by
  have h0 := NamedQuarterAllocation.allocated cfg st ae dim env a0 m0 m1 hm01 (joint c t)
  have h1 := NamedQuarterAllocation.allocated cfg (NamedQuarterAllocation.after cfg st m0 m1)
    ae dim env a1 m2 m3 hm23 (control c)
  have h2 := NamedQuarterAllocation.allocated cfg
    (NamedQuarterAllocation.after cfg (NamedQuarterAllocation.after cfg st m0 m1) m2 m3)
    ae dim env a2 m4 m5 hm45 (target t)
  have e0 := quarter_model cfg (stage cfg st 0) st ae dim env (.add a0 (.lit 0)) a0
    (joint c t) rfl (by simp [nexpr_eval])
  have e1 := quarter_model cfg (stage cfg st 1) (NamedQuarterAllocation.after cfg st m0 m1)
    ae dim env (.add a0 (.lit 1)) a1 (control c)
    (by rw [stage_base, named_base]) (by simp [nexpr_eval, ha1])
  have e2 := quarter_model cfg (stage cfg st 2)
    (NamedQuarterAllocation.after cfg (NamedQuarterAllocation.after cfg st m0 m1) m2 m3)
    ae dim env (.add a0 (.lit 2)) a2 (target t)
    (by rw [stage_base, named_base, named_base]) (by simp [nexpr_eval, ha2])
  have a := h0.congr (fun ρ => congrArg (fun C => c_eval C ρ) e0)
  have b := h1.congr (fun ρ => congrArg (fun C => c_eval C ρ) e1)
  have c := h2.congr (fun ρ => congrArg (fun C => c_eval C ρ) e2)
  exact AllocatedAs.seqAll_append _ _ (AllocatedAs.seqAll_append _ _ a b) c

#verify_clean FormalRV.QParamSpecPPM.NamedCXAllocation.quarter_model
#verify_clean FormalRV.QParamSpecPPM.NamedCXAllocation.allocated

end FormalRV.QParamSpecPPM.NamedCXAllocation
