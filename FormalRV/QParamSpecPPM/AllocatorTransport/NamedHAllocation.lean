import FormalRV.QParamSpecPPM.AllocatorTransport.NamedQuarterAllocation
import FormalRV.QParamSpecPPM.Capsules.HCompilation
import FormalRV.QParamSpecPPM.AllocatorTransport.NamedCXAllocation

/-! Printed H cells use parametric record names. The allocation is the same three-quarter
H implementation: channel-model equality follows from the actual allocator's uniqueness. -/

set_option autoImplicit false
set_option maxHeartbeats 20000

namespace FormalRV.QParamSpecPPM.NamedHAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.NamedQuarterAllocation

def z (q : GExpr) : RotSym := ⟨false, .lit 2, [⟨q, .z, .q⟩]⟩
def x (q : GExpr) : RotSym := ⟨false, .lit 2, [⟨q, .x, .q⟩]⟩

def instructions (q s0 s1 s2 m0 m1 m2 m3 m4 m5 : GExpr) : List QParamPPMAST :=
  NamedQuarterAllocation.instructions s0 m0 m1 (z q) ++
    (NamedQuarterAllocation.instructions s1 m2 m3 (x q) ++
      NamedQuarterAllocation.instructions s2 m4 m5 (z q))

def after (cfg : Placement) (st : Cursor) (m0 m1 m2 m3 m4 m5 : GExpr) : Cursor :=
  NamedQuarterAllocation.after cfg (NamedQuarterAllocation.after cfg
    (NamedQuarterAllocation.after cfg st m0 m1) m2 m3) m4 m5

noncomputable def command (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (q s0 s1 s2 : GExpr) : BaseCom dim :=
  let Q := cfg.dataOff.eval env ae + q.eval env ae
  let M := cfg.measAnc.eval env ae
  let A := fun s : GExpr => cfg.ancBase.eval env ae + s.eval env ae
  let R := fun k : Nat => cfg.mBase.eval env ae + (st.base.eval env ae + k)
  hCellComC dim Q M (A s0) (R 0) (R 1) (R 2) (A s1) (R 3) (R 4) (R 5)
    (A s2) (R 6) (R 7) (R 8)

theorem z_channel (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (site q : GExpr) :
    ∀ ρ, c_eval (GenericQuarterCapsule.signedQuarter cfg st ae dim env site (z q)) ρ =
      c_eval (quarterRotZComC dim (cfg.dataOff.eval env ae + q.eval env ae)
        (cfg.ancBase.eval env ae + site.eval env ae) (cfg.measAnc.eval env ae)
        (cfg.mBase.eval env ae + st.base.eval env ae)
        (cfg.mBase.eval env ae + (st.base.eval env ae + 1))
        (cfg.mBase.eval env ae + ((st.base.eval env ae + 1) + 1))) ρ :=
  ((GenericQuarterCapsule.quarter_allocated cfg st ae dim env site (z q) rfl rfl).unique
    (BuiltinRotationCapsules.quarter_z_allocated cfg st ae dim env site q)).2

theorem x_channel (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (site q : GExpr) :
    ∀ ρ, c_eval (GenericQuarterCapsule.signedQuarter cfg st ae dim env site (x q)) ρ =
      c_eval (quarterRotXComC dim (cfg.dataOff.eval env ae + q.eval env ae)
        (cfg.ancBase.eval env ae + site.eval env ae) (cfg.measAnc.eval env ae)
        (cfg.mBase.eval env ae + st.base.eval env ae)
        (cfg.mBase.eval env ae + (st.base.eval env ae + 1))
        (cfg.mBase.eval env ae + ((st.base.eval env ae + 1) + 1))) ρ :=
  ((GenericQuarterCapsule.quarter_allocated cfg st ae dim env site (x q) rfl rfl).unique
    (XRotationCapsules.quarter_x_allocated cfg st ae dim env site q)).2

theorem allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (q s0 s1 s2 m0 m1 m2 m3 m4 m5 : GExpr)
    (h01 : m0 ≠ m1) (h23 : m2 ≠ m3) (h45 : m4 ≠ m5) :
    AllocatedAs cfg st (after cfg st m0 m1 m2 m3 m4 m5) ae dim env
      (QParamPPMAST.seqAll (instructions q s0 s1 s2 m0 m1 m2 m3 m4 m5))
      (command cfg st ae dim env q s0 s1 s2) := by
  have h0 := NamedQuarterAllocation.allocated cfg st ae dim env s0 m0 m1 h01 (z q)
  have h1 := NamedQuarterAllocation.allocated cfg (NamedQuarterAllocation.after cfg st m0 m1)
    ae dim env s1 m2 m3 h23 (x q)
  have h2 := NamedQuarterAllocation.allocated cfg (NamedQuarterAllocation.after cfg
    (NamedQuarterAllocation.after cfg st m0 m1) m2 m3) ae dim env s2 m4 m5 h45 (z q)
  have a := h0.congr (fun ρ => (z_channel cfg st ae dim env s0 q ρ).symm)
  have b := h1.congr (fun ρ => (x_channel cfg
    (NamedQuarterAllocation.after cfg st m0 m1) ae dim env s1 q ρ).symm)
  have c := h2.congr (fun ρ => (z_channel cfg
    (NamedQuarterAllocation.after cfg (NamedQuarterAllocation.after cfg st m0 m1) m2 m3)
    ae dim env s2 q ρ).symm)
  simpa only [command, hCellComC, NamedCXAllocation.named_base,
    Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] using
      a.seqAll_append _ _ (b.seqAll_append _ _ c)

#verify_clean z_channel
#verify_clean x_channel
#verify_clean allocated

end FormalRV.QParamSpecPPM.NamedHAllocation
