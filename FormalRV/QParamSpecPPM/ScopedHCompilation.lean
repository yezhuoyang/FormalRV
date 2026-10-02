import FormalRV.QParamSpecPPM.HCompilationPacket
import FormalRV.QParamSpecPPM.HCompilerCertificate

/-! The H leaf after the production resource-scoping pass. Source-local ancilla handles are
renamed to fresh addresses, so the scoped syntax is pinned separately from the raw compiler
syntax. The same local channel proof then applies using evaluated address equations. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedHCompilation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.BuiltinRotationCapsules
open FormalRV.QParamSpecPPM.ScopedProgramComposition

def block (q a0 a1 a2 : GExpr) : QParamPPMAST :=
  .app (quarterRot a0 0 1 ⟨false, .lit 2, [⟨q, .z, .q⟩]⟩)
    (.app (quarterRot a1 0 1 ⟨false, .lit 2, [⟨q, .x, .q⟩]⟩)
      (quarterRot a2 0 1 ⟨false, .lit 2, [⟨q, .z, .q⟩]⟩))

/-- The actual scoper normalizes the three fresh root addresses to 0, 1, and 2. -/
theorem scoping (q : GExpr) :
    ScopedCalls.inlineCallsScoped [] 16 (HCompilation.axisBlock (.lit 0) q) =
      some (block q (.lit 0) (.lit 1) (.lit 2), .lit 3) := by
  rfl

theorem allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (q site a0 a1 a2 : GExpr)
    (h0 : a0.eval env ae = site.eval env ae)
    (h1 : a1.eval env ae = site.eval env ae + 1)
    (h2 : a2.eval env ae = site.eval env ae + 2) :
    AllocatedAs cfg st (HCompilation.after cfg st) ae dim env (block q a0 a1 a2)
      (HCompilation.command cfg st env ae dim site q) := by
  have a := quarter_z_allocated cfg st ae dim env a0 q
  have b := XRotationCapsules.quarter_x_allocated cfg (quarterAfter cfg st) ae dim env a1 q
  have c := quarter_z_allocated cfg (quarterAfter cfg (quarterAfter cfg st)) ae dim env a2 q
  have h := a.app (b.app c)
  change AllocatedAs cfg st (HCompilation.after cfg st) ae dim env (block q a0 a1 a2) _ at h
  simpa only [HCompilation.command, HCompilation.ancilla, HCompilation.record,
    hCellComC, quarterAfter, nexpr_eval, h0, h1, h2,
    Nat.add_assoc, Nat.add_zero, Nat.reduceAdd] using h

/-- A reusable post-scoping leaf. Every semantic premise is discharged by the fixed H rule;
clients provide only evaluated addresses and scalar layout inequalities. -/
theorem packet (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor)
    (env : VarEnv) (ae : ArrEnv) (dim D : Nat) (site q a0 a1 a2 : GExpr)
    (h0 : a0.eval env ae = site.eval env ae)
    (h1 : a1.eval env ae = site.eval env ae + 1)
    (h2 : a2.eval env ae = site.eval env ae + 2)
    (hq : cfg.dataOff.eval env ae + q.eval env ae < D)
    (hda : D ≤ cfg.ancBase.eval env ae + site.eval env ae)
    (har : cfg.ancBase.eval env ae + site.eval env ae + 3 ≤
      cfg.mBase.eval env ae + st.base.eval env ae)
    (hrm : cfg.mBase.eval env ae + st.base.eval env ae + 9 ≤ cfg.measAnc.eval env ae)
    (hm : cfg.measAnc.eval env ae < dim) :
    Packet gs (sf + 1) cfg st (HCompilation.after cfg st) ae dim env
      (cfg.dataOff.eval env ae) D (cfg.measAnc.eval env ae)
      (cfg.mBase.eval env ae + st.base.eval env ae)
      (cfg.mBase.eval env ae + st.base.eval env ae + 9)
      (.H q) (block q a0 a1 a2) (HCompilation.command cfg st env ae dim site q)
      (Com.embedU (BaseUCom.H (cfg.dataOff.eval env ae + q.eval env ae)))
      (HCompilation.junk cfg st env ae dim site) 0
      (ExactChannelBounds.factor (HCompilation.command cfg st env ae dim site q))
      (ApproximateHRegion.junkFactor dim (cfg.ancBase.eval env ae + site.eval env ae)
        (cfg.mBase.eval env ae + st.base.eval env ae) *
          ExactChannelBounds.factor
            (Com.embedU (BaseUCom.H (cfg.dataOff.eval env ae + q.eval env ae)) : BaseCom dim))
      (ApproximateHRegion.junkFactor dim (cfg.ancBase.eval env ae + site.eval env ae)
        (cfg.mBase.eval env ae + st.base.eval env ae)) :=
  ⟨SourceExecution.At.h gs sf ae dim env _ q,
    allocated cfg st ae dim env q site a0 a1 a2 h0 h1 h2,
    (HCompilationPacket.packet gs sf cfg st env ae dim D site q hq hda har hrm hm).region⟩

#verify_clean scoping
#verify_clean allocated
#verify_clean packet

end FormalRV.QParamSpecPPM.ScopedHCompilation
