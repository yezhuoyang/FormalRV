import FormalRV.QParamSpecPPM.ScopedProgramComposition
import FormalRV.QParamSpecPPM.ApproximateHRegion

/-! A production H leaf for the structural packet interface. Both execution pins, local frames,
resource preservation, and continuity are generated from explicit scalar layout inequalities.
The parameter expressions and allocator cursor are arbitrary, so this adapter is shared by all
programs and all loop/call instances. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.HCompilationPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProgramComposition

theorem command_eq (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site q : GExpr) :
    HCompilation.command cfg st env ae dim site q = HRegion.command dim
      (cfg.dataOff.eval env ae + q.eval env ae)
      (cfg.ancBase.eval env ae + site.eval env ae)
      (cfg.mBase.eval env ae + st.base.eval env ae) (cfg.measAnc.eval env ae) := by
  simp only [HCompilation.command, HCompilation.ancilla, HCompilation.record, HRegion.command,
    Nat.add_zero, Nat.add_assoc]

theorem junk_eq (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site : GExpr) :
    HCompilation.junk cfg st env ae dim site = HRegion.junk dim
      (cfg.ancBase.eval env ae + site.eval env ae)
      (cfg.mBase.eval env ae + st.base.eval env ae) := by
  simp only [HCompilation.junk, HCompilation.ancilla, HCompilation.record,
    HRegion.junk, HRegion.leafJunk, FormalRV.QParamPPM.QuarterRotEncapsulation.hCellJunk,
    Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, Nat.add_assoc]

theorem packet (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor)
    (env : VarEnv) (ae : ArrEnv) (dim D : Nat) (site q : GExpr)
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
      (.H q) (HCompilation.axisBlock site q) (HCompilation.command cfg st env ae dim site q)
      (Com.embedU (BaseUCom.H (cfg.dataOff.eval env ae + q.eval env ae)))
      (HCompilation.junk cfg st env ae dim site) 0
      (ExactChannelBounds.factor (HCompilation.command cfg st env ae dim site q))
      (ApproximateHRegion.junkFactor dim (cfg.ancBase.eval env ae + site.eval env ae)
        (cfg.mBase.eval env ae + st.base.eval env ae) *
          ExactChannelBounds.factor
            (Com.embedU (BaseUCom.H (cfg.dataOff.eval env ae + q.eval env ae)) : BaseCom dim))
      (ApproximateHRegion.junkFactor dim (cfg.ancBase.eval env ae + site.eval env ae)
        (cfg.mBase.eval env ae + st.base.eval env ae)) := by
  refine ⟨SourceExecution.At.h gs sf ae dim env _ q,
    HCompilation.allocated cfg st env ae dim site q, ?_⟩
  simpa only [command_eq, junk_eq] using
    ApproximateHRegion.single dim D _ _ _ _ hq hda har hrm hm

#verify_clean command_eq
#verify_clean junk_eq
#verify_clean packet

end FormalRV.QParamSpecPPM.HCompilationPacket
