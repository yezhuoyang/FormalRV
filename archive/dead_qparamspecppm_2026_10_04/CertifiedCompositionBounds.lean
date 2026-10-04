import FormalRV.QParamSpecPPM.CertifiedUnitBounds
import FormalRV.QParamSpecPPM.CertifiedExplicitExits
import FormalRV.QParamSpecPPM.CertifiedPacketGrouping
import FormalRV.QParamSpecPPM.CertifiedFuel

/-! Quantitative projections that keep completed allocation certificates opaque. -/

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedPacket
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM ScopedProductionCore

theorem withExits_bounds {ctx sf tf s0 r0 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target) (after records hs hr) :
    (withExits c after records hs hr).packet.bounds = c.packet.bounds := rfl

theorem seq_bounds {ctx sf tf s0 r0 off a b ta tb}
    (x : Certificate ctx sf tf s0 r0 off a ta)
    (y : Certificate ctx sf tf x.packet.after x.packet.records off b tb) (env : VarEnv) :
    (seq x y).packet.bounds env = (x.packet.bounds env).seq (y.packet.bounds env) := rfl

theorem seqRightLeft_bounds {ctx sf tf s0 r0 off a b c ta tb tc}
    (x : Certificate ctx (sf + 1) tf s0 r0 off a ta)
    (y : Certificate ctx sf tf x.packet.after x.packet.records off b tb)
    (z : Certificate ctx sf (tf + 1) y.packet.after y.packet.records off c tc)
    (env : VarEnv) :
    (seqRightLeft x y z).packet.bounds env =
      (x.packet.bounds env).seq ((y.packet.bounds env).seq (z.packet.bounds env)) := rfl

theorem seqFourRightSuffix_bounds {ctx sf tf s0 r0 off a b c d e ta tb tc td te}
    (x : Certificate ctx (sf + 3) (tf + 2) s0 r0 off a ta)
    (y : Certificate ctx (sf + 2) (tf + 1) x.packet.after x.packet.records off b tb)
    (z : Certificate ctx (sf + 1) tf y.packet.after y.packet.records off c tc)
    (w : Certificate ctx sf tf z.packet.after z.packet.records off d td)
    (v : Certificate ctx sf (tf + 3) w.packet.after w.packet.records off e te)
    (env : VarEnv) :
    (seqFourRightSuffix x y z w v).packet.bounds env =
      (x.packet.bounds env).seq ((y.packet.bounds env).seq
        ((z.packet.bounds env).seq ((w.packet.bounds env).seq (v.packet.bounds env)))) := rfl

#verify_clean withExits_bounds
#verify_clean seq_bounds
#verify_clean seqRightLeft_bounds
#verify_clean seqFourRightSuffix_bounds
end FormalRV.QParamSpecPPM.CertifiedPacket
