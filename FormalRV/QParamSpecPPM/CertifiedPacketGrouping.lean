import FormalRV.QParamSpecPPM.CertifiedPacket
import FormalRV.QParamSpecPPM.CitedSequenceGrouping
import FormalRV.QParamSpecPPM.CitedSequenceSuffix

/-! Compiler-emitted sequence grouping uses the same children for semantics and layout. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedPacket

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

def seqRightLeft {ctx sf tf s0 r0 off a b c ta tb tc}
    (x : Certificate ctx (sf + 1) tf s0 r0 off a ta)
    (y : Certificate ctx sf tf x.packet.after x.packet.records off b tb)
    (z : Certificate ctx sf (tf + 1) y.packet.after y.packet.records off c tc) :
    Certificate ctx (sf + 2) (tf + 2) s0 r0 off
      (.seq a (.seq b c)) (.app (.app ta tb) tc) :=
  ofSummaries (CitedPacketDraft.seqRightLeft x.packet y.packet z.packet)
    ((x.scopeSummary.app y.scopeSummary).app z.scopeSummary)
    ((x.allocationSummary.app y.allocationSummary).app z.allocationSummary) rfl rfl

def seqFourRightSuffix {ctx sf tf s0 r0 off a b c d e ta tb tc td te}
    (x : Certificate ctx (sf + 3) (tf + 2) s0 r0 off a ta)
    (y : Certificate ctx (sf + 2) (tf + 1) x.packet.after x.packet.records off b tb)
    (z : Certificate ctx (sf + 1) tf y.packet.after y.packet.records off c tc)
    (w : Certificate ctx sf tf z.packet.after z.packet.records off d td)
    (v : Certificate ctx sf (tf + 3) w.packet.after w.packet.records off e te) :
    Certificate ctx (sf + 4) (tf + 4) s0 r0 off
      (.seq a (.seq b (.seq c (.seq d e)))) (.app (.app ta (.app tb (.app tc td))) te) :=
  ofSummaries (CitedPacketDraft.seqFourRightSuffix x.packet y.packet z.packet w.packet v.packet)
    ((x.scopeSummary.app
      (y.scopeSummary.app (z.scopeSummary.app w.scopeSummary))).app v.scopeSummary)
    ((x.allocationSummary.app
      (y.allocationSummary.app (z.allocationSummary.app w.allocationSummary))).app
        v.allocationSummary)
    rfl rfl

#verify_clean seqRightLeft
#verify_clean seqFourRightSuffix

end FormalRV.QParamSpecPPM.CertifiedPacket
