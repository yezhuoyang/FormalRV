import FormalRV.QParamSpecPPM.CertifiedPacket

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedPacket
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation

/-- Expose checked exit metadata without unfolding the callee that established it. -/
def withExits {ctx sf tf s0 r0 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target)
    (after : Scope) (records : Cursor)
    (hs : c.packet.after = after) (hr : c.packet.records = records) :
    Certificate ctx sf tf s0 r0 off src target where
  packet := {
    after := after
    records := records
    lo := c.packet.lo
    hi := c.packet.hi
    bounds := c.packet.bounds
    conditions := c.packet.conditions
    isExact := c.packet.isExact
    error_zero := c.packet.error_zero
    produced := by
      subst after
      subst records
      exact c.packet.produced }
  out := c.out
  circ := c.circ
  width := c.width
  scope_eq := by simpa only [← hs] using c.scope_eq
  allocated := by simpa only [← hr] using c.allocated
  width_eq := c.width_eq

theorem withExits_conditions {ctx sf tf s0 r0 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target)
    (after : Scope) (records : Cursor)
    (hs : c.packet.after = after) (hr : c.packet.records = records) :
    (withExits c after records hs hr).packet.conditions = c.packet.conditions := rfl

#verify_clean withExits
#verify_clean withExits_conditions
end FormalRV.QParamSpecPPM.CertifiedPacket
