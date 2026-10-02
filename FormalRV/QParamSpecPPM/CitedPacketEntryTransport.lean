import FormalRV.QParamSpecPPM.CitedPacketEntry

/-! Exact packet entry transport with direct output metadata and preserved quantitative bounds. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedPacketDraft

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

def atEntry {ctx sf tf s0 r0 s1 r1 off src target}
    (d : Draft ctx sf tf s0 r0 off src target) (scope : s0 = s1) (records : r0 = r1) :
    Draft ctx sf tf s1 r1 off src target where
  after := d.after
  records := d.records
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  produced env h := by
    subst s1
    subst r1
    exact d.produced env h

theorem atEntry_conditions {ctx sf tf s0 r0 s1 r1 off src target}
    (d : Draft ctx sf tf s0 r0 off src target) (scope : s0 = s1) (records : r0 = r1)
    (env : VarEnv) : (atEntry d scope records).conditions env = d.conditions env := rfl

theorem atEntry_bounds {ctx sf tf s0 r0 s1 r1 off src target}
    (d : Draft ctx sf tf s0 r0 off src target) (scope : s0 = s1) (records : r0 = r1)
    (env : VarEnv) : (atEntry d scope records).bounds env = d.bounds env := rfl

#verify_clean atEntry
#verify_clean atEntry_conditions
#verify_clean atEntry_bounds

end FormalRV.QParamSpecPPM.CitedPacketDraft
