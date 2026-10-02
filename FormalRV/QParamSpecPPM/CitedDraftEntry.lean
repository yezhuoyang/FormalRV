import FormalRV.QParamSpecPPM.CitedCallDraft

/-! Exact entry-state transport for a checked draft. All output summaries are preserved. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedCallDraft

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

def atEntry {ctx sf tf s0 r0 s1 r1 off src target}
    (d : Draft ctx sf tf s0 r0 off src target) (scope : s0 = s1) (records : r0 = r1) :
    Draft ctx sf tf s1 r1 off src target := by
  subst s1
  subst r1
  exact d

theorem atEntry_conditions {ctx sf tf s0 r0 s1 r1 off src target}
    (d : Draft ctx sf tf s0 r0 off src target) (scope : s0 = s1) (records : r0 = r1)
    (env : VarEnv) : (atEntry d scope records).conditions env = d.conditions env := by
  subst s1
  subst r1
  rfl

#verify_clean atEntry
#verify_clean atEntry_conditions

end FormalRV.QParamSpecPPM.CitedCallDraft
