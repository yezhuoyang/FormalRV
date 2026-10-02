import FormalRV.QParamSpecPPM.CitedPacketDraft

/-! Replace a packet's quantitative certificate while retaining its public admission and
allocation interface. Every replacement supplies a proved packet for the same two programs. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedPacketDraft

/-- Reuse a proved replacement without changing the original admission or allocation entries. -/
def replaceBounds {ctx sf tf s0 r0 off src target}
    (original replacement : Draft ctx sf tf s0 r0 off src target)
    (scope : replacement.after = original.after)
    (records : replacement.records = original.records)
    (lower : replacement.lo = original.lo) (upper : replacement.hi = original.hi)
    (admission : ∀ env, original.conditions env → replacement.conditions env) :
    Draft ctx sf tf s0 r0 off src target where
  after := original.after
  records := original.records
  lo := original.lo
  hi := original.hi
  bounds := replacement.bounds
  conditions := original.conditions
  isExact := replacement.isExact
  error_zero := replacement.error_zero
  produced env h := by
    obtain ⟨P, S, J, hp⟩ := replacement.produced env (admission env h)
    exact ⟨P, S, J, by simpa only [scope, records, lower, upper] using hp⟩

theorem replaceBounds_bounds {ctx sf tf s0 r0 off src target}
    (original replacement : Draft ctx sf tf s0 r0 off src target)
    (scope : replacement.after = original.after)
    (records : replacement.records = original.records)
    (lower : replacement.lo = original.lo) (upper : replacement.hi = original.hi)
    (admission : ∀ env, original.conditions env → replacement.conditions env) :
    (replaceBounds original replacement scope records lower upper admission).bounds =
      replacement.bounds := rfl

theorem replaceBounds_conditions {ctx sf tf s0 r0 off src target}
    (original replacement : Draft ctx sf tf s0 r0 off src target)
    (scope : replacement.after = original.after)
    (records : replacement.records = original.records)
    (lower : replacement.lo = original.lo) (upper : replacement.hi = original.hi)
    (admission : ∀ env, original.conditions env → replacement.conditions env) :
    (replaceBounds original replacement scope records lower upper admission).conditions =
      original.conditions := rfl

#verify_clean replaceBounds
#verify_clean replaceBounds_bounds
#verify_clean replaceBounds_conditions

end FormalRV.QParamSpecPPM.CitedPacketDraft
