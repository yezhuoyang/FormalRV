import FormalRV.QParamSpecPPM.CitedCallDraft
import FormalRV.QParamSpecPPM.CitedBackwardDraft

/-! Retained descending certificates can participate in forward structural composition.
All conditions, cursor effects and error/amplification bounds are preserved literally. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedCallDraft

def ofBackward {ctx sf tf s0 r0 off src target}
    (d : CitedBackwardDraft.Draft ctx sf tf s0 r0 off src target) :
    Draft ctx sf tf s0 r0 off src target where
  after := d.after
  records := d.records
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  checked env h := by
    obtain ⟨P, S, J, packet⟩ := d.produced env h
    exact CitedCallProducer.Checked.backward packet

theorem ofBackward_bounds {ctx sf tf s0 r0 off src target}
    (d : CitedBackwardDraft.Draft ctx sf tf s0 r0 off src target) :
    (ofBackward d).bounds = d.bounds := rfl

theorem ofBackward_conditions {ctx sf tf s0 r0 off src target}
    (d : CitedBackwardDraft.Draft ctx sf tf s0 r0 off src target) :
    (ofBackward d).conditions = d.conditions := rfl

#verify_clean ofBackward
#verify_clean ofBackward_bounds
#verify_clean ofBackward_conditions

end FormalRV.QParamSpecPPM.CitedCallDraft
