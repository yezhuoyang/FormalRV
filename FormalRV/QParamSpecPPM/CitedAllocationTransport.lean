import FormalRV.QParamSpecPPM.CitedAllocationSummary

/-! Transport checked allocation syntax while retaining direct cursor metadata. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedAllocationSummary

def Summary.retarget {cfg before a b} (d : Summary cfg before a) (h : a = b) :
    Summary cfg before b where
  circ := d.circ
  after := d.after
  allocation := by
    cases h
    exact d.allocation

#verify_clean Summary.retarget

end FormalRV.QParamSpecPPM.CitedAllocationSummary
