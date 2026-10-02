import FormalRV.QParamQEC.Syntax

/-! Exact QEC guard passed to Rules2.lower by guard_read.ml.
The exporter and source/output association remain a trusted boundary. -/

namespace FormalRV.Examples.GuardedInstrument.GuardValidationInput

def source : FormalRV.QParamQEC.Syntax.Prog :=
  (.guard [(.bits .cRec { lo := (.lit 0), hi := (.lit 0) } 0),
    (.bits .cRec { lo := (.lit 0), hi := (.lit 1) } 0)]
    (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 1), hi := (.lit 2) })))))

end FormalRV.Examples.GuardedInstrument.GuardValidationInput
