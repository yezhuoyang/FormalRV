/-
  FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.DeferredMeasureLoop4
  ==============================================================================
  UNIFICATION: loop4's `contigReduceGateCoh` IS an instance of the reusable
  deferred-measurement primitive `coherentClearBit` (`DeferredMeasurePrimitive`).

  This closes the loop on "generalize `contigReduceGateCoh`": the loop4 coherent
  reduce is now literally `coherentClearBit dim reducePreGate flagPos borrowPhaseU`,
  and its crux (`contigReduceGateCoh_perfect`) is the general
  `coherentClearBit_perfect` specialized with `φ := borrowPhase`, `P := borrowPhaseU`.
-/
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.DeferredMeasurePrimitive
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.Loop4CohReduce

namespace FormalRV.Audit.Gidney2025.DeferredMeasure

open FormalRV.Framework
open FormalRV.Audit.Gidney2025.Loop4CohReduce (contigReduceGateCoh reducePreGate)
open FormalRV.Audit.Gidney2025.BorrowPhaseCircuit (borrowPhaseU)

/-- **loop4's coherent reduce IS the reusable primitive.**  `contigReduceGateCoh` is
    definitionally `coherentClearBit` applied to the loop4 reversible prefix `reducePreGate`,
    the borrow flag `flagPos`, and the concrete deferred phaseup `borrowPhaseU`.  So loop4 is
    now "wired through" the general deferred-measurement primitive. -/
theorem contigReduceGateCoh_is_coherentClearBit
    (dim accBase addBase flagPos tPos cmpBase cadBase n trunc : Nat) :
    contigReduceGateCoh dim accBase addBase flagPos tPos cmpBase cadBase n trunc
      = coherentClearBit dim (reducePreGate accBase addBase flagPos n trunc) flagPos
          (borrowPhaseU dim accBase tPos cmpBase cadBase n trunc) :=
  rfl

end FormalRV.Audit.Gidney2025.DeferredMeasure

/-! ## Verification gate. -/
#verify_clean FormalRV.Audit.Gidney2025.DeferredMeasure.contigReduceGateCoh_is_coherentClearBit
