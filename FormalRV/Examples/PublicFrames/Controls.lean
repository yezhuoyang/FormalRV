import FormalRV.Examples.PublicFrames.Resources

namespace FormalRV.Examples.PublicFrames
open FormalRV.QParamSpecSys

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def insufficientSupplies : List MachineContract.Supply :=
  [{ Parallel.supply with qubits := 3 },
   { Parallel.supply with decoders := 1 },
   { Parallel.supply with gates := 1 },
   { Parallel.supply with classicalBitsPerUs := 39 },
   { Parallel.supply with routedQubitsPerUs := 7 },
   { Parallel.supply with ancillaQubitsPerUs := 3 }]

/-- All six used capacities are material obligations, including complete opaque call profiles. -/
theorem insufficient_capacity_refused (supply : MachineContract.Supply)
    (member : supply ∈ insufficientSupplies) :
    (SourceServices.certify 64 Parallel.timing (VerifiedResources.factoryDemand Parallel.factories)
      Parallel.specFields supply Parallel.program).isNone = true := by
  have all : insufficientSupplies.all (fun s ↦
      (SourceServices.certify 64 Parallel.timing
        (VerifiedResources.factoryDemand Parallel.factories)
        Parallel.specFields s Parallel.program).isNone) = true := by decide +kernel
  exact List.all_eq_true.mp all supply member

#verify_clean insufficient_capacity_refused

end FormalRV.Examples.PublicFrames
