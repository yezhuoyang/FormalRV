import FormalRV.QParamSpecSys.Parametric.ParametricCallBuilder

/-! Join per-call symbolic admission to the existing strict physical certificate. The mixed
ordering proof constructs the lifetime run. All six service capacities and all protocol,
factory, supported-instruction and ownership checks remain required for the same schedule.
-/
namespace FormalRV.QParamSpecSys.ParametricCallAssembly
open FormalRV.System.SysProg Materialize SourceServices GadgetServices CallPlanAssembly
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {specs : Specifications} {factories : List VerifiedResources.FactoryFootprint}
  {locals : Bindings} {active : List String} {offset : Nat} {program : SysProg}

/-- Full machine admission follows from local proofs and a generated ordering plan, without
executing the flattened global lifetime interpreter again. Protocol evidence is independent. -/
theorem Block.verified_from_plan
    (block : Block timing gadgets globals specs (VerifiedResources.factoryDemand factories)
      locals active offset program)
    (supply : MachineContract.Supply) (dataWidth limit : Nat)
    (built : Built timing (envOf globals) limit []
      (CallMemory.initial (VerifiedResources.dataInputs dataWidth)) 0 block.events)
    (finished : built.final = []) (dataRoom : dataWidth ≤ limit) (room : limit ≤ supply.qubits)
    (returned : VerifiedResources.closed built.after.outside = true)
    (admitted : ReservationAdmission.fits block.groups (MachineContract.capacity supply) = true)
    (supported : (block.events.flatMap Event.ops).all
      (VerifiedResources.supported (envOf globals)) = true)
    (factoryFits : (block.events.flatMap Event.ops).all
      (VerifiedResources.factoryFits timing (envOf globals) factories) = true)
    (timed : (block.events.flatMap Event.ops).all
      (MachineContract.timed timing (envOf globals)) = true)
    (protocol : (Protocol.check timing (envOf globals) []
      (asProgram (block.events.flatMap Event.ops))).isSome = true) :
    ∃ cert : VerifiedResources.Certificate timing (envOf globals) supply factories dataWidth
        (asProgram (block.events.flatMap Event.ops)),
      cert.ops = block.events.flatMap Event.ops ∧ cert.ledger.peak ≤ limit := by
  obtain ⟨ledger, ran, peak, keys, _⟩ :=
    built.from_initial finished (VerifiedResources.dataInputs_unique dataWidth)
  have bound : ledger.peak ≤ limit := by
    simpa only [VerifiedResources.dataInputs, List.length_map, List.length_range,
      max_eq_right dataRoom] using peak
  exact ⟨{
    ops := block.events.flatMap Event.ops
    exactTrace := flatten_asProgram _
    supportedTrace := supported
    factoryContracts := factoryFits
    ledger := ledger
    lifetime := ran
    protocol := protocol
    returned := closed_of_keys keys returned
    capacity := block.machine_check supply ledger.peak (bound.trans room) admitted timed },
    rfl, bound⟩

#verify_clean Block.verified_from_plan
end FormalRV.QParamSpecSys.ParametricCallAssembly
