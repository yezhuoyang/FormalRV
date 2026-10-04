import FormalRV.QParamSpecSys.Certificate.VerifiedResources

/-!
Adversarial controls for factory services inside the existing resource certificate.

The small authored contracts below are test assumptions, not measured factory implementations.
All admission controls call `certify`: demand accounting cannot pass independently of allocation,
record provenance, release readiness or contract selection. Exact required-supply checks also
detect double-counting, while undersupply controls detect dropped or max-combined reservations.
-/

namespace FormalRV.QParamSpecSys.VerifiedResources.FactoryServicesTests

open FormalRV.System.SysProg FormalRV.QEC.Parametric

private def env : String → Nat := fun _ ↦ 0

private def timing : SysParams := ⟨2, 2, 1, 1, 1, 2, 10, 1⟩

private def factory : FactoryFootprint :=
  { state := 0, outputQubits := 1, workspaceQubits := 2, minimumLatencyNs := 10
    services := ⟨3, 2, 5, 7⟩ }

private def supply : MachineContract.Supply := ⟨4, 1, 4, 2, 5, 7, 1000⟩

private def op (kind : SysOpKind) (time : Nat) (qubits : List Site) : SysOp :=
  { kind, startAt := ⟨.lit time, .ns⟩, qubits }

private def ancilla (index : Nat) : Site := Site.ancAt (.lit index)

private def workspace (base : Nat) : Site := ⟨.anc, .lit base, some (.lit (base + 1)), none⟩

private def allocate (count base time : Nat) : SysOp :=
  op (.requestAncilla (.lit count)) time [ancilla base]

private def release (count base time : Nat) : SysOp :=
  op (.releaseAncilla (.lit count)) time [ancilla base]

private def magic (state port workBase time : Nat) : SysOp :=
  { op (.requestMagic state) time [ancilla port] with work := [workspace workBase] }

private def hadamard (time : Nat) : SysOp := op (.gate1q 0) time [Site.dataAt (.lit 0)]

private def program (ops : List SysOp) : SysProg :=
  ops.foldr (fun instruction rest ↦ .seq (.op instruction) rest) .skip

private def accepted (machine : MachineContract.Supply) (contracts : List FactoryFootprint)
    (ops : List SysOp) (params : SysParams := timing) : Bool :=
  (certify params env machine contracts 1 (program ops)).isSome

private def oneFactory (state : Nat) : List SysOp :=
  [allocate 1 0 0, magic state 0 1 1, hadamard 1, release 2 1 11, release 1 0 11]

/-- Three internal gates and one simultaneous ordinary gate reserve four shared gate lanes. -/
theorem one_factory_and_gate_accept : accepted supply [factory] (oneFactory 0) = true := by decide

theorem ordinary_gate_demand_is_added :
    accepted { supply with gates := 3 } [factory] (oneFactory 0) = false := by decide

theorem internal_decoder_limit_is_enforced :
    accepted { supply with decoders := 1 } [factory] (oneFactory 0) = false := by decide

theorem internal_classical_limit_is_enforced :
    accepted { supply with classicalBitsPerUs := 4 } [factory] (oneFactory 0) = false := by decide

theorem internal_routing_limit_is_enforced :
    accepted { supply with routedQubitsPerUs := 6 } [factory] (oneFactory 0) = false := by decide

theorem factory_slot_is_still_required :
    accepted { supply with factories := 0 } [factory] (oneFactory 0) = false := by decide

theorem factory_workspace_is_still_in_qubit_peak :
    accepted { supply with qubits := 3 } [factory] (oneFactory 0) = false := by decide

/-- Exact provision proves the additional service function reaches every inferred capacity axis. -/
theorem one_factory_exact_requirement :
    MachineContract.requiredSupply timing env 4 (oneFactory 0) (factoryDemand [factory]) =
      supply := by decide

theorem minimum_latency_cannot_be_shortened :
    accepted supply [{ factory with minimumLatencyNs := 11 }] (oneFactory 0) = false := by decide

theorem zero_minimum_latency_is_not_a_contract :
    accepted supply [{ factory with minimumLatencyNs := 0 }] (oneFactory 0) = false := by decide

/-- A minimum is a lower bound. Extra hold does not reduce the reserved service rate. -/
theorem smaller_positive_minimum_accepts :
    accepted supply [{ factory with minimumLatencyNs := 9 }] (oneFactory 0) = true := by decide

theorem missing_factory_contract_is_refused :
    accepted supply [] (oneFactory 0) = false := by decide

theorem duplicate_matching_factory_contract_is_refused :
    accepted supply [factory, factory] (oneFactory 0) = false := by decide

theorem wrong_species_contract_is_refused :
    accepted supply [{ factory with state := 1 }] (oneFactory 0) = false := by decide

theorem insufficient_workspace_is_refused :
    accepted supply [{ factory with workspaceQubits := 3 }] (oneFactory 0) = false := by decide

theorem wrong_output_port_width_is_refused :
    accepted supply [{ factory with outputQubits := 2 }] (oneFactory 0) = false := by decide

private def otherFactory : FactoryFootprint :=
  { factory with state := 1, services := ⟨8, 1, 2, 3⟩ }

private def otherSupply : MachineContract.Supply := ⟨4, 1, 9, 1, 2, 3, 10000⟩

theorem each_species_selects_its_own_contract :
    accepted otherSupply [factory, otherFactory] (oneFactory 1) = true := by decide

theorem selecting_the_first_contract_would_undercharge :
    accepted { otherSupply with gates := 8 } [factory, otherFactory] (oneFactory 1) = false := by
  decide

private def overlapping : List SysOp :=
  [allocate 2 0 0, magic 0 0 2 1, magic 0 1 4 1, hadamard 1,
    release 4 2 11, release 2 0 11]

private def overlapSupply : MachineContract.Supply := ⟨7, 2, 7, 4, 10, 14, 2000⟩

theorem concurrent_productions_accept_at_sum :
    accepted overlapSupply [factory] overlapping = true := by decide

theorem concurrent_productions_require_sum :
    MachineContract.requiredSupply timing env 7 overlapping (factoryDemand [factory]) =
      overlapSupply := by decide

theorem simultaneous_factories_cannot_share_one_slot :
    accepted { overlapSupply with factories := 1 } [factory] overlapping = false := by decide

theorem simultaneous_internal_gates_are_not_max_combined :
    accepted { overlapSupply with gates := 6 } [factory] overlapping = false := by decide

theorem simultaneous_internal_decoders_are_not_max_combined :
    accepted { overlapSupply with decoders := 3 } [factory] overlapping = false := by decide

theorem simultaneous_internal_classical_rates_are_added :
    accepted { overlapSupply with classicalBitsPerUs := 9 } [factory] overlapping = false := by
  decide

theorem simultaneous_internal_routing_rates_are_added :
    accepted { overlapSupply with routedQubitsPerUs := 13 } [factory] overlapping = false := by
  decide

private def adjacent (workspaceRelease : Nat) : List SysOp :=
  [allocate 2 0 0, magic 0 0 2 1, release 2 2 workspaceRelease,
    magic 0 1 2 11, hadamard 11, release 4 0 21]

/-- Internal service windows are half-open, but reusing workspace requires its explicit release. -/
theorem completion_boundary_reuses_services_and_released_workspace :
    accepted { supply with qubits := 5, ancillaQubitsPerUs := 2000 }
      [factory] (adjacent 11) = true := by decide

theorem completion_boundary_does_not_double_factory_services :
    MachineContract.requiredSupply timing env 5 (adjacent 11) (factoryDemand [factory]) =
      { supply with qubits := 5, ancillaQubitsPerUs := 2000 } := by decide

theorem workspace_release_before_completion_is_refused :
    accepted { supply with qubits := 5, ancillaQubitsPerUs := 2000 }
      [factory] (adjacent 10) = false := by decide

theorem completed_production_does_not_implicitly_free_workspace :
    accepted { supply with qubits := 5, ancillaQubitsPerUs := 2000 } [factory]
      [allocate 2 0 0, magic 0 0 2 1, magic 0 1 2 11, hadamard 11,
        release 4 0 21] = false := by decide

private def explicitZero : FactoryFootprint := { factory with services := ⟨0, 0, 0, 0⟩ }

/-- Explicitly zero internals still require the primitive factory slot and physical qubits. -/
theorem explicitly_zero_services_are_visible_assumptions :
    accepted ⟨4, 1, 1, 0, 0, 0, 1000⟩ [explicitZero] (oneFactory 0) = true := by decide

theorem zero_internal_profile_does_not_erase_factory_slot :
    accepted ⟨4, 0, 1, 0, 0, 0, 1000⟩ [explicitZero] (oneFactory 0) = false := by decide

private def record (reg : CReg) : RecordBand := ⟨.lit 0, .lit 0, reg⟩

private def measurement (reg : CReg) : SysOp :=
  { op (.measure 1) 0 [Site.dataAt (.lit 0)] with writes := [record reg] }

private def readTraffic : List SysOp :=
  [allocate 1 0 0, measurement .c,
    { magic 0 0 1 1000 with reads := [record .c] }, release 2 1 1010, release 1 0 1010]

private def trafficSupply : MachineContract.Supply := ⟨4, 1, 3, 2, 105, 7, 10000⟩

/-- One printed bit over 10ns reserves 100 bits/us, in addition to five internal bits/us. -/
theorem printed_factory_reads_are_added_once :
    accepted trafficSupply [factory] readTraffic { timing with measureNs := 1000 } = true := by
  decide

theorem printed_factory_reads_cannot_be_absorbed_into_internal_rate :
    accepted { trafficSupply with classicalBitsPerUs := 104 } [factory] readTraffic
      { timing with measureNs := 1000 } = false := by decide

private def withDecoder : List SysOp :=
  [allocate 1 0 0, measurement .syndrome, magic 0 0 1 1,
    { op (.decodeSyndrome (.lit 1)) 1 [] with reads := [record .syndrome] },
    release 2 1 11, release 1 0 11]

theorem ordinary_decoder_shares_capacity_with_internal_decoders :
    accepted ⟨4, 1, 3, 3, 1000, 7, 1000⟩ [factory] withDecoder = true := by decide

theorem ordinary_decoder_cannot_hide_behind_internal_decoders :
    accepted ⟨4, 1, 3, 2, 1000, 7, 1000⟩ [factory] withDecoder = false := by decide

private def withRoute : List SysOp :=
  [allocate 1 0 0, allocate 1 3 0, magic 0 0 1 1,
    op .route 1 [Site.dataAt (.lit 0), ancilla 3], release 4 0 11]

theorem ordinary_routing_shares_capacity_with_internal_routing :
    accepted ⟨5, 1, 3, 2, 5, 2007, 2000⟩ [factory] withRoute = true := by decide

theorem ordinary_routing_cannot_hide_behind_internal_routing :
    accepted ⟨5, 1, 3, 2, 5, 2006, 2000⟩ [factory] withRoute = false := by decide

#verify_clean one_factory_and_gate_accept
#verify_clean ordinary_gate_demand_is_added
#verify_clean internal_decoder_limit_is_enforced
#verify_clean internal_classical_limit_is_enforced
#verify_clean internal_routing_limit_is_enforced
#verify_clean factory_slot_is_still_required
#verify_clean factory_workspace_is_still_in_qubit_peak
#verify_clean one_factory_exact_requirement
#verify_clean minimum_latency_cannot_be_shortened
#verify_clean zero_minimum_latency_is_not_a_contract
#verify_clean smaller_positive_minimum_accepts
#verify_clean missing_factory_contract_is_refused
#verify_clean duplicate_matching_factory_contract_is_refused
#verify_clean wrong_species_contract_is_refused
#verify_clean insufficient_workspace_is_refused
#verify_clean wrong_output_port_width_is_refused
#verify_clean each_species_selects_its_own_contract
#verify_clean selecting_the_first_contract_would_undercharge
#verify_clean concurrent_productions_accept_at_sum
#verify_clean concurrent_productions_require_sum
#verify_clean simultaneous_factories_cannot_share_one_slot
#verify_clean simultaneous_internal_gates_are_not_max_combined
#verify_clean simultaneous_internal_decoders_are_not_max_combined
#verify_clean simultaneous_internal_classical_rates_are_added
#verify_clean simultaneous_internal_routing_rates_are_added
#verify_clean completion_boundary_reuses_services_and_released_workspace
#verify_clean completion_boundary_does_not_double_factory_services
#verify_clean workspace_release_before_completion_is_refused
#verify_clean completed_production_does_not_implicitly_free_workspace
#verify_clean explicitly_zero_services_are_visible_assumptions
#verify_clean zero_internal_profile_does_not_erase_factory_slot
#verify_clean printed_factory_reads_are_added_once
#verify_clean printed_factory_reads_cannot_be_absorbed_into_internal_rate
#verify_clean ordinary_decoder_shares_capacity_with_internal_decoders
#verify_clean ordinary_decoder_cannot_hide_behind_internal_decoders
#verify_clean ordinary_routing_shares_capacity_with_internal_routing
#verify_clean ordinary_routing_cannot_hide_behind_internal_routing

end FormalRV.QParamSpecSys.VerifiedResources.FactoryServicesTests
