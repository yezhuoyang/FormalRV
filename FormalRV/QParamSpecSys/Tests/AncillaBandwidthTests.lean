import FormalRV.QParamSpecSys.Services.AncillaBandwidth

namespace FormalRV.QParamSpecSys.AncillaBandwidthTests

open FormalRV.System.SysProg MachineContract VerifiedResources

private def env : String → Nat := fun _ ↦ 0
private def timing : SysParams := ⟨25, 50, 550, 1000, 1000, 1000, 1000, 25⟩
private def supply : Supply := ⟨100, 2, 2, 2, 100, 100, 10⟩

private def request (count base start : Nat) : SysOp :=
  { kind := .requestAncilla (.lit count), qubits := [Site.ancAt (.lit base)]
    startAt := ⟨.lit start, .ns⟩ }

private def release (count base start : Nat) : SysOp :=
  { request count base start with kind := .releaseAncilla (.lit count) }

private def program (ops : List SysOp) : SysProg :=
  ops.foldr (fun op rest ↦ .seq (.op op) rest) .skip

private def accepted (bandwidth : Nat) (ops : List SysOp) : Bool :=
  (certify timing env { supply with ancillaQubitsPerUs := bandwidth } [] 0 (program ops)).isSome

theorem exact_capacity_accepts :
    accepted 10 [request 10 0 0, release 10 0 1000] = true := by decide +kernel

theorem oversized_batch_refused :
    accepted 10 [request 11 0 0, release 11 0 1000] = false := by decide +kernel

theorem overlapping_disjoint_requests_refused :
    accepted 10 [request 6 0 0, request 5 6 500,
      release 6 0 1000, release 5 6 1500] = false := by decide +kernel

theorem overlapping_at_sum_accepts :
    accepted 11 [request 6 0 0, request 5 6 500,
      release 6 0 1000, release 5 6 1500] = true := by decide +kernel

theorem adjacent_reuse_accepts :
    accepted 10 [request 10 0 0, release 10 0 1000,
      request 10 0 1000, release 10 0 2000] = true := by decide +kernel

theorem zero_bandwidth_refuses_preparation :
    accepted 0 [request 1 0 0, release 1 0 1000] = false := by decide +kernel

theorem zero_bandwidth_allows_no_preparation : accepted 0 [] = true := by decide +kernel

theorem fractional_rate_rounds_up :
    weight { timing with resetNs := 3000 } env .ancilla (request 10 0 0) = 4 := by decide

private def factory : FactoryFootprint := ⟨0, 1, 11, 1000, ⟨0, 0, 0, 0⟩⟩
private def magic : SysOp :=
  { kind := .requestMagic 0, qubits := [Site.ancAt (.lit 0)]
    work := [⟨.anc, .lit 1, some (.lit 11), none⟩], startAt := ⟨.lit 1000, .ns⟩ }
private def factoryProgram :=
  program [request 1 0 0, magic, release 11 1 2000, release 1 0 2000]

theorem workspace_cannot_bypass_preparation :
    (certify timing env supply [factory] 0 factoryProgram).isSome = false := by decide +kernel

theorem workspace_provision_accepts :
    (certify timing env { supply with ancillaQubitsPerUs := 11 } [factory]
      0 factoryProgram).isSome = true := by decide +kernel

theorem output_not_double_charged : preparedQubits env magic = 11 := by decide

private def traffic (bits base start : Nat) : SysOp :=
  { kind := .decodeSyndrome (.lit 1), qubits := [], startAt := ⟨.lit start, .ns⟩
    reads := [⟨.lit base, .lit (base + bits - 1), .syndrome⟩] }

theorem classical_overlap_also_sums :
    check timing env { supply with classicalBitsPerUs := 10 } 0
      [traffic 6 0 0, traffic 5 6 500] = false := by decide

theorem classical_adjacent_requests_fit :
    check timing env { supply with classicalBitsPerUs := 10 } 0
      [traffic 6 0 0, traffic 5 6 1000] = true := by decide

private def route (count base start : Nat) : SysOp :=
  { kind := .route, startAt := ⟨.lit start, .ns⟩
    qubits := [⟨.data, .lit base, some (.lit (base + count - 1)), none⟩] }

theorem routing_overlap_also_sums :
    check timing env { supply with routedQubitsPerUs := 10 } 11
      [route 6 0 0, route 5 6 500] = false := by decide

theorem routing_adjacent_requests_fit :
    check timing env { supply with routedQubitsPerUs := 10 } 11
      [route 6 0 0, route 5 6 1000] = true := by decide

theorem missing_bandwidth_refused :
    (supplyOf [("qubits", 100), ("factories", 2), ("max_parallel_gates", 2),
      ("decoders", 2), ("classical_data_bandwidth", 100), ("qubit_routing_bandwidth", 100)]) =
      .error "machine supply is missing: ancilla_bandwidth" := by decide

#verify_clean exact_capacity_accepts
#verify_clean oversized_batch_refused
#verify_clean overlapping_disjoint_requests_refused
#verify_clean overlapping_at_sum_accepts
#verify_clean adjacent_reuse_accepts
#verify_clean zero_bandwidth_refuses_preparation
#verify_clean zero_bandwidth_allows_no_preparation
#verify_clean fractional_rate_rounds_up
#verify_clean workspace_cannot_bypass_preparation
#verify_clean workspace_provision_accepts
#verify_clean output_not_double_charged
#verify_clean classical_overlap_also_sums
#verify_clean classical_adjacent_requests_fit
#verify_clean routing_overlap_also_sums
#verify_clean routing_adjacent_requests_fit
#verify_clean missing_bandwidth_refused

end FormalRV.QParamSpecSys.AncillaBandwidthTests
