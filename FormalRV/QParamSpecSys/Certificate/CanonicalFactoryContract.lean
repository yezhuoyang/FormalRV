import FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec

/-!
# Canonical field representation of a factory footprint

This module gives one canonical field representation, `fields`, for the factory footprint. This is the
semantic field protocol used by the resource reader (`read_fields`, `fields_determine_contract`); text
parsing is a separate boundary. All resource fields are kept, including explicit zeros and internal
service reservations.
-/
namespace FormalRV.QParamSpecSys.CanonicalFactoryContract

open VerifiedResources AuthoredResourceSpec

def fields (factory : FactoryFootprint) : List (String × Nat) :=
  [("factory_output_qubits", factory.outputQubits),
   ("factory_workspace_qubits", factory.workspaceQubits),
   ("factory_latency_ns", factory.minimumLatencyNs),
   ("factory_gates", factory.services.gates),
   ("factory_decoders", factory.services.decoders),
   ("factory_classical_bits_us", factory.services.classicalBitsPerUs),
   ("factory_routing_qubits_us", factory.services.routedQubitsPerUs)]

/-- Re-reading canonical fields recovers every quantity for the selected species. -/
theorem read_fields (factory : FactoryFootprint) :
    readFactory (fields factory) factory.state = some factory := by
  cases factory with
  | mk state output workspace latency services =>
    cases services
    rfl

/-- For the same species, equal canonical fields cannot conceal different service demand. -/
theorem fields_determine_contract (a b : FactoryFootprint) (species : a.state = b.state)
    (same : fields a = fields b) : a = b := by
  apply Option.some.inj
  rw [← read_fields a, ← read_fields b, same, species]

#verify_clean read_fields
#verify_clean fields_determine_contract

end FormalRV.QParamSpecSys.CanonicalFactoryContract
