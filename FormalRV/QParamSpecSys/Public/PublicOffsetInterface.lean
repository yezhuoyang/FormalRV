import FormalRV.QParamSpecSys.Commands.GadgetInterfaceSpec
import FormalRV.QParamSpecSys.Public.PublicProtocolContract
import FormalRV.QParamSpecSys.Relocation.RegisterOffset
import FormalRV.QParamSpecSys.SourceAssembly.IdentitySourceSummary

/-! Explicit relocation of the human-visible gadget interface. A register base moves
every borrowed/private/returned identity and every record effect together. Counts and
simultaneous reservations are unchanged; historical private names are not a qubit peak. -/
namespace FormalRV.QParamSpecSys.PublicOffsetInterface
open FormalRV.System.SysProg GadgetInterfaceSpec PublicProtocolContract
set_option autoImplicit false

def declaration (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat)
    (source : Declaration) : Declaration :=
  { source with
    borrows := source.borrows.map (RegisterOffset.site env quantum)
    privateSites := source.privateSites.map (RegisterOffset.site env quantum)
    returns := source.returns.map (RegisterOffset.site env quantum)
    reads := source.reads.map (RegisterOffset.band env classical)
    controls := source.controls.map (RegisterOffset.band env classical)
    writes := source.writes.map (RegisterOffset.band env classical)
    pending := source.pending.map (RegisterOffset.band env classical)
    decodes := source.decodes.map (RegisterOffset.band env classical) }

theorem disjoint_map {α β : Type*} {f : α → β} (injective : Function.Injective f)
    {left right : List α} (saved : List.Disjoint left right) :
    List.Disjoint (left.map f) (right.map f) := by
  intro key first second
  obtain ⟨a, found, rfl⟩ := List.mem_map.mp first
  obtain ⟨b, present, equal⟩ := List.mem_map.mp second
  exact saved found (injective equal ▸ present)

theorem wellFormed {source : Declaration} {env : String → Nat}
    (quantum : Reg → Nat) (classical : CReg → Nat) (saved : WellFormed source env) :
    WellFormed (declaration env quantum classical source) env := by
  let rho := RegisterOffset.frameRenaming quantum classical
  have keys := RegisterOffset.record_keys env quantum classical
  have foot : footprint (declaration env quantum classical source) env =
      (footprint source env).map rho.classical := by
    simp only [footprint, inputs, outputs, declaration, keys, List.map_append, rho]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [inputs, declaration, keys] using saved.inputUnique.map rho.classical_injective
  · simpa only [outputs, declaration, keys] using saved.outputUnique.map rho.classical_injective
  · simpa only [inputs, outputs, declaration, keys] using
      disjoint_map rho.classical_injective saved.freshOutputs
  · simpa only [inputs, declaration, keys] using List.map_subset rho.classical saved.controls
  · rw [foot]
    simpa only [declaration, keys] using List.map_subset rho.classical saved.decodes
  · simpa only [outputs, declaration, keys] using List.map_subset rho.classical saved.pending
  · intro key member
    change key ∈ Protocol.recordKeys env (source.pending.map _) at member
    rw [keys] at member
    obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
    exact (rho.classical_register old).trans (saved.pendingSyndromes old present)
  · simpa only [declaration, keys] using
      disjoint_map rho.classical_injective saved.pendingNotDecoded

theorem memory {source : Declaration} {env : String → Nat} {summary : CallMemory.Summary}
    (quantum : Reg → Nat) (classical : CReg → Nat) (saved : Matches source env summary) :
    Matches (declaration env quantum classical source) env
      (IdentityTransport.frameSummary (RegisterOffset.frameRenaming quantum classical) summary) := by
  refine ⟨?_, ?_, ?_, saved.privateQubits⟩
  · exact (RegisterOffset.keys env quantum classical 1 source.borrows).symm ▸
      saved.borrows.map (RegisterOffset.frameRenaming quantum classical).qubit
  · exact (RegisterOffset.keys env quantum classical 1 source.privateSites).symm ▸
      saved.privateSites.map (RegisterOffset.frameRenaming quantum classical).qubit
  · simpa only [declaration, RegisterOffset.keys env quantum classical,
      IdentityTransport.frameSummary, List.map_map, IdentityTransport.lease, Function.comp_def]
      using saved.returns.map (RegisterOffset.frameRenaming quantum classical).qubit

#verify_clean disjoint_map
#verify_clean wellFormed
#verify_clean memory
end FormalRV.QParamSpecSys.PublicOffsetInterface
