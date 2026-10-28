# Quantum register layouts and observation charts

[Compiler proofs](../README.md) · [Conventions](../../../docs/reference/CONVENTIONS.md)

This folder builds the quantum register a compiled program runs on from the declared code, the
virtual placement, the block inventory and the current source bindings, and proves how that
register is observed as the source register. Partial trace and operator transport depend on the
selected source wires, not on the spectator coordinates (`WireObservationChart`,
`WireObservationOperators`). An unbound source slot never acquires a default physical address; it
is initialized to zero. Magic-state delivery is generated from the emitted band and the actual
virtual placement (`EmittedSignedDelivery`), with no caller-supplied permutation, encoder matrix or
delivery equation. The modules build on `CodeBlock`, `Preparation`, `Execution` and `Code`;
`FileCertificate`, `Injection` and the `Passes` certification, encoding and register modules
consume them.

| Folder | Subject | Main modules |
|---|---|---|
| [Block/](Block/) | Uniform code-block families flattened into the compiler's little-endian register (block i on bits [width·i, width·(i+1))), whole-block reordering, and the operators and checks of the composed encoder. | [BlockRegister](Block/BlockRegister.lean), [BlockRegisterOperators](Block/BlockRegisterOperators.lean), [BlockObservation](Block/BlockObservation.lean), [BlockFamilyPermutation](Block/BlockFamilyPermutation.lean) |
| [Cursor/](Cursor/) | The register and observation generated from the actual cursor's partial source bindings: declared input, freshness, rebinding after a preparation, and the canonical source actions and preparation that the generated replay implements. | [CursorRegister](Cursor/CursorRegister.lean), [CursorRebinding](Cursor/CursorRebinding.lean), [CursorPreparationQuantum](Cursor/CursorPreparationQuantum.lean), [CursorOrdinarySemantics](Cursor/CursorOrdinarySemantics.lean) |
| [Disjoint/](Disjoint/) | A common register decomposition from two disjoint injective wire selections, and the quantum reset it implements after a source port is rebound. | [DisjointLogicalSelection](Disjoint/DisjointLogicalSelection.lean), [DisjointLogicalChart](Disjoint/DisjointLogicalChart.lean), [DisjointRebindingQuantum](Disjoint/DisjointRebindingQuantum.lean) |
| [Encoded/](Encoded/) | Encoded reset and rebinding: resetting a resource commutes with the encoder of the other blocks, for codes with any number of logical qubits. | [EncodedResourceReset](Encoded/EncodedResourceReset.lean), [EncodedBlockReset](Encoded/EncodedBlockReset.lean), [EncodedActiveReset](Encoded/EncodedActiveReset.lean) |
| [Inventory/](Inventory/) | Registers, logical layouts, resource charts and signed delivery generated from the declared code and the actual block inventory; the regrouped physical resource is the emitted band, bit for bit. | [InventoryRegister](Inventory/InventoryRegister.lean), [InventoryLogicalLayout](Inventory/InventoryLogicalLayout.lean), [InventoryResourceChart](Inventory/InventoryResourceChart.lean), [InventorySignedDelivery](Inventory/InventorySignedDelivery.lean) |
| [Logical/](Logical/) | A logical subsystem split generated from the active wire addresses; observation and reset do not depend on how the unused wires complete the permutation. | [LogicalSubsystem](Logical/LogicalSubsystem.lean), [LogicalSubsystemObservation](Logical/LogicalSubsystemObservation.lean), [LogicalSubsystemActions](Logical/LogicalSubsystemActions.lean) |
| [Partial/](Partial/) | Partial source-to-storage layouts: unbound source slots are absent from the support, are zero-inserted by the observation, and are completed by zero shadows in the partial-trace proofs. | [PartialLogicalLayout](Partial/PartialLogicalLayout.lean), [PartialLogicalObservation](Partial/PartialLogicalObservation.lean), [PartialLogicalInput](Partial/PartialLogicalInput.lean), [PartialLogicalShadowObservation](Partial/PartialLogicalShadowObservation.lean) |
| [Signed/](Signed/) | Signed resource delivery and observation: one-port encoders keep complex amplitudes, logical slot zero of each block is active, and CCZ keeps its entangled three-port ket. | [SignedDelivery](Signed/SignedDelivery.lean), [SignedPlacedDelivery](Signed/SignedPlacedDelivery.lean), [SignedResourceObservation](Signed/SignedResourceObservation.lean), [SignedCCZObservation](Signed/SignedCCZObservation.lean) |

Files here: [WireObservationChart](WireObservationChart.lean) (partial trace depends on the selected wires),
[WireObservationOperators](WireObservationOperators.lean) (charts transport operators),
[VirtualLayout](VirtualLayout.lean) (inventory layout check from injective placement),
[LayoutSearch](LayoutSearch.lean) (exhaustive layout permutation search),
[InitialLogicalLayout](InitialLogicalLayout.lean) (initial source mapping from data blocks),
[FlatAncillaLayout](FlatAncillaLayout.lean) (placement of one-qubit block families),
[PlacedBlockEncoding](PlacedBlockEncoding.lean) (encoders lifted to the addressed interpreter),
[AddressedTensorTransport](AddressedTensorTransport.lean) (padding and permuting an addressed Pauli),
[AmbientCommutation](AmbientCommutation.lean) (placement keeps the signed commutation test),
[AddressedActionComplete](AddressedActionComplete.lean) (action completeness from the code check),
[CanonicalPreparationChart](CanonicalPreparationChart.lean) (bit laws of the source reset partition),
[PreparationLayoutComplete](PreparationLayoutComplete.lean) (delivery layout completeness),
[EmittedSignedDelivery](EmittedSignedDelivery.lean) (delivery from the emitted band),
[ResourceRebinding](ResourceRebinding.lean) (rebinding fresh resource blocks),
[SpectatorReset](SpectatorReset.lean) (reset commutes with a spectator operator).

Check (these modules import every file here):

```sh
lake build FormalRV.Compile.Register.AddressedActionComplete \
  FormalRV.Compile.Register.Cursor.CursorDeclaredInput \
  FormalRV.Compile.Register.Cursor.CursorPreparationReplay \
  FormalRV.Compile.Register.FlatAncillaLayout \
  FormalRV.Compile.Register.InitialLogicalLayout \
  FormalRV.Compile.Register.PreparationLayoutComplete \
  FormalRV.Compile.Register.WireObservationOperators
```
