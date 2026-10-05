# Shared service ports: eliminate duplicated shape facts

This implements the resource-first plan's R1/R3 goals. The design starts from the real factory
and decoder builders, where separately maintained counts could disagree with emitted operands.

## The common abstraction now in use

`compiler/lib/service_ports.mli` exposes an abstract payload with separate `bits` and `qubits`
types. Its constructors own the addresses and derive the width; callers cannot update a cached
width independently. Concatenation preserves both port order and the sum of widths.

- Factory lowering constructs its physical output payload first. `Factory_decl.admit_request`
  checks its width against the contract and returns the same payload for emission. It no longer
  receives a separate caller-supplied output size in the production path.
- Authored and contracted-maintenance decoders use a bit payload. The shared `coupled_decode`
  builder derives transfer charging and emitted reads from that same value. Adding flags to the
  payload necessarily adds their width to the charged input. Bits cannot be passed to the qubit
  factory interface, nor qubits to the decoder interface.
- `half_open_width` checks for provably reversed endpoints before natural subtraction erases
  the evidence. Allocation, prepared-state bands, extraction, surgery size checks, magic
  destinations, rotation workspace and authored decoder input use this common check.

Do not impose one universal `input bits = rounds × code checks` formula: logical readout,
seam readout, block checks and implementation flag records have different shapes. Their
producer-selected port bundle is the common truth; multiplicity is a separate contract.

## Guarantees and their boundaries

`FormalRV/Compile/ServicePorts.lean` proves for every parameter environment that the constructed
payload width equals its enumerated footprint, for both bits and qubits. The encoding theorems
connect that footprint to actual system record/site ranges, including zero-sized spans.
The same exact-size admission theorem applies to either unit. Concatenation adds widths, and
the decoder transfer bound covers every encoded record, including appended flags.

These are constructor semantics, not a proof of arbitrary OCaml execution or normalization.
The native exact-size check uses the existing symbolic normalizer; its end-to-end connection
remains subject to the existing artifact checks. Unknown symbolic endpoint order still requires
a certificate/domain premise. The range check rejects static contradictions; it does not turn
an unknown order into a proved order. Equal widths also do not establish disjointness or readiness.

The native AST remains available for deliberate mutation tests and untrusted input. The typed
boundary protects migrated compiler builders; independent whole-file checking remains necessary.

## Other bug categories and the appropriate shared boundary

| Category | Invariant | Shared mechanism / current status |
| --- | --- | --- |
| Shape and units | Required width matches the emitted payload, in the right unit | New typed service payloads; factory and coupled decoder builders migrated |
| Producer/consumer identity | The consumer reads the producer's exact ports, including flags | Existing addressed-extraction matching and protocol checks; packet composition now supplies the complete decoder input |
| Allocation and lifetime | Ports belong to the right allocation and do not overlap live storage | Existing allocation/port-bound and lifetime certificates; size equality alone is insufficient |
| Control and parameters | Loops/calls preserve multiplicity, scope, substitution and reservations | Existing native plan checks; general relocation/composition remains open |
| Service implementation | Workspace, minimum latency and internal demand come from one contract | Factory now uses an abstract canonical contract: schema, admission, scheduling and emitted fields share one value. Symbolic extraction contracts remain a separate migration |

Reuse these boundaries rather than adding another per-opcode counting algorithm. Future
migrations should change actual production constructors and retain independent negative controls.
This table is not a new list of proof-only milestones.

The factory migration is described in [the canonical contract checkpoint](../../docs/history/compile/CANONICAL_CONTRACT_CHECKPOINT.md).
The reusable `Contract_fields` schema owns names and dimensions, requires every field exactly
once, normalizes units, and derives printing from the checked values. `Factory_decl.t` is
abstract: callers cannot independently replace its declaration or workspace metadata.
`CanonicalFactoryContract.lean` proves the corresponding semantic field protocol retains all
factory quantities. Actual OCaml output is independently read in `CanonicalContractAudit.lean`;
this is not a proof of the general OCaml/text parser boundary.

## Bugs and evidence from this change

Actual pre-fix files in `Examples/DeliveryPorts/DecoderBefore` demonstrate:

1. A decoder for `[3,2)` vanished as `skip`.
2. A decoder for `[n+1,n)` became a zero-trip loop for every natural n.
3. Missing input produced a decoder with no reads.

The shared boundary refuses those cases before clock or pending-input mutation. Empty but
well-formed `[x,x)` input remains supported. Allocation checks now likewise reject the same
literal and symbolic reversals before changing allocation state.

`ServicePortsAudit.lean` checks the saved omission and missing-input outputs; it reuses the
existing protocol checker to reject the decoder with no reads. The symbolic theorem checks
the actual printed trip-count expression for all n, without claiming a parsed QEC simulation.
The native `service_ports` test exercises the public compiler and shared constructors.

Validation targets: service ports, factory output/latency, contracted extraction/maintenance/
addressed extraction, sized decode, delivery extents, magic scope, surgery semantics, atomic
decode and decode batching. Regenerate DeliveryPorts and ContractedExtraction artifacts and
compare against the saved, independently checked inputs. Relevant logs are
`compiler/_scratch/service-ports-final-native.log` and `service-ports-final-lean.log`.

All 12 selected native suites passed. All 23 regenerated artifacts match after refreshing two
stale Lean source fixtures (`AddressedSource` and `MaintenanceSource`) to the earlier native
header fix: three declared data blocks must remain three in `tQubits`. Emitted QEC/system
programs did not change. The regenerated fixture audits are checked separately in
`compiler/_scratch/service-ports-regenerated-lean.log`; artifact comparisons are recorded in
`compiler/_scratch/service-ports-artifacts-result.log`.
