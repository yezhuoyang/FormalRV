# The contract between the system lowering and the resource model

A `.sysprog` listing states every physical action of a program: which qubits it uses, when it starts, how long
it takes, and which decoder, factory or data link serves it. The resource model charges only what the listing
states. This page describes what the lowering of a `.qec` file has to print so that the charge is complete,
which Lean theorems speak about one finished listing, and what stays open. The lowering is the staged compiler
`qec_sys_staged`; [QEC_TO_SYS_PASSES.md](../../docs/design/QEC_TO_SYS_PASSES.md) has all its rules and proofs.

Related pages:

| Subject | Page |
|---|---|
| Machine fields, rates, factory contracts, resource budgets, guards | [MachineSpectable.md](../../MachineSpectable.md) |
| Every physical instruction, its operands and the services it uses | [ftq_vm/README.md](../../ftq_vm/README.md) |
| Certificate commands and the layout of the Lean resource model | [QParamSpecSys](../QParamSpecSys/README.md) |
| Machines of the example listings | [SYSTEM_SPECIFICATIONS.md](../Examples/SYSTEM_SPECIFICATIONS.md) |

## What the lowering prints

A resource that no operation names is not charged. Therefore each action of the `.qec` file becomes operations
that name their qubits, records and services:

| `.qec` action | What the listing contains |
|---|---|
| Allocation, preparation | Physical qubits that are allocated and reset, then the preparation circuit |
| Extraction round | One ancilla per check, a route before each two-qubit gate, the gates in the order of the declared check, the measurement |
| Decoding | A decoder job that reads the records of the rounds. A later operation can use a correction only after the job ends |
| Product measurement | The circuit of the seam checks, then the decoder job of the outcome |
| Magic state | A factory request with its workspace, hold time and output, as the factory contract declares |
| Frame update, guard | A classical read of the decoded record, with latency and bandwidth |
| Idle block | Maintenance rounds and their decoder jobs, inserted by the lowering |
| End of a lifetime | An explicit release after the last use |

`qec_sys_staged` needs a complete machine and has no default values:

```
qec_sys_staged input.qec --machine file.machine --system-spec file.sysspec -o output.sysprog
```

It refuses a program that it cannot lower with these rules: a magic state without a factory contract, a
decoder job without an input record port, an operand that is outside its allocation or cannot be proved
inside, a split without an open merge, and a merge without a descriptor of its circuit.

## Rules for the generated operations

**Decoder jobs.** The records of many rounds may be too large for one job, because the job has to receive them
within the decoder latency. `Decode_batch.rounds_per_job` computes the largest whole number of rounds that
fits, and the lowering splits the rounds it adds into jobs of that size, at least one round each. A decode that
the author wrote as one job is never split; if its input is too large, the job gets an input interval of its own.
[DecodeBatching.lean](../QParamSpecSys/Machine/DecodeBatching.lean) proves the arithmetic: a job fits the rate
(`rate_fits`), the size is the largest that does (`maximal`), and each round belongs to exactly one job
(`unique_batch`).

**Guards.** A guard reads its record when its body is skipped as well. The lowering prints this read as a
`pauli_frame_update` without a target before the guard, so its latency and bandwidth are always charged. The
time and space of the body are reserved in both cases.

**Allocation bounds.** Each allocation stores its base and its width. A later operand has to be a band whose
width is provably at most that width. Two symbolic widths are compared by normal form, never at sample values.
A block that is allocated inside a guard is not available after the guard.

**Loops.** A variable that the lowering introduces has a name that occurs nowhere in the body it wraps. When
the trips of a loop own different qubits or records, the space for one trip is an upper bound over the range.
If no such bound is found, the loop is refused.

**Preparation of $`|Y_+\rangle`$.** The state is a resource that the machine delivers encoded, as it does
$`|T\rangle`$, under the contract `spec factory_y`.

## Service ports

A service has a request size, an output width and a hold time, and these numbers appear in several places: the
declaration, the allocation and the operation. They have to agree.

A factory is declared through `Factory_decl` (`compiler/lib/inputs`). Its type is abstract, so a contract exists
only after its fields were checked, and the lowering compares each request with the contract: the output width and
the hold time have to agree. `Contract_fields` holds the list of fields once, for reading and for printing. Every
field is mandatory and unique.

In Lean, [CanonicalFactoryContract.lean](../QParamSpecSys/Certificate/CanonicalFactoryContract.lean) reads the
printed fields (`read_fields`) and proves that they determine the contract (`fields_determine_contract`).
`Examples/DeliveryPorts/CanonicalContractAudit.lean` applies it to contracts that the OCaml printed.

## Theorems about one listing

**Resources.** A certificate is about the operations of one listing at one parameter point.

| Module of `QParamSpecSys` | What is proved |
|---|---|
| `VerifiedResources` | `certify` returns a certificate for the listing. At every time the qubits in use fit the declared number (`prefix_qubits_fit`), and gates, factories, decoders and data rates fit theirs (`services_fit`) |
| `StructuredResources` | The same for bounded loops and calls, expanded at the point. Guards, recursive calls and unresolved arrays are not supported |
| `ScheduledResources` | The same for a listing that is not in time order. Its operations are sorted, and the order on each qubit and each record is kept (`quantum_order`, `record_order`). The bounds on the services hold for the listing as printed (`raw_services_fit`) |
| `HeaderTiming` | The timing used is that of the listing's machine header: eight fields (`read_sound`, `read_complete`) |
| `MachineContract` | An accepted machine supplies at least the smallest sufficient amount of each service (`accepted_meets_requirement`), and an implementation that stays inside each reservation stays inside the supply (`check_refines_implementation`) |
| `PoolRealization` | A pool of physical qubits can hold all allocations (`certificate_realizes`) exactly when it is at least as large as the computed peak (`certificate_pool_minimal`) |
| `SSA/LifetimeRetirement` | A name that was released is not used again (`certificate_retired`, `released_private`) |

**Meaning.** The modules of `Compile/System` and `Compile/Extraction` recognize a group of operations and prove
which quantum operation it performs. They check one file. They do not say that the compiler always emits such a group.

| Operations | Module | Main theorem |
|---|---|---|
| Direct extraction of signed Pauli checks | `Extraction/SignedExtraction` | `checked_branch`: for every outcome and state, the circuit is the ordered measurement of the declared checks |
| Direct extraction, all rounds | `Extraction/DirectExtraction` | `every_round_measures_input`; the decoder starts after its records (`checked_decoder_after`) |
| Extraction with reordered gates | `Extraction/ScheduledExtraction` | `no_instruction_lost`, `execution_measures_code` |
| Storage of an extraction | `Extraction/ExtractionStorage` | Qubit and record names are fresh (`allocation_ssa`, `record_ssa`), with exact counts (`exact_counts`) |
| Extraction round of a CSS code | `System/Protocol/SystemExtraction` | `checked_round_measures_code` |
| Seam circuit of a product measurement | `System/Protocol/SystemSurgery`, `SystemSurgeryQuantum` | The operations are the merged checks (`check_sound`), and each branch is the measurement (`checkBranch_eq`) |
| Delivery of a magic state | `System/Protocol/SystemDeliveryPorts` | The output ports lie in the request, are disjoint and cover it (`port_contained`, `ports_disjoint`, `complete_cover`) |
| Allocation bounds | `System/Protocol/AllocationExtent` | An accepted operand stays in its block (`permits_sound`) and misses the others (`excludes_other`) |

## How it is checked

The Lean certificates are applied to stored listings in these folders of `FormalRV/Examples`:
[SignedExtraction](../Examples/SignedExtraction/README.md) (the five-qubit code with positive and negative
checks, a YY check, and changed copies that are refused), `DeliveryPorts`, `PublicCalls`, `FrameTraversal` and
`DeclarationCalls`. The module of the last one is outside the build targets.
[FTQVM](../Examples/FTQVM/README.md) describes the listings that the resource VM runs.

The OCaml tests run in `compiler/` with `dune build @test/FOLDER/runtest-NAME`:

| Rule | Tests |
|---|---|
| Extraction and surgery circuits measure what they declare | `surgery_semantics`, `general_code` |
| Decoder jobs | `decode_batch_tests`, `decoder_latency_tests`, `cell_decode` |
| Guards | `guard_reservation`, `guard_after_read`, `table_guard_release` |
| Refusals: bands, allocations, delivered states, factories, decoder jobs without records | `qec_refusals` |
| Idle maintenance | `patch_maintenance`, `phased_maintenance`, `merge_maintenance` |
| Machine and contract inputs | `machine_input`, `system_contract_input`, `factory_representation` |

## Limits

- No theorem covers all listings of the compiler. A listing is checked by itself, by a certificate or by the VM.
- The interior of a factory and of a decoder is described by its declared contract. Its operations are not in
  the listing.
- The Lean contract does not count classical storage.
- Reset, measurement and routing are assumed to be ideal operations. The certificates do not describe noise,
  hook errors or fault tolerance. The order of the two-qubit gates is the order in the declared check.
- `SystemSurgery` treats CSS codes with one parent block at a scalar address.
- The sorting of `ScheduledResources` preserves dependencies on qubits and records. It is not a theorem about
  the quantum state.
- The encoder modules in `System/Physical` (`EncoderZeroState`, `SignedEncoderTableau` and others) and
  `Extraction/ContractedExtraction` are outside every build target
  ([outside_targets.txt](../../docs/codemap/outside_targets.txt)).
