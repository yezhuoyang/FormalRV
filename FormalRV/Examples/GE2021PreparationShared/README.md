# GE2021PreparationShared: preparing a block with a shared extraction gadget

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

`input.qec` is the program of [GE2021Preparation](../GE2021Preparation/README.md): it prepares the logical
`|Y+⟩` state of one distance-27 surface code block. Here the 27 rounds of extraction are calls of one gadget.
The other two listings turn the preparation into a gadget of its own, which returns the finished block.

## One round of extraction

`surfaceRoundLogicalAncilla` borrows the 729 qubits of the block and measures its 728 checks. It uses 728
ancilla addresses, but at most 629 ancillas at the same time, and releases them before it returns. The peak is
729 + 629 = 1,358 qubits. The caller gets 728 syndrome bits and must decode them. A round takes 353,800 ns.

## The whole preparation

```
for 0 <= rv_maint_decode < 9 every 1073400 ns:
  for 0 <= rv_maint_round < 3 - (3 - (27 - 3*rv_maint_decode)) every 353800 ns:
    @1735720 ns  call surfaceRoundLogicalAncilla(0, 2184*rv_maint_decode + 728*rv_maint_round + 729, ...)
  @353800*(3 - (3 - (27 - 3*rv_maint_decode))) + 1735720 ns  syndrome[...] -> decode_syndrome  ...
```

- **Time.** The encoding circuit ends at 1,735,720 ns. Then come nine batches of three rounds and one decode,
  each 3 × 353,800 + 12,000 = 1,073,400 ns: 1,735,720 + 9 × 1,073,400 = 11,396,320 ns.
- **Classical bandwidth.** A batch has 3 × 728 = 2,184 bits. Decoding them in 12,000 ns needs 182 bits/us.
- **Addresses.** Every round uses new ancilla addresses, 729 + 27 × 728 = 20,385 in total. Released qubits can
  be used again; an address cannot.

| Listing | Program | Instructions | Peak | Completion |
|---|---|---:|---:|---:|
| `input` | Prepare a block and release it | 166,868 | 1,358 qubits | 11,396,320 ns |
| `retained` | Call the preparation, apply `H`, release the block | 166,869 | 1,358 qubits | 11,396,360 ns |
| `relocated` | Two such calls at different addresses, from 7 ns | 333,738 | 1,358 qubits | 22,792,727 ns |

The listing without gadgets in [GE2021Preparation](../GE2021Preparation/README.md) is faster (9,813,580 ns), but
larger and with a peak of 1,457 qubits. No schedule here is claimed to be the shortest.

## The preparation as a gadget

`retained` and `relocated` are written by hand from the compiler's output. In `relocated` the gadget takes its
addresses as parameters:

```
@7 ns  call prepareYReturn(17, 13)
@11396327 ns  H  ancilla[17]
@11396367 ns  release_ancilla  count=729  ancilla[17:745]
@11396367 ns  call prepareYReturn(30000, 40000)
@22792687 ns  H  ancilla[30000]
@22792727 ns  release_ancilla  count=729  ancilla[30000:30728]
```

The time is 7 + 2 × (11,396,320 + 40) = 22,792,727 ns. The contract of one call:

| Item | Value |
| --- | --- |
| Borrowed qubits, input records | None |
| Private addresses | `prep_abase` to `prep_abase + 20384` |
| Private qubits at the same time | At most 1,358 |
| Returned to the caller | `prep_abase` to `prep_abase + 728` |
| Syndrome written and decoded | `prep_sbase` to `prep_sbase + 19655` |
| Undecoded records | None |
| Routing | Inside the gadget only |
| Services | 96 gates, 0 factories, 12 decoders, 192 bits/us classical, 12 qubits/us routing, 20 qubits/us ancilla |

The services are the limits of the whole machine. One round uses less: at most 12 gates, 12 bits/us classical,
12 qubits/us routing and 18 qubits/us ancilla bandwidth.

## Lower bounds

The listings state lower bounds that follow from the routing work, as explained in
[GE2021Preparation](../GE2021Preparation/README.md): 9,568,125 ns for the source in `input`, and 9,743,500 ns
for the encoding circuit in `retained`. Two such preparations in `relocated` give 19,487,000 ns, or half of that
on a machine with 24 qubits/us of routing. At least 729 qubits are needed, because the block is released as a
whole. The resource VM does not check lower bounds.

## Check

No Lean module checks the files of this folder. From the repository root:

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021PreparationShared/relocated.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021PreparationShared/retained.sysprog --json --validate-resources
dune runtest --root ftq_vm/ocaml
```

The cases in
[`ge2021_preparation_shared_controls.cases`](../../../ftq_vm/ocaml/test/cases/ge2021_preparation_shared_controls.cases)
validate the three listings. They also call the round alone, on shifted addresses:

| Rounds | First call | Completion |
|---:|---:|---:|
| 1 | 36,800 ns | 402,600 ns |
| 3 | 120,000 ns | 1,217,400 ns |
| 7 | 73,000 ns | 2,633,600 ns |

Each round adds 353,800 + 12,000 = 365,800 ns to the start.

The resource VM refuses these changes:

| Change | Answer |
|---|---|
| Budget of 1,357 qubits or 11,396,319 ns for `input` | `PROGRAM_BUDGET` |
| Machine with 1,357 qubits, or a missing decoder, gate slot or unit of bandwidth | `CAPACITY_NOT_ADMITTED` |
| Classical bandwidth of 181 bits/us in the machine and the contracts (182 passes) | `CAPACITY_NOT_ADMITTED` |
| Rounds 1 ns closer, or a decoder 1 ns slower: two reservations of 96 gates overlap | `CAPACITY_NOT_ADMITTED` |
| Workspace that overlaps the borrowed block | `USE_AFTER_RELEASE` |
| Every batch with the workspace addresses of the first | `LOOP_PRIVATE_ALIAS` |
| Second call of the preparation at the addresses of the first | `SSA_REALLOCATION` |
| Ancilla or syndrome register one entry too small | `REGISTER_BOUNDS` |
| Use or release of the block before the call returns | `QUBIT_BUSY` |
| Block or one of its qubits not released | `ANCILLA_LEAK` |
| Wrong number of returned qubits in the contract | `GADGET_RETURN_SPEC` |

It validates `retained` with a later start, also beyond 2³² ns. It also validates some wrong listings, because
it does not enforce the rules in
[VM_RULES_PYTHON_ONLY_2026-10-11.md](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md):

- A missing route, a missing decode (19,656 bits) and syndrome addresses that are written twice (19,656 bits)
  are only counted in `protocol_findings`.
- A wrong `resource_interface` clause or a lower bound that is too high goes unnoticed.

Related cases: [`return_lower_bound.cases`](../../../ftq_vm/ocaml/test/cases/return_lower_bound.cases) for
gadgets that return qubits, and [SharedPreparation](../SharedPreparation/README.md) for eight small programs of
the same form.

This is a component of the [GE2021](../../Audit/GidneyEkera2021/README.md) program, not the whole algorithm.
