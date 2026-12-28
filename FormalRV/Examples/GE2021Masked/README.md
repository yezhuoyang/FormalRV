# GE2021Masked: a controlled constant at distance 27

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

`cPrepMasked` is a gadget of the [GE2021](../../Audit/GidneyEkera2021/README.md) program. For every bit of a
constant that is 1, it flips a data qubit if a control qubit is 1. The code is the distance-27 surface code with
729 physical qubits per block. One such bit takes three encoded `|Y+⟩` states and six measurements by lattice
surgery. During each measurement, every block that is in use goes through 27 rounds of extraction. Decoding and
frame updates follow.

The witness has one active bit: `ctrlIdx=0, addBase=1, cst=1, n=1, dataBlocks=2`. This is one component, not the
whole algorithm. The machine has 20,000,000 qubits, 96 gate slots, 12 decoders of 12,000 ns, 192 bits/us
classical, 12 qubits/us routing and 20 qubits/us ancilla bandwidth.

## Three listings of the same program

| Listing | Preparation of `\|Y+⟩` | Size |
|---|---|---:|
| `cPrepMasked.sysprog` | Written out three times | 25,656,672 bytes |
| `outlined.sysprog` | Three calls of one gadget `prepareYReturn` | 3,765,973 bytes |
| `contracted.sysprog` | The same, with the addresses in the gadget written in another order | 3,775,277 bytes |

The compiler option `--outline-preparations` replaces a preparation by a call only if every instruction and
every loop matches the gadget symbolically. The resource VM gives the same result for all three:

| Quantity | Value |
| --- | ---: |
| Instructions | 4,452,382 |
| Calls, without and with `prepareYReturn` | 730 and 733 |
| Peak | 4,604 qubits |
| Upper bound on the time | 268,775,085 ns |

**Peak by hand.** Two data blocks and three `|Y+⟩` blocks take 5 × 729 = 3,645 qubits. Each surgery uses 55
more, and the program releases all of these only at the end: 6 × 55 = 330. A round of extraction adds up to 629.
The sum is 3,645 + 330 + 629 = 4,604.

**Time.** The bound is the time that the call of `cPrepMasked` reserves. The listing states 0 ns as its lower
bound, and the schedule is not claimed to be the shortest.

## The preparation as a gadget

`prepareYReturn` hands a finished block to its caller. [`outlined.sysspec`](outlined.sysspec) states its
contract:

| Item | Value |
| --- | --- |
| Borrowed qubits, input records | None |
| Private addresses | `ancilla[prep_abase:prep_abase+20384]` |
| Private qubits at the same time | At most 1,358 |
| Returned to the caller | The first 729 qubits of that range |
| Syndrome written and decoded | `syndrome[prep_sbase:prep_sbase+19655]` |
| Undecoded records, routes from outside | None |
| Time | 9,743,500 ns to 11,396,320 ns |
| Gates, decoders, factories | 96, 12, 0 |
| Classical, routing, ancilla bandwidth | 192 bits/us, 12 qubits/us, 20 qubits/us |

The 20,385 addresses are names that are used one after the other, not qubits held together. The caller releases
the returned block. The steps inside the gadget are the subject of
[GE2021PreparationShared](../GE2021PreparationShared/README.md).

## Check

No Lean module checks the files of this folder. From the repository root:

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Masked/cPrepMasked.sysprog --json --validate-resources
dune runtest --root ftq_vm/ocaml
```

The cases are in
[`ge2021_masked_controls.cases`](../../../ftq_vm/ocaml/test/cases/ge2021_masked_controls.cases),
[`symbolic_summaries.cases`](../../../ftq_vm/ocaml/test/cases/symbolic_summaries.cases) and
[`system_symbolic.cases`](../../../ftq_vm/ocaml/test/cases/system_symbolic.cases). They also run
`contracted.sysprog` with other witnesses:

| Witness | Instructions | Peak | Upper bound on the time |
|---|---:|---:|---:|
| No bit (`n=0`), two data blocks | 0 | 1,458 qubits | 0 ns |
| One bit that is 0, two data blocks | 0 | 1,458 qubits | 268,775,085 ns |
| Two bits that are 0, three data blocks | 0 | 2,187 qubits | 1,236,022,505 ns |

A bit that is 0 still reserves the time of an active one, because the schedule gives every iteration the same
length.

Other cases replace the program by a small one that calls the extraction gadget of the listing:

| Program | Peak | Completion |
|---|---:|---:|
| One round on a data block, then a decode | 729 + 629 = 1,358 qubits | 353,800 + 12,000 = 365,800 ns |
| The same with a decoder that is 1,000 ns slower | 1,358 qubits | 366,800 ns |
| The same on an ancilla block that the program prepares and releases | 1,358 qubits | 657,400 ns |
| Four rounds and one decode with its input transfer | 1,358 qubits | 1,442,367 ns |

- In the last row, 4 × 728 = 2,912 bits need 15,167 ns at 192 bits/us before the 12,000 ns of the decoder.
  Without a separate transfer, three rounds (2,184 bits) fit into the 12,000 ns. Four do not: they would need
  243 bits/us (`CAPACITY_NOT_ADMITTED`).
- The extraction gadget declares the whole machine on five axes. With one decoder, gate slot or unit of
  bandwidth less, the VM refuses the program (`CAPACITY_NOT_ADMITTED`).

**What the resource VM does not check.** It does not read `resource_interface` clauses: a wrong returned range,
a smaller private reservation or a missing output passes with the same figures. A missing route or decode also
passes and is only counted in `protocol_findings`: 3 gates without a route, or 58,968 syndrome bits without a
decode, 19,656 for each preparation.
[VM_RULES_PYTHON_ONLY_2026-10-11.md](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md) lists these
rules. The contract of `cPrepMasked` itself has no `resource_interface`.

## Compile the program again

`cPrepMasked.qec` holds the gadget body of the paper input
[`program.qec`](../../Audit/Resource/PaperInputs/GE2021/program.qec) with a small program around it. Build the
compiler and `nexpr_canon` as in the [compiler guide](../../../compiler/README.md#compile-a-small-example).
Then:

```sh
mkdir -p compiler/_scratch/masked
compiler/_build/default/bin/qec_sys.exe FormalRV/Examples/GE2021Masked/cPrepMasked.qec \
  --machine FormalRV/Examples/GE2021Masked/cPrepMasked.machine \
  --system-spec FormalRV/Examples/GE2021Masked/cPrepMasked.sysspec \
  -o compiler/_scratch/masked/cPrepMasked.sysprog
```

For the version with `prepareYReturn`, use `outlined.sysspec` and add `--outline-preparations`. The current
compiler produces shorter files than the stored ones, with the same peak and an upper bound of 268,300,030 ns.

The compiler must show that the workspace of an extraction has the size of its targets, also when their
addresses are shifted by a parameter. [`index_equivalence.ml`](../../../compiler/lib/expr/index_equivalence.ml)
compares such expressions without inserting values, and [its test](../../../compiler/test/index_equivalence.ml)
includes the expression of this program.
