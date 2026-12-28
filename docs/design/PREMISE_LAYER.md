# The premise layer

[Documentation guide](../README.md) · [Machine reference](../../MachineSpectable.md) · [Factory supply and
frame tables in the VM](VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md)

Some papers rely on a construction that they do not demonstrate, for example a measurement across any two
blocks of a code in one cycle. The compiler cannot lower to a construction that is not given. It can, however,
replace its own construction by one operation that costs what the paper says. Such an operation is a premise.
It answers the question how much of the distance between a published figure and the audited one rests on that
claim. Premises are off unless they are named. A verdict that used one says so and quotes the line of the
paper, and the audited figure is always the one without premises.

## Declaring a premise

The machine file declares each premise as a contract, with the claim it rests on. From
`FormalRV/Audit/Zhou2025/Resource/Inputs/Closure_premise/paper_premise.machine` (the source line is shortened
here):

```text
spec premise.one_round_prep:
  resource { latency: 1004000 ns, workspace_qubits: 0 total, gates: 0 total, decoders: 0 total,
             classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us,
             ancilla_bandwidth: 0 qubits/us }
  source "arXiv:2505.15907 main.tex:507-509 (Zhou 2025): |0>/|+> input states are prepared by ..."
```

A premise without a source line, or with an empty one, is refused. The compiler prints the declaration into
the listing after the factory contracts. If the paper does not state one of the values, such as the length of
a round or the number of services, the value is declared all the same, and the README of the input says that
it is not the paper's.

## Attributing a gap

The premises divide the distance between a published figure and the audited one. Four figures are compared:

- **P**, the published figure.
- **S**, the figure of record of the audit.
- **C**, the figure with every feature of the paper that the compiler can express switched on.
- **A**, the figure of C with every premise the paper states granted at the paper's own claim. Its verdict says
  `conditional_on_premises`, so it is never a figure of record.

S − C is what the additional features save. C − A is what the paper's premises account for; it is given for each
premise alone and for all together, because savings need not add. A − P is the remainder: a construction whose
cost the paper does not state, or one that is not implemented here, and it is named after inspection. A claim
without a stated cost cannot be priced and gets no number. `compiler/bin/premise_attribution.exe --base C --with …
--all A --paper P` computes the table. Only premises that the paper states are used, at the paper's claim, and an
unspecified construction is not replaced by another one.

## Lowering to a premise

`qec_sys_staged --opt premise=NAME`, which can be repeated, lowers the construction to one operation of the
listing:

```text
premise  name=NAME  <the blocks it acts on>  -> <the records it writes>
```

A name that no lowering knows is refused, and so is a premise that the machine file does not declare.

| Kind | Replaces | Writes | Used for |
|---|---|---|---|
| `bridged_measure` | a merge of factors on two or more blocks, with its extraction, syndrome decode and split | the records of the merge | Pinnacle: a measurement of any support across bridged blocks in one cycle |
| `in_block_measure` | a surgery on one block, with its extraction, syndrome decode and split | the outcome and the readout of the split | Pinnacle: any logical Pauli product of a block in one cycle |
| `one_round_prep` | the preparation of a block in `\|0>` or `\|+>`, fresh or reset | nothing | Zhou 2025: one round suffices with correlated decoding |
| `pipelined_round` | the one round of each block after a transversal gate | nothing; the readout of the round stays and writes its syndrome | Zhou 2025: the gates of a round run while the next blocks move |
| `expected_fixup`, `expected_fixup2` | three, or two, consecutive guarded corrections after a CCZ injection | the records that the corrections write | Jacinto 2026: corrections at their expected cost |
| `clifford_frame` | nothing: without the premise the statement `frame clifford` is refused | nothing | IonQ: [run-time block frames](CAT_STATE_BLOCKS_PROPOSAL.md#run-time-block-frames) |
| `NAME:GADGET` | each call of the gadget, or of a copy of it | every record that the gadget writes, at its end | Gidney 2025: the stated times of an addition and a lookup |

Some details decide what a premise covers:

- **Undecided blocks.** Two factors on one block are one operand, so a measurement on one block is
  `in_block_measure`. If only the call's values decide whether two factors share a block, the lowering is a
  `case` on that equality, and an arm whose premise is not selected keeps the compiler's construction. A merge
  with two or more such pairs is not replaced.
- **What stays.** The decode of the outcome of a measurement and of the readout of a split is emitted as
  without the premise. For `pipelined_round` the readout and the decode of the round stay.
- **Corrections.** `premise=expected_fixup` selects both sizes, and both must be declared. The operation waits
  for each record that the guards would have read. A run of four or more corrections is refused.
- **One code only.** `premise=NAME@CODE` replaces only constructions whose blocks all have the code `CODE`.
  The audit of Gidney 2025 uses `bridged_measure@Surface`, because the paper prices surgery on hot patches and
  not on cold storage.

### A premise for a whole gadget

With `premise=NAME:GADGET` the body of the gadget is not run. The operation holds every data qubit that the
body, and the gadgets it calls, can touch. For each address the compiler takes the hull over the loops around
it. The address must grow or shrink with each loop index, and the hull must have a literal width at the call;
otherwise the option is refused with the name of the address or loop. The hull may be larger than the set of
qubits that are touched, never smaller. The ancillas, magic states and decodes of the body are what the
premise replaces, and its workspace is the declared one.

## The rule of the resource VM

1. **Declared or refused.** An operation that names an undeclared premise is refused (`PREMISE_UNDECLARED`).
   With `--machine`, each premise of the listing must stand in the machine file with the same fields and the
   same source line (`MACHINE_MISMATCH`). Names consist of letters, digits and `_`, and a listing declares at
   most eight premises (`PREMISE`).
2. **Charged as declared.** The operation lasts its `latency`. It holds its blocks for that time, so that any
   other use is refused (`QUBIT_BUSY`). Its workspace counts against the qubits of the machine, and its five
   services against the capacities.
3. **Records at its end.** A read before the end is refused (`RECORD_NOT_READY`), as for a measurement.
4. **Listed.** The verdict holds `premises_used`, with the source, the number of executions and the charge of
   each, and `conditional_on_premises`, which is true if any was executed. A listing without premises has
   neither field.
5. **Not in a maintenance round.** A round body that runs a premise is refused (`PREMISE`), because
   maintenance is charged for every block in every round and would not appear in the number of executions.

**Why this is sound.** The VM does not derive the cost of a premise; it takes the declared one. A verdict with
premises is therefore valid exactly if the premises hold, and it is reported in that form. Everything around
the operation is checked as usual: its blocks, its records, its workspace and its services. Without a declared
premise no verdict changes.

With `derive-contracts` the compiler charges a premise in the contract of a gadget as the VM does: its
workspace over its latency, its services, and the classical traffic of the records it writes.

## The attribution table

`compiler/bin/premise_attribution.exe` compares verdicts of the VM:

```text
premise_attribution --base VM.json [--with NAME=VM.json]... [--all VM.json] [--paper NS]
```

It prints the runtime and qubits without a premise, with each one alone, and with all together. With `--paper`
it adds the share of the gap that each one closes. It refuses a verdict that is not `RESOURCE_VALIDATED`, a
base that used a premise, and a `--with` verdict that did not use its premise.

## How it is checked

- `compiler/test/premise_layer.ml` compiles small programs with and without a premise of each kind except
  `clifford_frame`, which `compiler/test/cat_measure_pass.ml` covers. It checks that nothing else changes, and
  that undeclared and unknown names are refused.
- `ftq_vm/ocaml/test/cases/premise.cases` and `review_r5c.cases` hold the VM cases, among them an undeclared
  premise, a record read before the premise ends, and a premise in a round body.

## Limits

- A premise says nothing about the error rate or the distance of the construction it stands for.
- The compiler does not check that the source line supports the declared values. The line is there for a
  reader to compare.
- The direct compiler `qec_sys` refuses a premise.
