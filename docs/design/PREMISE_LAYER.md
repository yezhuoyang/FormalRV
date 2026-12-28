# The premise layer

[Documentation guide](../README.md) · [Feature closure](../maintenance/FEATURE_CLOSURE_2026-11-01.md) · [VM rules](VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md)

Owner decision (2 November 2026): a construction a paper relies on and does not demonstrate is priced at the paper's own claim as an explicit, opt-in **premise**, so the audit can say how much of a gap that claim accounts for. A premise is never a figure of record: every verdict that uses one lists it with the line of the paper it rests on, and the audited figure stays the one compiled without premises. The difference between the two is the authors' share; what remains with every premise granted is ours or the paper's own counting.

## Declaring a premise

A machine file declares each premise as a contract and the claim it rests on:

```text
spec premise.NAME:
  resource { latency: L ns, workspace_qubits: W total, gates: G total, decoders: D total, classical_data_bandwidth: C bits/us, qubit_routing_bandwidth: R qubits/us, ancilla_bandwidth: A qubits/us }
  source "<paper, section or line: the claim>"
```

`Premise_decl` (`compiler/lib/inputs/premise_decl.ml`) reads it; a missing or empty `source` line is refused. The staged compiler prints the declaration back in the listing, after the factory contracts (`Sysc.machine_specs`), so a canonical machine file under `derive-contracts` keeps it in that place. A value the paper does not state (a service count the paper is silent on, a round time) is declared and named as ours in the input's README; the premise is the paper's claim, not our value.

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

`qec_sys_staged --opt premise=NAME` (repeatable) lowers the construction NAME names to one listing operation, `premise  name=NAME  <the blocks it acts on>  -> <the records it writes>`, priced by the machine's `spec premise.NAME`. An option naming a premise the machine does not declare, or a name no lowering knows, is refused. The kinds (`Sysc_expand.premise_kinds`):

| Kind | Replaces | Writes | For |
|---|---|---|---|
| `bridged_measure` | a merge of factors on two or more blocks, its extraction, its syndrome decode and its split | the merge's records | Pinnacle F19: any-support measurement across bridged blocks in one cycle |
| `in_block_measure` | a surgery on one block, its extraction, its syndrome decode and its split | the surgery's outcome and the split's readout | Pinnacle F18: the in-block gadget system measures any logical Pauli of a block in a cycle |
| `one_round_prep` | a \|0⟩ or \|+⟩ preparation of a fresh block, or of an existing one (a reset) | nothing | Zhou2025 F18: one SE round, on correlated decoding |
| `pipelined_round` | each block's one SE round after a transversal gate (`transversal G A B` then the run `extract A[a][0] rounds=1`, `extract B[b][0] rounds=1`; one code, no phase or member range) | nothing: our readout of the round's measure qubits follows it and writes the round's syndrome bits | Zhou2025: the round's gates pipelined with the next move. The premise runs on the block's data qubits and a fresh group of its measure qubits; the group stays held through our readout, so the block's next route may run beside the readout. The decode stays ours |
| `expected_fixup`, `expected_fixup2` | a run of record-guarded surgery corrections after a CCZ injection (consecutive `when c[r]:` guards, each body a correction that merges): three are `expected_fixup`, two `expected_fixup2` (both declared; one option `premise=expected_fixup`); a run of four or more is refused | the records the bodies write (their merges' outcomes and logical readouts) | Jacinto2026: the fix-ups at their expected cost (1.5 `T_CX` per Toffoli). The premise runs on the data blocks the merges name, after the classical read of every record its guards read, so it still waits for the injection's decode |
| `call` (`premise=NAME:GADGET`) | each call of GADGET or of a copy of it (a unit named GADGET or GADGET__…) in the units the run reaches; the callee's body is not run there | every c-register band the callee writes, at its end | Gidney2025's operation times (addition, lookup, phaseup). NAME is the premise's own name, not a kind's |


A merge's blocks are decided as its own lowering decides them (`Qec_ast.distinct_block_slots`): two factors on one block are one operand, and a measurement left on one block is `in_block_measure`'s kind, not `bridged_measure`'s. When the call's values decide whether two factors share a block (`LogicData[jA]`, `LogicData[jB]`), the lowering is a `case` on that equality, one arm for each outcome; an arm whose kind is not selected is our construction. When both arms are premises they write the same record, so the outcome's decode follows the `case` once instead of closing each arm. A merge with two or more such undecided factors is left to ours.

**`premise=NAME@CODE`** lowers only the constructions whose blocks are all of code CODE. Each kind checks its own blocks: a merge's factors, a surgery's block, a prepared block, a round's code. CODE must be a code of the program's `codes:` section, or the option is refused. Gidney2025 grants its 25 µs surgery step to hot surface patches only (`bridged_measure@Surface`), not to the yoked cold blocks, whose access the paper does not price.

**The `call` kind's sites.** The operation holds every data qubit the callee's body touches, its callees' included, so nothing can use them while it runs. A round helper of a data block stands for that block. Each address is taken as a hull over the loops around it:
- The address must grow or shrink with each loop index.
- A loop's bounds are taken at their least start and largest end over the loops around it. A presence loop is taken at its bound's shape (`1 - (…)`, `x % 2`), whether it reads an enclosing index or a value of the caller.
- The hull must have a literal width at the call. Otherwise the call is refused, naming the address or the loop. A generic gadget called with symbolic widths is such a case: lower its copies instead.
- A width is read with every truncated difference taken as a true one (multi-family data addresses `(rv_database + k - 1280)*625`). Monus is 1-Lipschitz, so that width bounds the true one, and the hull starts at the true least address.
- A listing table read (`rvCatLayers[w]`) is its entry at a literal index, and at most the table's largest entry otherwise.
- GADGET names the source gadget: a program that has only its copies (`GADGET__…`) is accepted.

The operation writes every c-register band the callee writes (a superset of those read outside it). The callee's ancillas, factory states, syndrome and decodes are what it replaces, and its workspace is the declared one. A gadget that is itself a premise, or that only a premise's body calls, keeps its body, and nothing runs it. L2 takes no call demand from a premised call (`call:NAME`).

What the premise does not cover stays ours: the outcome decode of a measurement, and the split's readout decode, are emitted as without the premise. L2 (the listing's demand census) takes no rounds or syndrome decodes from what a premise replaced (`Sysc_expand.premised`), L3 counts a premise's records written at its end, and K6 keys a premise by name, register, width and records (the VM checks its sites).

## The VM's premise rule (draft for the owner's approval)

The resource VM reads `spec premise.NAME` (fields as above, then the `source` line) and the operation `premise name=NAME <sites> -> <records>`:

1. **Declared or refused.** A premise's name is letters, digits and `_`, in its declaration and in the operation (`PREMISE`). An operation naming a premise the listing does not declare is refused (`PREMISE_UNDECLARED`). Under `--machine`, every premise of the listing must be in the machine file, with the same fields and the same `source` line (`MACHINE_MISMATCH`).
2. **Charged exactly.** The operation lasts the declared `latency`; it holds its sites for that time, as a gate holds its qubits (`QUBIT_BUSY` for any other use); `workspace_qubits` more qubits are live over that time and count against the machine's qubits; the five declared services are reserved over that time and count against the machine's capacities.
3. **Records at its end.** Its records are written when it ends: a read before that is refused (`RECORD_NOT_READY`), as for a measurement.
4. **Listed.** The verdict carries `premises_used`, every premise the listing declares with its `source`, how often the run executed it (counted as opcodes are: per trip, the larger of alternatives) and what one execution is charged (`charged`: the declared latency, workspace and five services, each with its unit), and `conditional_on_premises`, true when any count is nonzero. Every string the verdict prints is escaped. A listing without premises carries neither field. At most 8 premises per listing.
5. **Not in a maintenance round.** A maintenance round body (`round_body`, `maintenance explicit`) that runs a premise, itself or through a call, is refused (`PREMISE`): a round body is charged for every block in every round, outside the run's counts, so a premise there would price maintenance at a claim the verdict lists as unused.

**Soundness.** The rule admits nothing the paper's claim would not: the operation's cost is what the machine declares, not something the VM derives, so a verdict that used a premise is exactly as valid as the premise. It is therefore always reported as conditional on it, with the claim's source, and never stands as the audited figure. Everything around the operation is checked as before: its sites cannot be used by anything else while it runs, its records cannot be read early, its workspace and services count against the machine. With no premise declared, no verdict changes. Cases: `ftq_vm/ocaml/test/cases/premise.cases` (15) and, after the third independent review, `review_r5c.cases`: a premise in a round body (P1), a name that carried JSON into the verdict and a name with a `-` (P2), the charge listed (P3).

**The compiler's contracts under a premise** (`derive-contracts`).
- **Workspace and latency.** The qubit walk charges a premise's declared `workspace_qubits` from its start to its end, and takes its `latency` as its duration (`Sysc.op_hold`), as the VM's rule 2 charges them.
- **Record traffic.** A premise's demand is its declared services plus the classical traffic of the records it writes over its latency (`Sysc_schedule.facts`), as the VM charges any operation that writes records.
- **Issue #35.** A loop of zero or one trip over the loops around it (a presence loop `x/2^k%2` of an enclosing index `k`) is charged its trip at every index, as the VM's compressed walk of the enclosing loop charges it. Before the fix, a trip walked at its own index read the bit 0 there and charged nothing. Gidney2025's `prepMaskedP__s5` then printed 15,198 qubits against the VM's 17,694, once `bridged_measure` removed the merge that had hidden the gap. The fix also applies with every premise off: Gidney2025's small point changes one printed contract, 17,797 → 17,695, the VM's own measure; its figures are unchanged.

## Reporting

`compiler/bin/premise_attribution.exe --base VM.json [--with NAME=VM.json]... [--all VM.json] [--paper NS]` prints the table: the audited figure (no premise), each premise alone, all together, and with `--paper` each one's share of the gap (ours less the paper's) that granting it closes. It refuses a verdict that is not `RESOURCE_VALIDATED`, a base that used a premise, or a `--with` verdict that does not list its premise as used. Savings of several premises need not add, so the table gives each alone and all together.

## First figures (2 November 2026, small points, `RESOURCE_VALIDATED --require-specs`)

Pinnacle `jonesFourT` (the stored stage's reduction, the round-3 baseline recipe plus `patch-loads`, machine `Pinnacle/Resource/Inputs/Assumed/Closure_premise/`):

| Figure | Premises granted | Runtime | Peak qubits | Executions |
|---|---|---:|---:|---:|
| ours, audited | none | 22.596 ms | 86,023 | |
| ours | `bridged_measure` (F19) | 19.952 ms | 85,999 | 35 |
| ours | `in_block_measure` (F18) | 4.568 ms | 86,012 | 37 |
| ours | both | 1.923 ms | 85,910 | 72 |

The premise machine without the option gives the audited figure exactly (22.596 ms, 86,023). The paper states no per-gadget time, so the gap share is not computed at this piece.

Zhou2025 `gLaRunwayAt`, bits = 8, d = 27 (the stored recipe, machine `Zhou2025/Resource/Inputs/Closure_premise/`): 22,112.8 ms audited; 20,978.9 ms with `one_round_prep` (4 sites, 42 executions); 386,869 qubits both.
