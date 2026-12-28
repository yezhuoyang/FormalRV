# System stage

[Resource audit](../README.md) · [Hardware inputs](../Inputs/Hardware/README.md) · [Validation](../Reports/Validation.md)

[`Pinnacle.sysprog`](../../Pinnacle.sysprog/sources) is the System listing of the whole program at the
[assumed point](../Inputs/Assumed/README.md) on the [machine of the seven-audit standard](../Inputs/Standard/README.md).
The resource VM validates it in strict mode: 3.69 years per useful sample on 83,596 qubits
([report](../Reports/HierarchicalRuntime/Pinnacle.system.json); [why it takes that long](../Runtime/README.md)).

## Measurements through sparse gadgets

`prepare_qec --opt merge-windows` replaces the measurement of one logical qubit by the paper's sparse gadget when the
[code catalog](../Inputs/PinnacleCodes.codes) holds a checked one for it. The gadget keeps its extraction circuit, its
split and its recovery through to the listing.

- **Extraction.** For the GB254 seed the gadget adds 28 edge qubits, 16 vertex checks and 13 cycle checks to the block's 254
  parent checks: 283 rows per round. The compiler checks each row as a stabilizer circuit.
- **Split.** The split reads the edge qubits. One decoding job takes the whole syndrome history together with the edge
  records, 283 bits per round plus 28, then the logical outcome is decoded, and one physical Pauli recovery restores the
  parent checks and the other logical qubits.
- **Assumption.** The decoder must return outcomes that satisfy the cycle checks. No decoding algorithm is implemented or
  proved.
- **Refusals.** The compiler refuses a system with other rows, more than one slot, bridges, malformed graphs, or an
  operation between the decode and the split.

Two helpers of the program were run alone through the compiler and the VM, on a test machine without background
maintenance. Their bounds say that the lowering works; they are not estimates for the paper's hardware.

| Helper | Checked | VM bounds |
|---|---|---|
| `mzDescending` | 14 residue protocols, 3,962 extraction rows | 819 qubits, 8,841,400 ns |
| `cxCascade`, two trips on two blocks | Three single readouts share one 283-row unit; three joint measurements stay serial merges | 1,073 qubits, 8,508,500 ns |

## What the listing does not model

| Paper | Here |
|---|---|
| Joint measurements through bridged gadgets | Serial merges. The analysis code builds and checks the bridged two-block gadget (72 graph ancillas, 581 rows), but the compiler's graph selection takes one block. Some measurements of the program span three blocks |
| A magic engine that keeps several logical states inside one block and shares them through bridges | The factory contract hands over a complete encoded block with its own workspace |
| Attempts that are rejected and repeated | A fixed service time. Repeated rejection has no finite worst case, so a deterministic bound cannot include it |
| Memory blocks read through a port | Memory and processing are separate code families; the port protocol is not modelled |
| Parallel processing units | One unit (`ρ = 1`) |
