# A complete small GE2021 readout instance

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

This guide connects a real distance-27 readout component to
independent resource execution. The saved witness visits **three data patches**;
it is not the RSA-2048 Shor workload.

## Read the peak by hand

Three resident patches contribute $`3\cdot729=2187`$ data qubits. The active phase
keeps 55 surgery ancillas and reserves at most 629 private child qubits:

```math
Q_{\max}=2187+55+629=\mathbf{2871}.
```

The private reservation is therefore 684 qubits. It is a concurrent physical
bound, not the count of virtual ancilla names. Every one of the 243 nested
extraction calls keeps its memory and service reservation until return.

| Quantity at the saved witness | Bound / observation |
|---|---:|
| Physical and opaque reserved peak | 2871 qubits |
| Physical completion | 107,127,345 ns |
| Last call return | 116,787,945 ns |
| Same-instruction routing-work lower bound | 85,536,000 ns |

The last gate can finish before the call returns: its declared resource
reservation remains active. Lower bounds concern independently admitted schedules
of the same work; they do not establish an optimal schedule.

## Rerun it

| Evidence | What it connects |
|---|---|
| [CONTRACT.md](CONTRACT.md) | Detailed public boundary and unresolved declarations |

From the repository root:

```powershell
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Readout/readout.sysprog --json --validate-resources
```

The resource VM validates the listing at 2,871 qubits; its run-time bound is the
116,787,945 ns of the last call return. This is the case `ge2021_readout_component` of
[`system_symbolic.cases`](../../../ftq_vm/ocaml/test/cases/system_symbolic.cases). A quicker
illustrative control, `open_round_control.sysprog`, has two 40 ns calls
and a 17 ns decoder: **2 qubits / 97 ns**.

The listing still needs checked public `resource_interface` declarations. The
full paper also needs its full workload, arithmetic, factories, and composition;
see [the GE2021 audit](../../Audit/GidneyEkera2021/README.md). Resource admission
does not establish noisy decoder correctness or logical algorithm semantics.

<details>
<summary>Earlier component derivations and checkpoint history</summary>

These notes retain the local hand calculations and composition milestones.
Earlier “still open” statements and recorded build/test totals refer to their
checkpoint, not the current certificate summary above.

The generator copies the complete `readout` body, scalar formals and totals from
`Audit/Resource/PaperInputs/GE2021/program.qec`, specializing only the enclosing family extents.
The actual distance-27 code and the fixed component machine are retained.

The default witness runs three readouts: `bits=1, gSep=1, pieceLen=1, pBase=0, wBase=0,
numMults=0, cb=0, dataBlocks=3`. The source loop and its 27-round extraction loops remain.

Bounded route/gate groups replace the oversized 29-qubit request, which needed 20 qubits/us.
Every replacement fits the 18-qubit limit of this machine's 1,500-ns, 12-qubits/us route.
Each 19,656-bit decode remains atomic: 102,375 ns input plus 12,000 ns computation, with
one decoder slot and its input bandwidth reserved throughout.

Idle maintenance now calls the same optimized extraction implementation as active extraction.
Compiler-owned record frames are relocated separately before calls are normalized to the
ordinary helper. This avoids duplicated circuits and a second extraction proof path.

On the committed listing, which shares the implementation, the resource VM gives a peak of
2,871 qubits and a run-time bound of 116,787,945 ns, the last call reservation. It reserves
what the printed contracts declare: 96 gates, 12 decoders, 192 bits/us classical traffic,
12 qubits/us routing and 20 qubits/us preparation, and no factory.
A single-iteration witness uses 1,413 qubits with a 9,947,515-ns run-time bound.

The old candidate budget omitted other blocks' maintenance reservations. The specification
now includes a conservative window for every resident block, decoder batches and active
extraction/surgery. **The resource VM validates the complete small-readout file.** The full RSA-2048
GE2021 resource theorem and the public interface declarations remain unfinished.
[CONTRACT.md](CONTRACT.md) gives the current reviewable boundary and bounds.

`open_round_control.sysprog` is a complete small control: two calls borrow one data qubit
in disjoint 40-ns intervals, then one 17-ns decoder consumes both records. The resource VM
validates the concrete upper bound of 2 qubits/97 ns. It refuses decoding one nanosecond before a producer completes (`RECORD_NOT_READY`). It validates
the listing without its decoder and counts the two record bits in the report-only finding
`syndrome_never_decoded` of `protocol_findings`. On a machine and budget enlarged for two
concurrent calls it validates overlapping opaque calls sharing that data qubit when their
internal quantum uses do not overlap, and counts nothing. Both rules are among those listed
in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These verdicts, and those this
README states for controls on `readout.sysprog`, are cases of
`ftq_vm/ocaml/test/cases/ge2021_readout_controls.cases`.

Run the resource VM on the two listings from the repository root:

```text
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Readout/readout.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Readout/open_round_control.sysprog --json --validate-resources
```

The first validates the default witness at 2,871 qubits with the 116,787,945-ns call return
as its run-time bound. The second validates the small control at 2 qubits and 97 ns.
Neither verdict is a complete readout or full-paper resource theorem.

The resource VM validates the actual one-iteration readout (witness `pieceLen=0, dataBlocks=1`)
at these 1,413 qubits, with a 9,947,515-ns run-time bound. The complete readout still needs
prefix/suffix execution, source-loop assembly, integration of the maintenance components,
global SSA/ownership, and final admission; no full-paper theorem is claimed.

The resource VM validates the listing at 2,871 qubits and takes that 116,787,945-ns
reservation as its run-time bound. It refuses the listing at classical bandwidth 191
bits/us (`CAPACITY_NOT_ADMITTED`) and at routing latency 1,501 ns (`QUBIT_BUSY`). With the
19,656-bit final decode of every iteration reading `syndrome[0:19655]`, a zero syndrome base, it
validates the listing and counts
19,656 bits in the report-only finding `read_unwritten` and 58,968 in
`syndrome_never_decoded` of `protocol_findings`; both rules are among those listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

The printed listing's contracts reserve the wider envelope of 96 gates and 12 decoders. The
resource VM refuses the listing on a machine one unit short of that envelope on any service
axis (95 gates, 11 decoders, 191 bits/us classical, 11 qubits/us routing or 19 qubits/us
ancilla preparation) and on a machine of 2,870 qubits (`CAPACITY_NOT_ADMITTED`).

The resource VM validates the listing at **2,871 qubits**. Its run-time bound is the
**116,787,945-ns** call reservation. It refuses the under-capacity machines above for qubits, gates, decoders and all
three bandwidths.

On the small listings of
`../CallBoundary` and `../CallCompletion` the resource VM refuses premature output use, shared
borrowed inputs, short call deadlines, and leaked or under-counted factory workspace; these
are cases of [`call_boundary.cases`](../../../ftq_vm/ocaml/test/cases/call_boundary.cases) and
[`call_completion.cases`](../../../ftq_vm/ocaml/test/cases/call_completion.cases).

The resource VM validates the full file at 2,871 peak qubits, with the 116,787,945-ns reserved
return as its run-time bound.

The parent returns at **116,787,945 ns**, with this full-call envelope:

| Resource | Reserved capacity | Unit |
| --- | ---: | --- |
| Gates | 96 | total |
| Factories | 0 | total |
| Decoders | 12 | total |
| Classical communication | 192 | bits/us |
| Routing | 12 | qubits/us |
| Ancilla preparation | 20 | qubits/us |

The resource VM validates the listing at 2,871 qubits and
116,787,945 ns.

Run the resource VM on `readout.sysprog` with the command above.
[CONTRACT.md](CONTRACT.md) exposes the stored boundary and the meanings of its quantities.
The public `resource_interface` clauses still need to be attached and proved for this listing;
the missing declarations must not be mistaken for a completed public abstraction boundary.
The full GE2021 Shor program additionally needs its full parameter witness, arithmetic and
factory contracts; the three-position caller geometry is currently this small witness.
This small witness is not the RSA-2048 workload. Complete paper resource theorems remain
0/3.

</details>
