# Physical component audits

[Machine catalog](../README.md) · [Three paper guides](../../../README.md) · [VM checking scope](../../../../../ftq_vm/README.md)

**Start with one code block, then check its caller.** These examples make extraction costs explicit on declared machines. They do not implement complete factoring workloads or establish fault tolerance.

| Component | What it isolates | Saved inputs |
|---|---|---|
| GE2021 surface-27 | Computation-block extraction | [Directory](GE2021Surface27) |
| Gidney2025 surface-25 | Hot-block extraction and repetition | [Baseline](Gidney2025Surface25), [overlapping schedule](Gidney2025Surface25Fast) |
| Cain–Xu surface-7 | Extraction for the cultivation code; not cultivation itself | [Directory](CainXu2026Surface7) |
| Cain–Xu LP24 / BB18 | Explicit high-rate code checks and logical representatives | [Guide and reproduction](CainXu2026Codes/README.md) |

The primitive times and service capacities are engineering inputs, not recovered paper hardware specifications. These components omit the paper algorithms, factory protocols, and—in Gidney2025—yoked cold storage.

## Example: check one distance-27 extraction round

The baseline uses **729 data qubits and one reusable check ancilla**. There are 728 checks, 364 of them X checks, and 2,808 CNOT support sites. With the [declared machine](GE2021Surface27/input.machine), the serialized round costs

```math
\begin{aligned}
R&=728(400+1500+700)+364(40)+2808(80)\\
 &=2{,}132{,}000\ \mathrm{ns},\\
T(1)&=R+12{,}000=2{,}144{,}000\ \mathrm{ns},\\
Q_{\rm peak}&=729+1=730.
\end{aligned}
```

Reset, routing and measurement contribute the first term; one-qubit and two-qubit gates contribute the next two. Final decoding adds 12,000 ns. Releasing each check ancilla allows reuse: a large historical address range is not a large simultaneous qubit count.

The resource VM (`ftq_vm/ocaml`, the evaluator of record) validates the six baseline listings at exactly these figures, with no protocol finding; its test holds them as cases ([paper_surface_components.cases](../../../../../ftq_vm/ocaml/test/cases/paper_surface_components.cases)).

| Baseline component | One round + decode | Two rounds + decode | Peak qubits |
|---|---:|---:|---:|
| Surface-25 | 1,261,000 ns | 2,512,000 ns | 626 |
| Surface-27 | 2,144,000 ns | 4,276,000 ns | 730 |
| Surface-7 | 96,400,000 ns | 191,800,000 ns | 50 |

These are upper bounds for particular serialized schedules. Their slow rounds do not prove that the papers' shorter target cycles are impossible.

## Reproduce

From the repository root, the VM's test runs the six baseline cases and the twelve controls below:

```sh
dune runtest --root ftq_vm/ocaml
```

One listing by hand:

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Audit/Resource/PaperInputs/components/GE2021Surface27/one.sysprog --json --validate-resources
```

Compilation uses each fixture's `.qec`, `.machine` and `.sysspec` inputs; [the compiler guide](../../../../../compiler/README.md) explains the direct text entry point. The twelve controls change one machine field of the surface-25 one-round listing: each of the six capacities lowered below its use is refused (`CAPACITY_NOT_ADMITTED`), and each of the six primitive latencies raised by 1 ns is refused (`QUBIT_BUSY`, or `PROGRAM_BUDGET` for the decoder latency). These circuits request no magic states, so they do not test factory capacity or production time.

## What the checks mean

- **Resource replay:** allocation/release, timing and declared services for the supplied listing, within the VM's supported scope.
- **Formula agreement:** an independent calculation checks these simple serialized schedules.
- **Negative controls:** deliberately insufficient resources must be rejected.
- **Separate obligations:** quantum meaning, code protection, full caller composition and full-paper success are not established by these component results.

The [LP24/BB18 guide](CainXu2026Codes/README.md) provides the corresponding actual-code construction checks. Components cannot simply be summed into a paper estimate: resident data, maintenance, overlapping callers and factory outputs can change peak demand.

<details>
<summary>Historical optimization and proof evidence</summary>

The recorded surface-25 fast schedule traded more qubits for time: **1,133 qubits and 212,175 ns**, versus **626 qubits and 1,261,000 ns** for its baseline. A routing-work calculation gave a **189,000 ns floor** under that same machine's routing capacity. The chosen schedule did not prove global optimality.

[SCALABILITY_AUDIT.json](SCALABILITY_AUDIT.json) preserves the September 13 checkpoints for repeated calls, source binding, ownership, memory and service composition, including their exact limits. [LEAN_PROBE.json](LEAN_PROBE.json) records an earlier failed Lean admission probe.

The surface-25 proof modules were subsequently moved to the local, untracked `archive/Gidney2025_Surface25` directory; they are not shipped with a clone. Their historical pass records are not claims about currently built proof targets. Current reusable examples live under [FormalRV/Examples](../../../../Examples/README.md); follow each example's own guide and evidence.

</details>
