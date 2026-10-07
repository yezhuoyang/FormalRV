# Explicit release, historical SSA, and local gadget retirement

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Release makes physical capacity available again; it does not permit reuse of an old virtual allocation or record identity. These examples check retirement and history across sequential uses, loops, and calls.

## Current evidence boundary

The earlier checkpoint below names proof files that are no longer present: `ChannelControls.lean`, `Channels.lean`, `SystemTraceRetirement.lean`. Those claims do not provide a current certificate.

Current local source: [Controls.lean](Controls.lean), [Parametric.lean](Parametric.lean), [Proofs.lean](Proofs.lean). File presence is an inventory check, not a fresh proof build.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.LifetimeRetirement.Proofs
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

The canonical resource-certificate command now generates two additional checked declarations:
`executed_trace_ssa_checked` and `retired_ancilla_names`. For every explicit release occurrence,
the second declaration proves that the released name is absent from every later instruction's
complete lifetime footprint and from the final live ledger. Both ordinary certificates and
instruction-ID-reordered certificates use the same theorem. A certificate emits one universally
quantified theorem, not a separate proof for every release.

This closes the missing inference from successful lifetime execution plus historical SSA to
permanent retirement. It does not claim universal correctness of the OCaml compiler.

## Canonical proof path

- [LifetimeRetirement.lean](../../QParamSpecSys/SSA/LifetimeRetirement.lean) reuses the existing lifetime transition, physical-pool
  realization, and whole-trace SSA definitions. Every live private name has a prior allocation
  origin. SSA prevents reopening that name, and ownership prevents later use, routing, or release.
  Factory workspace is included in the historical allocation set.
- [CallRetirement.lean](../../QParamSpecSys/CallMemory/CallRetirement.lean) derives private/borrowed separation from the existing named
  gadget storage contract. The caller does not need to inspect the implementation or prove that
  each released name was not borrowed. Local historical SSA remains an explicit proof input.
- `Compile/SystemTraceRetirement.lean` connects this footprint conclusion to the existing Kraus
  partial-trace rule for a suffix of locally interpreted operations. It holds for arbitrary input
  matrices, including correlations with the discarded port. The quantum locality/refinement
  contracts are still required; resource footprints alone do not establish operator semantics.
- `Proofs.lean` uses the generated declarations for five actual admitted programs. The reuse
  example also proves that its eight historical ancilla names admit a physical-pool realization
  exactly when at least four slots are supplied.
- `Parametric.lean` proves allocation history, SSA, and retirement for the existing batch storage
  family at arbitrary loop length, ancilla base, start time, and admitted machine context. It also
  composes any list of varying child batches from disjoint historical name intervals, reusing
  `CompositionalSSA.flatMap_checked`. Neither proof unrolls the loop. Zero trips are included.

The symbolic batch period is `max resetNs gate1qNs`. Its context checks positive primitive
durations, two-qubit capacity, and the existing service profile against every machine supply
axis. Ancilla preparation demand is `ratePerUs 1 resetNs`; this example has no decoder,
classical, routing, or factory work. Such zero demands do not establish nonzero service behavior:
the compiled split and factory examples below exercise those resources separately.

## Independent runtime checks

All times below are nanoseconds and peaks are simultaneously allocated physical qubits.
`VM_AUDIT.json` records complete VM admission results and hashes of the actual input files.

| Existing SysProg example | Completion | Peak | Retired private names |
| --- | ---: | ---: | ---: |
| SplitBinding/split1000 | 7700 | 5 | 4 |
| SplitBinding/split2000 | 12700 | 5 | 4 |
| SplitBinding/split_serial_decoder | 14300 | 5 | 4 |
| SystemAudit/reuse | 2000 | 4 | 8 |
| SystemAudit/factory | 6000 | 4 | 3 |
| GadgetServices/quantified_nested_fast_prepare | 2000 | 2 | 5 |
| GadgetServices/quantified_nested_gate_limited | 4500 | 2 | 5 |
| GadgetServices/quantified_nested_slow_prepare | 8750 | 2 | 5 |

The three nested fixtures use `(resetNs, gate1qNs)` of `(400,100)`, `(250,900)`, and
`(1750,100)`. Tests additionally instantiate child counts `(0,0)`, `(0,2)`, `(3,2)`, and
`(257,11)`, with shifted epochs. They check the manually calculated completion
`epoch + (left + right) * max(resetNs, gate1qNs)`, peak, retired-name count, and ancilla rate.

Negative tests show why neither lifetime accounting nor SSA alone suffices. The local lifetime
runner permits reopening a freed name, while historical SSA rejects it. A borrowed input must
not be silently classified as private. Uses before preparation finishes or after release are
rejected. Reusing a factory workspace name fails with `SSA_REALLOCATION`; allocating a fresh
name after release reuses the physical capacity successfully. `Controls.lean` checks the first
three distinctions in the kernel, and `ftq_vm/test_retirement.py` checks actual text artifacts.

Reproduce the Lean checks with:

```text
lake build FormalRV.Examples.LifetimeRetirement.Controls FormalRV.Examples.LifetimeRetirement.Parametric
```

Reproduce the independent audit and VM suite with:

```text
python scripts/vm_audits/audit_retirement.py FormalRV/Examples/LifetimeRetirement/VM_AUDIT.json
python -m unittest discover -s ftq_vm -p 'test_*.py'
```

The new modules contain 31 `#verify_clean` gates, in addition to two generated gates per
admitted namespace. The targeted integration build and the independent VM tests check separate
claims: the VM output is never used as a Lean proof premise.

Validation on 2026-09-10: the targeted integration build passed (4,229 jobs), all new clean
gates passed, and the full VM suite passed 283 tests. The retirement audit records eight
unchanged input artifacts. No OCaml lowering code was changed in this increment.

## Remaining universal obligations

These results derive permanent retirement from admitted execution and historical SSA. They do
not prove that every OCaml lowering branch produces admissible output or preserves QEC quantum
semantics. The remaining universal endpoint must connect the actual lowering branches to their
quantum interpretation, including guarded record effects, and establish compiler context/SSA
preservation by structural induction. The partial-trace theorem requires a supplied tensor
partition and proved local operators; it does not infer them from qubit names. Existing machine,
protocol, bandwidth, scheduling, and mandatory-work lower-bound gates remain necessary.

</details>
