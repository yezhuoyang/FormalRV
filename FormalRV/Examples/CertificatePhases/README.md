# Saved stages of the canonical resource certificate

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`Input.lean`, `Middle.lean`, and `Resource.lean` certify the existing one-round
`SharedMaintenance/b2_r1.sysprog` across separate imports. Its named calls and loops remain
in the source. The resulting certificate has the same type and obligations as the ordinary
`sys_certify_scheduled_resources` command, including opaque ownership, physical lifetimes,
SSA, protocol, service admission, machine binding and program budgets.

The option `sys.resource.phase` selects saved declarations:

| Phase | Obligations and data | Imports required |
| --- | --- | --- |
| 0 | All phases, preserving the original command interface | None |
| 1 | Exact input text, parsed source, machine and specification fields | None |
| 2 | Source completion, whole-call ownership, totals and factory declarations | 1 |
| 3 | Local call contracts and caller service/memory reservations | 1, 2 |
| 4 | Source-linked primitive trace and selected ordering | 1, 2 |
| 5 | SSA and physical lifetimes | 1, 2, 4 |
| 6 | Complete physical and source admission certificates | All earlier phases |

All files continue the same namespace. Each later phase proves equality with the complete
source text saved by phase 1, so changed machine values, contracts, witnesses or instructions
are rejected. The equality uses kernel reflexivity, avoiding a byte-by-byte decision proof.
Missing prerequisites fail construction; saving a phase never manufactures a final certificate.

`KernelCompletion.lean` separately offers `completion_by_kernel` for closed completion
obligations. It proves the same existing checker equation in the Lean kernel. Abstract-input
goals keep the structural assembler. The explicit name matters: adding an equally prioritized
elaborator to the old tactic syntax did not reliably select the new strategy.

`ownership_by_leaf_expansion` reuses the existing primitive-call exposure theorem and a checked
source-expansion equation. It rejects loop and nested-call bodies instead of unrolling them.
Whole-call exclusion remains required. `ChronologicalIdentity.witness` checks adjacent starts
and applies transitivity, preserving all timestamps, concurrent starts and occurrence IDs.

These changes cache build work within a local gadget proof. They do not replace parametric
composition or justify unfolding paper loops. The GE2021 extraction leaf uses separate input,
trace, local-contract, protocol, ownership and final-admission modules so expensive local
work can survive a later failure.

The scheduled generator uses `VerifiedResourceReindex.reindex` when connecting the physical
region to its equal selected source. Only the source-dependent proofs are transported;
the ledger and operations remain direct fields. This avoids repeating a large source
conversion merely to read a peak or completion bound.

Run `python -X utf8 FormalRV/Examples/CertificatePhases/audit.py --build`. The manifests list
proof modules, build logs and external SysProg inputs. The shared builder refreshes stale
dependencies before callers, rejects edits during compilation, and requires a complete,
current success log. The gate independently imports all checked declarations, binds the
saved source to freshly read text, compares the complete small certificate with the VM
(9 qubits, 20,400 ns), and rejects both a
changed machine and an attempt to finish with missing intermediate stages.

## Check this example

The local [Resource.lean](Resource.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.CertificatePhases.Resource
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
