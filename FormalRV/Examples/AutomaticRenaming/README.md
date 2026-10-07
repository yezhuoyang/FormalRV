# Automatic renaming checkpoint

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Production R1 now normalizes shadowed source loop binders before lowering. It
checks implicit call capture on the original source first, chooses names absent
from the complete source (including sum binders and generated-looking names),
and checks scope again after normalization. Bounds retain their enclosing scope;
post-loop reads retain their original meaning. Nested binders shadow the renaming
environment. Files already satisfying the scope rule are returned unchanged.

The GE2021 loop named `g` now passes normalization. The former BinderCapture
regression remains refused for its actual unresolved preparation alias, rather
than being silently accepted after renaming. Implicit callee capture also remains
a refusal. Renaming is not permission to bypass protocol or SSA checks.

## Actual compiled example

`nested.qppm` contains a loop whose binder shadows global `i`, inside a gadget.
`nested.machine` is the explicit test machine supplied to the compiler.
`nested.qec` and `nested.sysprog` are exported from production R1 and R2.
`Source.lean` contains serialized snapshots of the actual original and normalized
OCaml source ASTs. The test executable is `compiler/test/compiled_renaming.ml`.
Its gadget and program budgets are independently authored hand bounds.

At witness `i=0`, each of the two iterations takes 9400 ns:

| Work | Time |
| --- | ---: |
| Prepare one ancilla, then H | 1100 ns |
| Prepare two scratch ancillas | 1000 ns |
| Routed parity gadget, including measurements | 4800 ns |
| Decode its two records | 1500 ns |
| Measure the parity output; release all three ancillas | 1000 ns |

Four persistent data qubits plus three live ancillas give **7 peak qubits**.
Both iterations take **18,800 ns**. The gadget borrows two data qubits for its
whole call and uses three private ancillas, hence its encapsulated bound is five.
Required service peaks are one gate, one decoder, 2 bits/us classical traffic,
3 qubits/us routing, and 2 qubits/us preparation. No magic factory is used.

The independent VM checks these figures. `Proofs.lean` constructs the canonical
resource certificate from the emitted text and proves the observation and SSA
history. This schedule is a feasible upper bound; no optimality claim is made.

## Formal scope

[LoopRenaming.lean](../../Compile/Source/LoopRenaming.lean) proves fresh renaming of every supported source index
using the existing substitution theorem. It lifts body equivalence through the
actual ascending, head-first, and descending loop interpreters for arbitrary
natural trip counts. The body-equivalence premise includes calls and quantum
leaves; it is not silently discharged by a successful name check.

`RenamingEvidence.lean` checks that the actual normalized example snapshot is the
specified alpha-renaming of its original body, that the generated name is fresh,
and that parameters, witness, program, and dimensions are preserved. It does not
claim that finite snapshot checks prove the entire OCaml normalizer universally.

Still required for universal QEC→SysProg correctness: a complete implementation
refinement proof, including raw QEC API callers, every quantum/protocol lowering
rule, and automatic discharge of these body/call obligations. The new example is
a complete resource certificate, not a complete compiler quantum-correctness theorem.

## Paper status

`compiler/_scratch/resource-review/PAPER_RENAMING_CHECK.json` records actual
production CLI checks with source hashes and a diagnostic example machine:

- GE2021: its shadowed binder is repaired; full compilation exceeded 90 seconds.
- Gidney2025: still refuses an unresolved latest-record alias in `gLoop4Step`.
- CainXu2026: full compilation exceeded 90 seconds.

Timeouts are incomplete checks. These runs use an example machine, not a validated
paper architecture. No paper artifact was overwritten and no complete paper
resource proof is claimed.

The combined audit reproduces the compiled example and its source snapshots,
executes the VM corpus, runs Python controls, and freshly checks the Lean roots.
Its report is `compiler/_scratch/resource-review/AUTOMATIC_RENAMING_AUDIT.json`.

The settled audit passed **50 VM examples, 166 Python tests, and 14 fresh Lean
cleanliness checks**, with no source drift. It reproduced the 12 existing
maintenance artifacts and all five new renaming artifacts, including the actual
source snapshots. The full OCaml regression suite passed; the snapshot exporter
was rebuilt and checked again after adding the exported evidence.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.AutomaticRenaming.Proofs
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
