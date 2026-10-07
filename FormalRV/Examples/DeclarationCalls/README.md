# Opaque call declaration transport

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The compiler's declaration traversal used guessed trailing argument positions, added private bases
again, and left callee formals unsubstituted. Unknown callees silently contributed zero. Nine focused
controls failed before the change. `Sys_ast.call_totals` now instantiates the same public declaration
used by the renderer, pairing actuals with the callee's declared formals simultaneously. Missing or
ambiguous callees, duplicate formals and incorrect arities raise explicit errors.

[DeclarationCall.lean](../../Compile/Lowering/Calls/DeclarationCall.lean) reuses `CallSubstitution.index_eval` for all four register extents.
It proves that an accepted instantiation has the same value in the caller as the callee declaration
under argument binding, for arbitrary environments. A child's local bound therefore transports to
the caller without reopening the child's instructions. The child still must prove its declaration;
this rule never assumes that an arbitrary supplied declaration describes a correct body.

`Bindings.lean` exports actual compiler formal lists, arguments, public declarations and inferred
caller declarations. `Proofs.lean` checks these substitutions and derives their interpretation for
every caller environment and each register field. Ordinary arguments, nonfinal private-frame
arguments, all three frame namespaces, and caller globals are covered.

The four SysProg files are outputs of the production declaration and scheduler passes on physical
gadget ASTs. They are not full QEC compilation examples. `prepare` has three formals, ordered
`rv_pabase, width, unused`. Its calls allocate two qubits at base 0 and four at base 10, then explicitly
release them. The program declares 14 historical ancilla addresses, not 14 simultaneous qubits.

| Profile | Machine qubits | Ancilla bandwidth | Preparation latency | Call starts | Peak/reserved qubits | Completion |
|---|---:|---:|---:|---|---:|---:|
| parallel | 8 | 8 qubits/us | 1000 ns | 0, 0 ns | 6 | 1000 ns |
| qubits_limited | 4 | 8 qubits/us | 1000 ns | 0, 1000 ns | 4 | 2000 ns |
| bandwidth_limited | 8 | 6 qubits/us | 1000 ns | 0, 1000 ns | 4 | 2000 ns |
| slower | 8 | 4 qubits/us | 2000 ns | 0, 0 ns | 6 | 2000 ns |

Memory uses each invocation's locally proved private peak (2 or 4), reserved throughout its call.
The common authored gadget budget is a looser upper bound of 4. Borrowed inputs would remain charged
to the caller exactly once. Full footprint exclusion remains in force throughout every call.

Services use the declared complete call profile. At 1000 ns, each `prepare` reserves 4 qubits/us.
Consequently the bandwidth-limited machine cannot overlap the calls even though the primitive
requests alone would require only 2+4=6 qubits/us. At 2000 ns each profile is 2 qubits/us and both
calls fit a machine bandwidth of 4. This is the intended cost of opaque service reservations.

`Resources.lean` creates canonical physical and source-aware VM certificates for all four files.
`Proofs.lean` checks physical observations, whole-call reserved peaks, and refusal when two concurrent
four-unit service profiles are placed on a six-unit machine. The independent VM checks the same
results, exact allocated/returned names, arity, declaration bounds and alias rejection. Its JSON
audit is not an input to the proofs. These observations are concrete upper/admission results;
schedule-independent lower bounds for these call instances are not established here.

Remaining scope: the public frame declaration must still be proved against the callee's emitted
body. Universal correctness of the whole declaration traversal, QEC lowering and SSA preservation
remains open. The new transport theorem reuses a correct local declaration; it does not replace
that obligation or prove the OCaml simplifier universally.

Reproduce with the OCaml switch active:

Validation: the Lean integration build passed (3809 jobs), compiler regressions passed, and all
309 VM tests passed. The 17 new explicit proof gates use only standard Lean axioms.

```powershell
Push-Location compiler
dune exec test/declaration_calls.exe -- --export ../FormalRV/Examples/DeclarationCalls ../FormalRV/Examples/PhysicalRanges/fast.sysprog
Pop-Location
lake build FormalRV.Examples.DeclarationCalls.Proofs
python -m unittest ftq_vm.test_declaration_calls
python scripts/vm_audits/audit_declaration_calls.py FormalRV/Examples/DeclarationCalls/VM_AUDIT.json
```

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.DeclarationCalls.Proofs
python -m unittest ftq_vm.test_declaration_calls
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
