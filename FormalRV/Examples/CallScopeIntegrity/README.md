# CallScopeIntegrity: a gadget may not read its caller's local names

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

When a gadget body uses a name that is not one of its parameters, the layers read it differently. In `.qppm` and
`.qec` the callee inherits the local names of its caller. In a `.sysprog` listing it sees only its arguments and
the global parameters. The same program could therefore address two different qubits.

Example: with global `n = 0`, let `outer(n)` call `leaf()`, whose body addresses `data[n]`. The call `outer(1)`
addresses qubit 1 under the first convention and qubit 0 under the second. The compiler refuses this program,
with a reason that starts with `call scope:`. Pass `n` to `leaf` as an argument instead.

## The compiler check

[qppm_call_scope.ml](../../../compiler/lib/syntax/qppm_call_scope.ml) collects the names that each gadget uses
but does not declare, and follows the calls until nothing changes, cycles included. It then compares them with
the parameters and loop variables of every caller, also in gadgets that are never called and in loops with zero
trips. The check may refuse a harmless program; it does not silently choose a convention. It runs on the `.qppm`
source, before loop variables are renamed ([AutomaticRenaming](../AutomaticRenaming/README.md)). A `.qec`
program that is given to the next stage directly does not pass through it.

## The listing by hand

[`global_and_explicit.sysprog`](global_and_explicit.sysprog) shows the `.sysprog` convention. It is written by
hand, not compiled. The global value is `n = 0`, and the program calls `caller(1)`:

```
gadget caller[data: 2, ...](n) spans 200 ns:
  @0 ns  call globalLeaf()
  @100 ns  call explicitLeaf(n)
gadget globalLeaf[data: 2, ...]() spans 100 ns:
  @0 ns  H  data[n]
gadget explicitLeaf[data: 2, ...](n) spans 100 ns:
  @0 ns  H  data[n]
```

`globalLeaf` reads the global `n` and acts on `data[0]`. `explicitLeaf` receives 1 and acts on `data[1]`. The
two 100 ns gates give **2 qubits and 200 ns**.

## Checks

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
cd compiler
dune exec test/qppm_to_qec/call_scope_integrity.exe
dune exec test/qppm_to_qec/call_scope_integrity.exe -- --audit-source FILE.qppm
```

The first command validates the listing at 2 qubits and 200 ns
([case](../../../ftq_vm/ocaml/test/cases/call_scope_integrity.cases)). The second tests the compiler check:
direct and indirect capture, a chain of 80 gadgets, cycles, unused and empty bodies, and valid explicit
arguments. The third runs only the scope checks on a file of yours.

[CallScopeBoundary.lean](../../Compile/Source/CallScopeBoundary.lean) proves that both conventions give every
index the same value when no local name is captured (`call_agreement`, `index_agreement`). It also proves the
counterexample above (`implicit_capture_counterexample`) and its repair (`explicit_actual_agrees`). It does not
prove that the OCaml check always finds a capture; that part is tested.
