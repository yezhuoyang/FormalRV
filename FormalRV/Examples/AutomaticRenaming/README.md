# AutomaticRenaming: a loop variable that shadows a parameter

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

[`nested.qppm`](nested.qppm) has a global parameter `i` and, inside a gadget, a loop over the same name:

```
params i
code surface d=1
witness i=0
gadget probe(offset):
  for i <= i < i+2:
    measure Z data[offset+i] -> c[i]
program[q: 4, c: 4]:
  probe(0)
```

The bounds `i` and `i+2` read the global value, the body reads the loop variable. The compiler renames the loop
variable to a name that occurs nowhere in the source, here `qecLoop0`. The bounds and reads after the loop keep
the global `i`. A program without shadowing is returned unchanged.

Before the renaming, the compiler checks that no gadget relies on a local name of its caller
([CallScopeIntegrity](../CallScopeIntegrity/README.md)). It checks the scopes again afterwards.

## The schedule by hand

At `i = 0` the loop has two iterations of 9400 ns:

| Work | Time |
| --- | ---: |
| Prepare one ancilla, then H | 1100 ns |
| Prepare two scratch ancillas | 1000 ns |
| Routed parity gadget, with its measurements | 4800 ns |
| Decode its two records | 1500 ns |
| Measure the parity output, then release all three ancillas | 1000 ns |

Both iterations take **18,800 ns**. Four persistent data qubits and three live ancillas give **7 peak qubits**.
The gadget borrows two data qubits for its whole call and uses three private ancillas, so its own bound is five.
The peak services are one gate, one decoder, 2 bits/us of classical data, 3 qubits/us of routing and 2 qubits/us
of preparation. No magic factory is used. The schedule is not claimed to be the shortest.

## Files and checks

| File | Content |
|---|---|
| [`nested.qppm`](nested.qppm), [`nested.machine`](nested.machine) | The source and its test machine |
| [`nested.qec`](nested.qec), [`nested.sysprog`](nested.sysprog) | Compiled stages. The listing has no `spec` blocks |
| [`Source.lean`](Source.lean) | The source before and after renaming, as Lean data |
| [`compiled_renaming.ml`](../../../compiler/test/export/compiled_renaming.ml) | The test that compiles the source |

The VM refuses the stored listing (`MISSING_SPEC`), because it states no budgets. The test writes `nested.qppm`,
`nested.qec` and `Source.lean` into a scratch folder:

```sh
cd compiler
mkdir -p _scratch/renaming
dune exec test/export/compiled_renaming.exe -- --export _scratch/renaming
```

[LoopRenaming.lean](../../Compile/Source/LoopRenaming.lean) proves that a fresh renaming preserves every index
(`index`) and, given equivalent bodies, the ascending, head-first and descending loops for every trip count.
That the bodies are equivalent has to be proved for each program. The OCaml code is tested, not proved.
