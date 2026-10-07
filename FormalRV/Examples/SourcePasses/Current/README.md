# Source admission and staged lowering

[Examples guide](../../README.md) · [Compiler](../../../../compiler/README.md) · [VM and syscalls](../../../../ftq_vm/README.md)

These fixtures preserve the loops and gadget calls in the real `LoopMerge` and
`GadgetLoop` QPPM examples. The compiler checks source interfaces, normalizes
binders, infers effects, then lowers the admitted source to QEC.

For example, a gadget that measures into `c[0]` has a classical-write effect;
a gadget containing only `skip` does not. This distinction must follow the actual
source being compiled, rather than a cached analysis of another program.
[Effects.lean](Effects.lean) contains the exported effect tables. It contains data,
not a proof that the OCaml analysis is correct. The earlier sibling `Audit.lean`
is no longer present, so it supplies no current certificate.

To regenerate into a review directory, run from `compiler/`:

```powershell
New-Item -ItemType Directory -Force _scratch/source-pass-review | Out-Null
dune exec test/source_passes.exe -- --examples ../FormalRV/Examples _scratch/source-pass-review
```

The executable also checks duplicate formals, reserved names, shadowed binders,
and source-dependent effects. Direct QEC exports omit the CLI resource census.
The neighboring [Before fixtures](../Before/README.md) preserve the original
bug and must not be regenerated.
