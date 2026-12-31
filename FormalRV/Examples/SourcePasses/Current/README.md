# SourcePasses/Current: the effects of a gadget

[Examples](../../README.md) · [Compiler](../../../../compiler/README.md)

Before the compiler lowers a `.qppm` program to `.qec`, it checks the declared names, renames loop variables that hide
another name, and computes for each gadget whether it prepares magic states (`ports`) and whether it writes
measurement results to `c[…]` (`c`) or `m[…]` (`m`). In [`GadgetLoop.qppm`](../../QParamPPM/GadgetLoop.qppm) the
gadget `zzm` measures into `c[0]`:

```
gadget zzm(p, q):
  measure Z q[p] Z q[q] -> c[0]
  when c[0]:
    frame X q[q]
```

so its entry in [`Effects.lean`](Effects.lean) is

```lean
[("zzm", { ports := false, c := true, m := false })]
```

`LoopMerge.qppm` has no gadget and an empty table. The file is data written by the compiler; no theorem uses it.

## Check this example

From the repository root:

```sh
(cd compiler && dune build @test/qppm_to_qec/runtest-source_passes)
lake build FormalRV.Examples.SourcePasses.Current.Effects
```

[`source_passes.ml`](../../../../compiler/test/qppm_to_qec/source_passes.ml) requires that the compiler refuses duplicate and
reserved parameter names, that it renames a loop variable `n` inside a program with a parameter `n`, and that the
effects belong to the program at hand: `touch` with a measurement has `c = true`, `touch` with an empty body has not.

To write the table and the `.qec` of both programs again, use a scratch folder:

```sh
mkdir -p compiler/_scratch/source-passes
(cd compiler && dune exec test/qppm_to_qec/source_passes.exe -- --examples ../FormalRV/Examples _scratch/source-passes)
```
