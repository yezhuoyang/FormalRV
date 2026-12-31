# Pinnacle: adding four partial sums and cleaning up

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Audit of the
paper](../../Audit/Pinnacle/README.md)

Pinnacle v2, Section VI.2.1 ([arXiv:2602.11457v2](https://arxiv.org/html/2602.11457v2)), adds partial accumulator values
in a binary tree and then uncomputes the other registers. This example is that step for four lanes.

[`AccumulatorReduction.prog`](AccumulatorReduction.prog) maps four residues `a, b, c, d < N` to
`((a+b+c+d) mod N, b, c, d)`:

```
gadget pnFourAccumulatorReduce[q: 4*(4*bits+6)](bits, N):
  pnAccumulatorAdd(bits, N, 0, 1) @ id()
  pnAccumulatorAdd(bits, N, 2, 3) @ id()
  pnAccumulatorAdd(bits, N, 0, 2) @ id()
  uncompute pnAccumulatorAdd(bits, N, 2, 3) @ id()
```

`pnAccumulatorAdd(bits, N, dst, src)` adds lane `src` into lane `dst` modulo `N`. The first two lines compute `a+b` in
lane 0 and `c+d` in lane 2, the third the full sum in lane 0, and the last restores `c` in lane 2. All workspace starts
and ends at zero.

A lane has `4*bits+6` wires. Bit `k` of its residue is on wire `1+3*k`; the other wires are workspace of the adder and a
temporary copy of the added residue. The adder is `maModMultConst` of the shared
[modular arithmetic library](../../Arithmetic/ModularAdder/README.md). The specification requires `1 <= bits`,
`1 < N <= 2^bits`, and `2^k mod N > 0` for all `k < bits`; the last holds for every odd `N > 1`.

[`AccumulatorReduction.qppm`](AccumulatorReduction.qppm) is the compiled stage.

## Check this example

[`pinnacle_reduction_cases.ml`](../../../compiler/analysis/system_sensitivity/pinnacle_reduction_cases.ml) reads the
source, compiles it, expands its gates and runs the `X`, `CX` and `CCX` gates on basis states. It compares every wire,
workspace included, for all valid inputs with `(bits, N)` = (2, 3), (3, 5) and (3, 7): 3⁴ + 5⁴ + 7⁴ = 3,107 cases. It
also counts the Toffoli gates, `4*bits*(10*(bits+1)+2)` by the `resource` line. With a forward addition in place of the
last line the sum is still right but lane 2 is not, and the comparison must fail.

```sh
cd compiler
dune exec analysis/system_sensitivity/pinnacle_reduction_cases.exe -- ../FormalRV/Examples/Pinnacle/AccumulatorReduction.prog
```

To compile the stage again and compare it with the stored one:

```sh
mkdir -p _scratch/pinnacle
dune exec bin/prepare_qppm.exe -- --source ../FormalRV/Examples/Pinnacle/AccumulatorReduction.prog -o _scratch/pinnacle/AccumulatorReduction.qppm
cd ..
python3 scripts/program_sources.py check FormalRV/Examples/Pinnacle/AccumulatorReduction.qppm compiler/_scratch/pinnacle/AccumulatorReduction.qppm
```

## Limits

- The specification is tested on these sizes; there is no Lean proof of it.
- The adder is a unitary one. The paper uses a measured adder, approximate residues and a more compact register layout.
- Residue generation, input streaming, the final uncomputation per prime and sampling are not part of the example. There
  is no `.qec` or `.sysprog` stage, so it says nothing about the qubits, runtime or error probability of the paper.

The state of the full audit is in its [semantic guide](../../Audit/Pinnacle/Semantic/README.md) and
[resource guide](../../Audit/Pinnacle/Resource/README.md).
