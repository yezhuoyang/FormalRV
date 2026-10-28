# Pinnacle accumulator reduction regression

This example isolates the four-lane accumulator-combination obligation in Pinnacle v2, Section VI.2.1 ([arXiv:2602.11457v2](https://arxiv.org/html/2602.11457v2)). The paper combines partial accumulator values in a binary tree, then uncomputes the other working registers. The example implements the reversible addition tree and restores its modified intermediate accumulator. It leaves each original non-root accumulator available for the paper's subsequent per-prime uncomputation.

The parameterized [source stage](AccumulatorReduction.prog) uses the existing `.prog` language and the shared [modular arithmetic library](../../Arithmetic/ModularAdder/README.md). There is no new syntax. Its four inputs are residues `a,b,c,d < N`; its output is `((a+b+c+d) mod N,b,c,d)`. The first layer adds lane 1 into lane 0 and lane 3 into lane 2; the second adds lane 2 into lane 0; the inverse of the lane-3-to-lane-2 addition restores lane 2. Every workspace bit starts and ends at zero.

This is a component regression, not a reconstructed Pinnacle factoring program or resource result. The shared unitary modular adder is used to test the combination and cleanup obligation; it is not Pinnacle's optimized measured adder, approximate residue representation, or compact working-register layout. The example does not implement residue generation, prime assignment, input streaming, Clifford-frame cleanup, final per-prime uncomputation or sampling. Its source order does not certify physical parallelism. It makes no claim about the paper's `kappa`, `Lambda`, qubit totals, runtime or error probability. No QEC or System stage is provided.

Each lane uses `4*bits+6` wires: its residue occupies positions `1+3*k`; the rest hold modular-adder workspace and a temporary coherent copy of the source residue. The imported addition requires `1 <= bits`, `1 < N <= 2^bits` and `2^k mod N > 0` for `0 <= k < bits`. These are explicit source preconditions; odd moduli greater than one satisfy the last condition.

The [OCaml regression](../../../compiler/analysis/system_sensitivity/pinnacle_reduction_cases.ml) reads and checks the actual source through the shared compiler, lowers it to QPPM, expands its gates with the existing `Source_events` extractor and executes only exact X, CX and CCX basis-state rules. It compares every wire, including all workspace, on the 3,107 valid input tuples for `(bits,N)=(2,3),(3,5),(3,7)`. A negative control replaces the final inverse addition with a forward addition: its root sum is still correct, but the sibling accumulator is corrupted, so full-register comparison must reject it. These finite regressions are not a parameterized Lean proof.

From the repository root, with the OCaml toolchain available:

```powershell
Set-Location compiler
dune exec --build-dir _build_pinnacle_20261017 analysis/system_sensitivity/pinnacle_reduction_cases.bc -- ../FormalRV/Examples/Pinnacle/AccumulatorReduction.prog
New-Item -ItemType Directory -Force _scratch/pinnacle-20261017 | Out-Null
dune exec --build-dir _build_pinnacle_20261017 bin/prepare_qppm.exe -- --source ../FormalRV/Examples/Pinnacle/AccumulatorReduction.prog -o _scratch/pinnacle-20261017/AccumulatorReduction.qppm
Set-Location ..
python3 scripts/program_sources.py check FormalRV/Examples/Pinnacle/AccumulatorReduction.qppm compiler/_scratch/pinnacle-20261017/AccumulatorReduction.qppm
```

The [QPPM stage](AccumulatorReduction.qppm) is compiler output. Compilation is a successful generation and parse milestone, not semantic or resource certification. The active paper audit's status and remaining gaps are recorded in its [Semantic guide](../../Audit/Pinnacle/Semantic/README.md) and [Resource guide](../../Audit/Pinnacle/Resource/README.md).
