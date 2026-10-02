# DJ and Grover compilation proofs

This proof lane verifies the canonical `Examples/DJ/DJ.qppm` and
`Examples/Grover/Grover.qppm` **program rows**, using the specifications parsed
from their matching `.prog` files. It does not certify every unused imported
gadget specification or the downstream QEC/system compiler.

## Status

**Verified on 2026-09-06.** The combined Lake target completed successfully:
8,976 jobs, exit code 0. Both canonical program rows have checked actual-file
semantics, all eight verification clauses, the complete resource column, and
nonvacuous concrete witnesses. The aggregate also checks the existing transfer
example with a nonzero approximation budget.

Validation used an independent Lake workspace, with its dependency cache
rehashed and changed modules rebuilt. The final SHA-256 comparison matched all
751 local source, specification, and configuration inputs to the user's
workspace. The aggregate proof gates admit only `propext`, `Quot.sound`, and
`Classical.choice`.

Saved evidence: [build log](ComplicatedPrograms.build.log),
[input manifest](ComplicatedPrograms.sources.json), and
[workspace comparison](ComplicatedPrograms.source-check.json).

## What is proved

The source proof establishes the algorithmic state and probability claims.
Local gate certificates establish each emitted PPM fragment, with its actual
measurement records and applied frame corrections. Region and loop composition
combine those certificates without assuming whole-program target correctness.
The final transfer reuses the source specification and proves the target's parsed
state and outcome clauses. Separate allocation equations tie the model to the
actual file and the real circuit allocator.

DJ's result is its stated `Pr[c[0,n)=a]=1`, with the zeroed data band and final
minus state. Grover's result is the actual file's `groverProb(n,k)` expression,
proved equal to `sin((2*k+1)*asin(1/sqrt(2^n)))^2`. The theorem is parametric in
`k`; evaluation of the recursive specification expression requires fuel at least
`2*k+4`. This is specification-evaluator fuel, not an upper bound on circuit
iterations.

Both reachable programs use exact Clifford/T logical rules, so their quantum
compilation error and their probability error are **zero**. Absence of `within`
is checked as a zero bound; it is not treated as an unspecified tolerance.
The verification entry point also includes the existing
`ApproximateMeasurementArtifact.checked_semantic_spec`, which exercises a
nonzero quantum and probability budget, given the source state and outcome
specifications at the pre-compilation boundary. DJ and Grover also discharge
their source specifications. These results do not assign zero error
to arbitrary synthesized rotations or physical hardware.

## Explicit resources and admission

The original source requirements and the target's resource embedding must both
hold. Define `B = 6*n + 84*(n-3) + 96`, where subtraction is natural-number
subtraction.

| Program | VM ancilla handles | Internal record handles | Ambient embedding |
| --- | --- | --- | --- |
| DJ | `9*n+3` | `27*n+9` | `38*n+14` |
| Grover | `A=3*n+k*B` | `3*A` | `rec+14*n+4*k*B+1` |

DJ's verification theorem requires `n>0` and `38*n+14≤dim`; its probability
claim retains the parsed source requirement `a<2^n`. Grover's theorem requires
`F≥2*k+4`, `n≥2`, `n≤anc`, `anc+(n-2)≤rec`, `s<2^n`, and the embedding bound
in the table. The embedding admission is additional to the preserved source
`requires` clause; the old dimension bound alone is insufficient.

These quantities are parsed from the same `.qppm` resource row. They count
reservations, including conditional branches. The compact Toffoli fragment uses
21 prepared ancillas and 63 internal record slots. Calls and loop iterations use
fresh private VM handles; fixed source scratch qubits remain reusable data.
The physical embedding proves that the retained data/records, VM ancillas, and
internal records occupy disjoint regions. One final parity workspace belongs to
the interpreter. It is not an estimate of QEC syndrome traffic or latency.

The scoped interpreter is `ScopedInterpretation.denoteExact`: it resolves reached
calls, assigns fresh ancilla scopes, and uses the existing `toCircFresh` and
`Circ.toBaseCom`. The earlier flat inliner is not identified with this interpreter.
Independent compilation pins compare source compilation and the file after the
same real allocation, accounting for differences in local SSA spellings.
Grover's comparison factors through separately materialized source and target
syntax. Kernel-checked equations connect each value to its original computation
and prove equality after allocation. The generated syntax supplies candidates,
not proof evidence; this factoring reduces checker memory without changing the
public compiler-to-file statement.

## Reproduction and witnesses

From `C:/Users/yezhu/Documents/FormalRV`, the verified combined entry point is:

```powershell
$env:LEAN_NUM_THREADS='2'
lake build FormalRV.Audit.CompilationApproximation_2026_09_05.ComplicatedPrograms
```

The DJ witness uses `n=8, a=37, dim=318`. It proves the parsed precondition is
inhabited and specializes the eight-check theorem. The Grover witness uses
`n=4, k=2, s=11, anc=4, rec=6, dim=1695`, exercising both chain loops and two
Grover iterations. The proofs specialize parametric theorems; they do not attempt
to enumerate density matrices at those embedding sizes.

The proof gate rejects `sorryAx`, custom axioms, and native-decider trust. A DJ
negative control deletes the final readout frame and proves that the altered
artifact fails the independent compiler pin.

The public endpoints are `CompilationChecks.verified` and
`CompilationChecks.Verified.sound` in each example directory. The Grover witness's
`four_bit_requires_verified_fuel` uses exactly the same fuel and parameter context
as `four_bit_verified`.
