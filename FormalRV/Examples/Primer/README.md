# Quantum specifications by example

[Project overview](../../../README.md) · [All examples](../README.md) · [Compiler](../../../compiler/README.md)

Four small calculations connect a program, its specification and its proof.
The [source library](primer.prog) and [compiled PPM library](primer.qppm) contain
the gadgets below. They are libraries: checking an empty top-level program would
not check their gadget contracts.

## 1. Move a qubit with two controlled gates

This is the saved `deferMz` gadget and its specification:

```python
gadget deferMz[q: max(a, w) + 1](a, w):
  CX(a, w)
  CX(w, a)

spec deferMz:
  ∀ v < 2 .
    requires   a ≠ w  ∧  a < dim  ∧  w < dim
    assumes    {{ |v⟩_q[a] ⊗ |0⟩_q[w] }}
    ensures    {{ |0⟩_q[a] ⊗ |v⟩_q[w] }}
    outcomes   none
    resource   { toffoli: 0, t: 0, clifford: 2, rot: 0, meas: 0,
                 depth: 2, width: 1, ops: 2 }
```

Take `a = 0`, `w = 1`, `dim = 2`. A controlled-X leaves its control unchanged
and XORs that bit into its target. The two gate rules give:

```math
\{|v\rangle_0|0\rangle_1\}\;\mathrm{CX}(0,1)\;\{|v\rangle_0|v\rangle_1\}.
```

```math
\{|v\rangle_0|v\rangle_1\}\;\mathrm{CX}(1,0)\;\{|0\rangle_0|v\rangle_1\}.
```

The second assertion follows from $`v\oplus v=0`$. The intermediate assertions
match, so the **Hoare sequence rule** gives the gadget's contract:

```math
\{|v\rangle_0|0\rangle_1\}\;\mathrm{CX}(0,1);\mathrm{CX}(1,0)\;\{|0\rangle_0|v\rangle_1\}.
```

For `v = 1`, the entire calculation is $`|10\rangle\to|11\rangle\to|01\rangle`$.
Linearity also explains what happens to a superposition:

```math
\frac{|00\rangle+|10\rangle}{\sqrt2}
\longrightarrow\frac{|00\rangle+|11\rangle}{\sqrt2}
\longrightarrow\frac{|00\rangle+|01\rangle}{\sqrt2}.
```

The state moves from the first qubit to the second. The middle state is
entangled; the operation does not create two independent copies. Both gates
touch both wires, so they run in sequence: two Clifford operations, depth two,
and no measurement. Here `width: 1` counts simultaneous operations, not qubits.

[Proof/BasisRows.lean](Proof/BasisRows.lean) proves the parsed basis-state contract
(`deferMz_correct`); [Resource.lean](Resource.lean) checks its resource fields
and rejects deliberately wrong counts.

## 2. Measure, record the result, and reset

The compiled `mz` body makes the classical dependency explicit:

```python
gadget mz(q0, cb):
  measure Z q[q0] -> c[cb]
  when c[cb]:
    frame X q[q0]
```

Its exact source contract includes the measurement probabilities:

```python
spec mz:
  requires   q0 < dim  ∧  0 < phaseDen  ∧  cb + 2 ≤ dim  ∧  q0 + 1 ≤ cb
  assumes    {{ (cos(theta) * |0⟩_q[q0])
                + ((ω(phaseNum, phaseDen) * sin(theta)) * |1⟩_q[q0]) }}
  ensures    {{ |0⟩_q[q0] }}
  outcomes   Pr[ c[cb] = 0 ] = (cos(theta))^2  ∧  Pr[ c[cb] = 1 ] = (sin(theta))^2
  resource   { toffoli: 0, t: 0, clifford: 1, rot: 0, meas: 1,
               depth: 2, width: 1, ops: 2, qubits: 1 }
```

Choose `q0 = 0`, `cb = 1`, `dim = 3`, `theta = pi/6`, `phaseNum = 1` and
`phaseDen = 4`. Since $`\omega(a,b)=e^{2\pi i a/b}`$, the input is

```math
\frac{\sqrt3}{2}|0\rangle+\frac{i}{2}|1\rangle.
```

Square each amplitude's magnitude to calculate the two branches:

| Recorded bit | Probability | State after measurement | Conditional correction | Final data state |
|---|---:|---|---|---|
| `0` | $`3/4`$ | $`\lvert0\rangle`$ | None | $`\lvert0\rangle`$ |
| `1` | $`1/4`$ | $`\lvert1\rangle`$ up to phase | $`X\lvert1\rangle=\lvert0\rangle`$ | $`\lvert0\rangle`$ |

Both branches establish the same quantum postcondition. Keeping the classical
record, the final joint density matrix is

```math
|0\rangle\langle0|_q\otimes
\left(\frac34|0\rangle\langle0|_c+\frac14|1\rangle\langle1|_c\right).
```

Resetting the data therefore preserves the recorded outcome. A `frame X`
tracks the correction in the Pauli frame; later operations must respect it.
The source cost counts one conditional Clifford operation even though the
`0` branch does not take it.

[MzPPMSpecSat.lean](MzPPMSpecSat.lean) proves the compiled gadget's **ideal
reset postcondition**, using the clean, distinct measurement helper at `cb + 1`.
The specification's unnamed wires start in zero. The probability table above
is a direct Born-rule calculation; the existing
[outcome-transfer theorem](MzArtifactCheckedCompilation.lean) takes the source
outcome proof as a premise. The noisy compiled row has error margins around
these ideal probabilities.

## 3. Compose rotations and add error budgets

The saved PPM loop is:

```python
gadget rzLadder(n, q0, j):
  for 0 <= i < n:
    ppmrot(-pi/2^(j+1)) Z q[q0] with tSynth[j+1] magic states anc[0,synthAnc[j+1]) c[0,synthBits[j+1])
```

Use this **normalized documentation contract** to read the error bound. The
saved contract uses the unnormalized ket `|0⟩ + |1⟩`; the following norm-one
version makes the trace-norm calculation explicit:

```python
spec rzLadder:
  requires   q0 < dim  ∧  3 ≤ j
  assumes    {{ |+⟩_q[q0] }}
  ensures    {{ (1 / sqrt(2)) * (|0⟩_q[q0] + (ω(-n, 2^(j+1)) * |1⟩_q[q0])) }}
    within ||Tr_anc(.)||_1 <= (n·synthEps[j+1]) + 2 * (pL * NL_rzLadder(n, q0, j) + pT * NT_rzLadder(n, q0, j) + pI * N_I)
  outcomes   none
  resource   { meas: 0, frame: 0, magicT: n·tSynth[j+1], synthEps: n·synthEps[j+1] }
```

Take `n = 2`, `q0 = 0`, `j = 3`. The convention is
$`\mathrm{ppmrot}(\theta)Z=e^{-i\theta Z}`$. Each step changes the relative
phase by $`-\pi/8`$. Ignoring a common global phase, the intermediate states are

```math
\frac{|0\rangle+|1\rangle}{\sqrt2}
\longrightarrow\frac{|0\rangle+e^{-i\pi/8}|1\rangle}{\sqrt2}
\longrightarrow\frac{|0\rangle+e^{-i\pi/4}|1\rangle}{\sqrt2}.
```

Suppose each synthesis implementation guarantees trace-norm error at most
$`\epsilon`$ on normalized inputs, including any reference wires. Its temporary
wires must be clean and disjoint, and cleaned before reuse. The approximate
sequence rule adds the two errors: channels contract trace distance, and the
triangle inequality contributes one new $`\epsilon`$ at each step.

```math
E_{\mathrm{synthesis}}\le\epsilon+\epsilon=2\epsilon.
```

The header counts $`N_L=2\,\mathrm{synthBits}[4]`$ logical locations,
$`N_T=2\,\mathrm{tSynth}[4]`$ magic-state locations and $`N_I=V`$ idle locations.
If each noise channel is trace preserving and differs from identity by at most
twice its location's rate, another triangle-inequality argument gives

```math
E\le2\epsilon+2(p_LN_L+p_TN_T+p_IN_I).
```

For a **conditional arithmetic example**, suppose a synthesis certificate
supplies `tSynth[4] = synthBits[4] = 40`, `synthEps[4] = 0.0001`, and the
execution has 100 idle locations:

| Location kind | Count | Assumed rate | Count × rate |
|---|---:|---:|---:|
| Logical | 80 | 0.000001 | 0.000080 |
| Magic state | 80 | 0.0000001 | 0.000008 |
| Idle | 100 | 0.00000001 | 0.000001 |

```math
E\le2(0.0001)+2(0.000080+0.000008+0.000001)=0.000378.
```

This budgets 80 T states. It is an arithmetic illustration, not a claim that
these particular synthesis and noise certificates have been supplied. The
`meas: 0` field counts explicit PPM measurement commands; it does not erase
measurements inside synthesis. No independent-fault assumption is needed for
the additive noise argument.

[Proof/LadderAndReleaseRows.lean](Proof/LadderAndReleaseRows.lean) proves the exact source rotation behavior. The
[located-noise theorem](../../Descent/Passes/Noise/LocatedNoise.lean) supplies the
conditional additive noise rule; it does not itself certify a synthesis
implementation. [RzDropApproximation.lean](RzDropApproximation.lean) concerns
the different optimization of dropping rotations and uses a different norm.

## 4. Fuse a recognizable gate pattern

On distinct wires, this source pattern implements a controlled-Z:

```python
H(1)
CX(0, 1)
H(1)
```

Check the four basis inputs. The middle column includes the first H and the CX:

| Input | After H, then CX | After the final H |
|---|---|---|
| $`\lvert00\rangle`$ | $`(\lvert00\rangle+\lvert01\rangle)/\sqrt2`$ | $`\lvert00\rangle`$ |
| $`\lvert01\rangle`$ | $`(\lvert00\rangle-\lvert01\rangle)/\sqrt2`$ | $`\lvert01\rangle`$ |
| $`\lvert10\rangle`$ | $`(\lvert10\rangle+\lvert11\rangle)/\sqrt2`$ | $`\lvert10\rangle`$ |
| $`\lvert11\rangle`$ | $`(\lvert11\rangle-\lvert10\rangle)/\sqrt2`$ | $`-\lvert11\rangle`$ |

Only `11` acquires a minus sign. Equality on these four basis vectors extends
by linearity to every input, including superpositions:

```math
H_1\,\mathrm{CX}_{0,1}\,H_1=\mathrm{CZ}_{0,1}.
```

The optional `fuse-hcxh` pass recognizes the lowered pattern and selects a
surgery CZ. [The matcher](../../Compile/Passes/Fuse/FusePass.lean),
[gate algebra](../../Compile/Passes/Fuse/FusionAlgebra.lean) and
[pass theorem](../../Compile/Passes/Fuse/FusePassSound.lean) separate recognition,
the matrix identity and preservation of successful executions. The matrix
identity alone is not a physical resource proof: helper allocation, extraction,
decoding and machine contention still determine the resulting schedule's cost.

## Reproduce the checks

From the repository root, view the complete stage through its build list:

```sh
python -X utf8 scripts/program_sources.py join FormalRV/Examples/Primer/primer.prog
python -X utf8 scripts/program_sources.py join FormalRV/Examples/Primer/primer.qppm
```

With the repository's pinned Lean toolchain and dependencies installed:

```sh
lake build FormalRV.Examples.Primer.Proof FormalRV.Examples.Primer.Resource
lake build FormalRV.Examples.Primer.MzPPMSpecSat
lake build FormalRV.Compile.Passes.Fuse.FusePassSound
lake build FormalRV.Descent.Passes.Noise.LocatedNoise
```

These targets check the stated proof components, not the hypothetical numeric
synthesis certificate in example 3. Source-stage edits may not invalidate a
cached proof build automatically; after changing a source, re-elaborate its
reader directly, for example `lake env lean FormalRV/Examples/Primer/Proof/BasisRows.lean` and the other parts under `Proof/`.

The existing compiler regression includes the H-CX-H pattern. From `compiler/`:

```sh
dune exec test/qppm_to_qec/fused_cx.exe
```

Continue with the [compiler pipeline](../../../compiler/README.md) and the
[VM's resource examples](../../../ftq_vm/README.md) to connect logical counts
to a physical schedule and its independently checked machine budget.
