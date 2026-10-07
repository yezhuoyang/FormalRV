# A two-qubit encoded state: meaning and cost

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

This example prepares an encoded $`Y_+`$ state, checks its stabilizer with a fresh
ancilla, decodes the record, then explicitly releases all three qubits. It uses a
tiny declared code so that both the state and the schedule can be checked by hand.

## Three gates, two invariants

The code has stabilizer $`Z_0Z_1`$, logical $`X_0X_1`$, and logical $`Z_0`$. Preparation is

```math
|00\rangle \xrightarrow{H_0} \frac{|00\rangle+|10\rangle}{\sqrt2}
\xrightarrow{S_0} \frac{|00\rangle+i|10\rangle}{\sqrt2}
\xrightarrow{\mathrm{CNOT}_{0,1}} |\psi\rangle
=\frac{|00\rangle+i|11\rangle}{\sqrt2}.
```

Both $`(Z_0Z_1)|\psi\rangle=|\psi\rangle`$ and $`(Y_0X_1)|\psi\rangle=|\psi\rangle`$,
and $`\langle\psi|\psi\rangle=1`$. Replacing $`S`$ with $`S^\dagger`$ flips the second
eigenvalue: a small sign change alters the specification even if its resource cost
is unchanged.

## Why machine parameters matter

| Machine | Completion | Peak qubits | Changed assumption |
|---|---:|---:|---|
| `baseline` | 3100 ns | 3 | Route 500 ns; decode 200 ns; prepare 14 qubits/us |
| `slow_route` | 4100 ns | 3 | Route 1000 ns |
| `slow_decode` | 3800 ns | 3 | Decode 900 ns |
| `slow_prepare` | 3200 ns | 3 | Prepare 2 qubits/us |

These are illustrative machine assumptions, not paper estimates. The baseline
prepares data and check ancillas concurrently during 0–1000 ns, then pays:

```math
1000+200+500+200+500+400+100+200=3100\ \mathrm{ns}.
```

The terms are preparation, H/S, encoder route, encoder CNOT, check route, two check
CNOTs, measurement, and decoding. Slowing both routes adds 1000 ns. With ancilla
bandwidth 2, check preparation finishes at 2000 ns while the encoder finishes at
1900 ns, adding 100 ns. The three-qubit check route requires
$`\lceil1000\cdot3/500\rceil=6`$ qubits/us; one measured bit in 100 ns requires
10 bits/us.

## What the current proofs establish

| Source | Scope |
|---|---|
| [Correctness](Correctness.lean) | Normalization, the two eigenvalues, and the wrong-sign control |
| [Resources](Resources.lean) | Actual source/code binding and the four complete resource certificates |
| [Strict](Strict.lean) | Exact recognition of the four-operation encoder segment, including routing |
| [Maintained](Maintained.lean) | Encoder invariant supplies the ideal maintenance precondition in explicit canonical roles |
| [Automatic](Automatic.lean) | Reconstruction from each complete listing, without supplied gate indices |

The quantum conclusions concern the reconstructed local preparation and
maintenance circuit. General physical replay through register-role transport and
retirement remains a separate composition obligation. No live encoded output is
claimed after the final discards, and these examples do not prove the entire
OCaml compiler correct for arbitrary inputs.

Recheck from the repository root:

```powershell
lake build FormalRV.Examples.EncoderPhase.Automatic
python -m unittest ftq_vm.test_encoder_phase
```

The table records these fixtures' expected observations; re-run checks after
changing their machine or program inputs. Earlier guides named additional physical
execution and control modules that have since been retired; the five files above
are the current local proof inventory.
