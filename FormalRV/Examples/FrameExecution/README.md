# Executable source-linked logical frames

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`compiler/test/frame_execution.ml` exports the four complete `.qec` / `.sysprog`
programs below directly through R2, with explicit machine and program specifications.
Each performs one declared logical Pauli frame on one data block.

| Program | Source representative | Physical qubits | Exact runtime |
|---|---|---:|---:|
| steane_x | X[0]X[1]X[2] | 7 | 50 ns |
| steane_y | -Y[0]Y[1]Y[2] | 7 | 125 ns |
| five_y | Y[0]Y[1]Y[2]Y[3]Y[4] | 5 | 80 ns |
| negative_x | -X[0]X[1]X[2] | 7 | 75 ns |

The exact runtimes have concrete upper certificates and lower bounds for every
independently admitted reordering/retiming of the same instruction. Data-qubit lower
bounds match the certified peaks. No sequential multi-instruction optimality claim
is inferred from these single-instruction examples.

## Quantum execution

[SystemFrameExecution.lean](../../Compile/System/Physical/SystemFrameExecution.lean) extends the existing executor's leaf interface
with a strict reader for annotated data frames. It reuses `SystemConsumer.frameWord`,
`DirectFrame.Receipt`, the signed Pauli matrices and the existing proof that global
phase cancels in density-matrix action. Non-frame opcodes retain the supplied physical
reader. Invalid annotations, hidden workspace/writes, or invalid read bands cause an
explicit error; they do not become identity operations.

The generic receipt theorem now establishes actual successful `SystemInstrument.execute`
results, including the entire quantum matrix and unchanged classical records. Its
conditional form uses the existing source selector proof: each read band is an XOR,
and separate bands are conjoined. Accepted frame steps preserve positivity and total
quantum weight. `Certificates.lean` proves complete quantum executions for all four
actual compiled programs, for arbitrary input matrices and records, together with
their separate canonical machine certificates.

## Conditional-frame compiler fix

R2 previously placed overlapping, duplicate or possibly empty selector bands directly
on one frame operation. Such an operation fails canonical record-band admission.
The corrected `CondFrame` branch reuses ordinary guard lowering for those cases.
Each transfer is valid; the original parity groups stay on the guard. Known positive,
disjoint selectors retain the compact direct-frame lowering.

The `conditional_slow` / `conditional_fast` files contain the actual lowering of a
QEC conditional-frame fragment, preceded by a manually authored two-measurement/decode
test harness. They are not represented as full QEC compiler exports. Their generated
`*_source.lean` files preserve the original fragment. The selected paths have:

| Profile | Frame latency | Classical capacity | Skipped finish | Taken finish | Peak |
|---|---:|---:|---:|---:|---:|
| slow | 2000 ns | 2 bits/us | 5500 ns | 7500 ns | 7 qubits |
| fast | 500 ns | 6 bits/us | 4000 ns | 4500 ns | 7 qubits |

At n=2, transfers carry c[0:1] and c[1] separately. Reserved rates are 1+1 bits/us
on the slow machine and 4+2 bits/us on the fast machine. Reducing fast capacity to
5 bits/us is rejected by Lean. The four `*_taken` / `*_skipped` path certificates
and inferred guard-boundary plans are checked in `Controls.lean`. The latter covers
n=0,1,2, including an empty first parity group. The independent quantum audit checks
all four measurement outcomes against the original grouped predicate.

`QuantumControls.lean` now proves complete execution of both actual harness files,
for n=0,1,2 and arbitrary input matrices and records. Its result explicitly lists all
four unnormalized measurement outcomes after the source-linked conditional frame.
The two measurements and decoder are read from the actual target; the decoder's ideal
identity action does not remove its admission obligations. Separate checks reject zero
decoder capacity, insufficient classical capacity, a one-nanosecond decoding delay,
and a missing decode operation.

## Reusing local proofs in an entangled caller

[SystemFrameGuard.lean](../../Compile/System/Physical/SystemFrameGuard.lean) connects the new frame reader to the existing inferred
guard plans. `SystemGuardAssembly.prefix_identity_of` and `read_execution_of` expose
the existing syntax walk for readers with proved classical-service behavior. Their
old physical-reader interfaces remain available. Timed events and payloads stay in the
same plan, even when their ideal quantum action is identity.

[SystemFrameSpectators.lean](../../Compile/System/Physical/SystemFrameSpectators.lean) lifts frame execution through every coherent
spectator block, using the existing matrix and interpreter transport theorems. Its
opaque-call and summary rules retain full records, outcomes and errors. The local
gadget proof is independent of spectator dimension and does not assume a product input.
`Spectators.lean` applies the summary rule to the proved conditional harness: one
local proof determines the four complete caller output matrices for either profile.

Caller storage still needs resource admission. The independent eight-qubit audit adds
one explicitly declared data qubit, checks a non-product input and preservation of the
spectator marginal, and verifies peak eight. Leaving the machine at seven qubits is
rejected. The original seven-qubit certificates describe the local harness only.

## Validation and boundary

```sh
lake build FormalRV.Examples.FrameExecution.Spectators FormalRV.Examples.GuardAssembly.Certificate
python -m unittest ftq_vm.test_frame_execution
python -m unittest discover -s ftq_vm
```

The independent VM checks machine limits and both conditional paths. A separate small
state-vector oracle checks actual frame annotations on every basis vector and a coherent
input, including the two negative source signs. The full compiler regression suite
checks the changed lowering branch.

The latest build passes 25 additional explicit proof gates, including complete guarded
execution and spectator composition; all 518 independent VM tests pass. This closes
the local frame, guard and spectator connections. Universal QEC compiler correctness
still needs the remaining source-linked lowering/context proofs and automatic assembly.
Native addressed-reader agreement, substitution and scheduling must also incorporate
the frame extension; spectator transport alone does not establish those properties.

## Check this example

The local [Controls.lean](Controls.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.FrameExecution.Controls
python -m unittest ftq_vm.test_frame_execution
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
