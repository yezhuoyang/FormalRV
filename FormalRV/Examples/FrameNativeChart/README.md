# Local frame proofs in native caller coordinates

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These are larger-caller harnesses derived from the conditional-frame files in
`FrameExecution`, which contain actual compiler-lowered QEC fragments. They are not
new full QEC compiler exports. The instruction bodies are unchanged; the declarations,
machine capacity and program qubit budget include additional live data spectators.

| Profile | Data identities, all initially live | Ancilla namespace capacity, unused | Native coordinates | Taken / skipped time |
|---|---:|---:|---:|---:|
| Slow | 8 | 1 | 9 | 7,500 / 5,500 ns |
| Fast | 9 | 2 | 11 | 4,500 / 4,000 ns |

Ancilla namespace capacity determines the offset of native data coordinates. It does
not allocate ancillas: this program requests none. Thus the maximum live qubit counts
are eight and nine, rather than nine and eleven. The general native matrix semantics
also covers arbitrary states of the inactive coordinates; that stronger mathematical
statement does not turn them into allocated qubits in the resource certificate.

The active local block consists of data 0 through 6. Measurements of data 0 and 1,
decoding, grouped conditional reads and the X frame on data 0 through 2 retain their
original meaning. Data 7, and data 8 in the fast profile, are live spectators. The
machine specifies every parameter with its unit. Frame latency is 2,000/500 ns and
classical bandwidth is 2/6 bits/us in the slow/fast profiles.

`Certificate.lean` reuses `FrameExecution/Spectators.lean`'s complete four-outcome
quantum proof. `SystemFrameChart` transports it through the existing native chart,
retaining the full caller matrix, all records and all outcome multiplicities. The
proof holds for every incoming matrix, including entanglement with spectators, and
for selector sizes 0, 1 and 2. No factorization or successful-execution premise is
needed in the final example theorem.

The shared rule `WireObservationPauli.chart` proves operator transport for arbitrary
signed Pauli words and bounded injective placements. It reuses existing tensor and
permutation laws; no matrix comparison or exhaustive permutation search is evaluated.
`SystemFrameChart.check` checks the actual local and native readers' Pauli words.
An operation that accesses data 7 is valid in the larger native register but is refused
as a member of the local seven-qubit gadget. Unsupported frame annotations cannot be
certified by matching failures.

The generic scoped rule uses `SystemInstrumentAudit` for sequences, loops and guards.
Calls remain opaque and supply their own proved transport contracts through the actual
dispatcher. A successful framed summary then gives the complete native output via
`SystemFrameChart.summary`; non-frame instructions use the established physical chart.

The four `_taken` and `_skipped` files have independent canonical resource certificates.
The retained-guard files are audited with `ftq_vm.guard_paths`. Negative controls lower
live-qubit capacity, decoder count or classical bandwidth, or delay decoder completion.
Routing and ancilla bandwidth are explicit but unused by this workload.

Run `lake build FormalRV.Examples.FrameNativeChart.Local` and
`python -m unittest ftq_vm.test_frame_native_chart` from the repository root. The Python
audit independently checks the namespace permutation, every quantum outcome and the
machine failures; using an unshifted data coordinate produces a different result.

`SystemFrameWidening.read` proves that any successful local data-frame read has the
correct native interpretation at every larger declared data capacity and every ancilla
namespace offset. `SystemFrameLocalChart` therefore checks only the local word; the
caller-sized dense comparison is not evaluated. Its `capacity_independent` theorem
states that the executable check itself is unchanged by caller namespace capacities.
The existing caller certificate uses this faster check through the common audit rule.

`Local.lean` proves the full quantum result for every ancilla namespace capacity and
every number of additional data spectators. It also kernel-checks the actual
`sparse_slow.sysprog` and `sparse_fast.sysprog` bodies with one billion unused ancilla
identities. Their live data remain eight and nine; the VM audit checks their unchanged
time and space costs. No billion-qubit state vector or caller-width Pauli list is
constructed by this local check. The quantum theorem remains symbolic in the caller
width, and resource admission of other caller sizes remains a separate obligation.

The shifted local-block control uses Y on the inclusive data range 4 through 5 and Z
on data 6, with two ancilla namespace coordinates. Lean checks the native Y/Y/Z
placement at coordinates 6/7/8 and rejects accesses across either local-block edge.
The independent VM audit checks this syntax and its 500 ns time with nine live qubits;
a separate state-vector calculation checks the coordinate placement.

The optimization covers data-frame arenas. The general `SystemFrameChart` remains
available for other layouts. Local-word construction still depends on gadget width,
and the concrete control audit still traverses instantiated local loops. Remaining
work includes general mixed physical/frame scheduling commutation and universal
construction of all source/SSA/caller obligations by the compiler; this is not a
claim that every paper-sized verification pass is already scalable.

## Check this example

The local [Certificate.lean](Certificate.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.FrameNativeChart.Certificate
python -m unittest ftq_vm.test_frame_native_chart
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
