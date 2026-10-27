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
are eight and nine, rather than nine and eleven.

The active local block consists of data 0 through 6. Measurements of data 0 and 1,
decoding, grouped conditional reads and the X frame on data 0 through 2 retain their
original meaning. Data 7, and data 8 in the fast profile, are live spectators. The
machine specifies every parameter with its unit. Frame latency is 2,000/500 ns and
classical bandwidth is 2/6 bits/us in the slow/fast profiles.

The retained-guard files are audited with `ftq_vm.guard_paths`. Negative controls lower
live-qubit capacity, decoder count or classical bandwidth, or delay decoder completion.
Routing and ancilla bandwidth are explicit but unused by this workload.

Run `python3 -m unittest ftq_vm.test_frame_native_chart` from the repository root. The Python
audit independently checks the namespace permutation, every quantum outcome and the
machine failures; using an unshifted data coordinate produces a different result.

The actual `sparse_slow.sysprog` and `sparse_fast.sysprog` bodies have one billion unused ancilla
identities. Their live data remain eight and nine; the VM audit checks their unchanged
time and space costs.

The shifted local-block control uses Y on the inclusive data range 4 through 5 and Z
on data 6, with two ancilla namespace coordinates. The independent VM audit checks this syntax and its 500 ns time with nine live qubits;
a separate state-vector calculation checks the coordinate placement.

Remaining work includes general mixed physical/frame scheduling commutation and universal
construction of all source/SSA/caller obligations by the compiler; this is not a
claim that every paper-sized verification pass is already scalable.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
python3 -m unittest ftq_vm.test_frame_native_chart
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
