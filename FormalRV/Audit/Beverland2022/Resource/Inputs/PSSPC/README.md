# PSSPC transformation

[Inputs](../README.md) · [Runtime](../../Runtime/README.md) · [Validation](../../Reports/Validation.md)

`prepare_beverland_psspc` turns the complete authored [source](../../../Beverland2022.prog/sources) into the installed
logical stage, using the transformations of [Appendix D of 2211.07629v1](https://arxiv.org/html/2211.07629v1#A4). It adds
no syntax. It is a partial implementation: Clifford operations that it cannot move stay in the program as executable
operations, and the paper's complete schedule and two-tile fast-block packing are not reproduced.

| Stage | Content |
|---|---|
| [`Beverland2022.qppm`](../../../Beverland2022.qppm/sources) | The transformed program: 195,674 bytes, SHA256 `c67607f0…` ([report](../../Reports/PSSPC.json)) |
| [`Beverland2022.qec`](../../../Beverland2022.qec/sources) | Its QEC on single-tile `Surface [[169,1,13]]` blocks for every wire: 1,973,180 bytes, SHA256 `c2bb9a9b…`. 0 CCZ-type requests, 10,921,505,308 T states (four per source Toffoli plus 8,652,324 for the readout's rotations) and 127,651,049,560 `\|Y+>` requests, for the Clifford quarter rotations that the Toffoli helpers still execute |
| [`Beverland2022.sysprog`](../../../Beverland2022.sysprog/sources) | Its System listing at the assumed point |

## What the transformation does

- **Toffolis (`--external-ccz`).** The recognizer finds the seven-T CCZ cores of the compiled program and replaces each by a
  helper on private qubits: three qubits in `|+>`, one Z parity with each data wire, the four-T Jones Toffoli between
  two Hadamards, and X readouts that select Pauli Z corrections on the data. The paper also counts four T states per
  Toffoli (Eq. 9). It assumes that synthesis adds no time; here the helper's own measurements are scheduled.
- **Rotations (`--data-axis-synthesis`).** The symbolic feedback rotation stays on its data axis, and the QEC pass
  `synth-rotations` walks the certified Clifford+T word there. Words deeper than 32 are truncated; the error of each
  rotation, at most 2·10⁻⁹, enters the success rows.
- **Clifford frames (`Pbc_frame`).** Frames known at compile time move through measurements, Pauli corrections, single
  rotations and the Toffoli helper, using the signed Pauli algebra and only wire separations that are proved. A frame
  that meets an unknown call, an unresolved alias or the end of a scope is written out as operations
  (`--materialize-boundaries`). Without that option the driver refuses to write a stage while such operations remain.
- **Corrected X reads.** A CX into a target that was just measured in X and corrected to `|+>` is removed; the outcome and
  its correction are kept.

73 static quarter-rotation sites remain in 13 bodies. These are places in the program text, not executed operations. The
pass wrote frames out at 18 region ends, one recursive lookup call and one unresolved separation;
[PSSPC.json](../../Reports/PSSPC.json) lists sites and boundaries body by body.

## What is not established

- **Packing.** The QEC uses one tile per logical qubit, with the same physical qubits per logical qubit as the paper's
  two-tile patches. `fuse-fanout`, which writes a lookup entry in one merge, needs the targets' code to be the
  ancilla's, and a layout that gives the lookup output its own family fails on the Cuccaro carry wire. The two-tile
  patch itself is available as `Code.two_qubit_surface`, the `[[338,2,13]]` patch of
  [Litinski, Figure 37](https://arxiv.org/pdf/1808.02892v3).
- **The original trace.** Footnote 4 of Appendix D says that the estimator fixes measurement outcomes to expose dynamic
  layers. Neither those outcomes nor the Rust/QIR program is public.
- **Proof.** The tests check the transformation on examples and on the actual source. `FrameConjugation.lean` proves the matrix
  identities it uses, not the OCaml traversal.
- **Contracts.** `--entry-contract` moves the program body into one gadget that carries the readable clauses of the source's
  `requires`. The table predicates have no `.qec` form and are reported.

## Reproduce

From the repository root, after building the named OCaml executables:

```text
dune build --root compiler @analysis/system_sensitivity/beverland_psspc_test/runtest
prepare_beverland_psspc.exe FormalRV/Audit/Beverland2022/Beverland2022.prog --materialize-boundaries --data-axis-synthesis --external-ccz -o FormalRV/Audit/Beverland2022/Beverland2022.qppm --report FormalRV/Audit/Beverland2022/Resource/Reports/PSSPC.json
prepare_qec.exe FormalRV/Audit/Beverland2022/Beverland2022.qppm --closed-program --specialize bits=2048 --specialize wExp=5 --specialize wMul=5 --code surface --distance 13 --requires --entry-contract --opt synth-rotations --opt reset-read --opt reset-read-transported --opt fuse-hcxh --opt fuse-cx --opt fuse-cz --opt fuse-h --opt clone-by-value --opt fuse-fanout -o FormalRV/Audit/Beverland2022/Beverland2022.qec
```

The second command, built at commit `e1e0d1295`, takes 33 minutes and writes the installed stage byte for byte (md5
`6d6bcdcc`). The current compiler leaves out 38 gadgets that nothing calls; every operation of the other gadgets is
the same. In the `requires` of `ge2021UnlookPhaseup__segStride_ecb5a3b` and `ge2021Unlookup__segStride_ecb5a3b` the
installed stage has the record base `cb` where the segment length belongs; the current compiler does not (`a21495bc5`).
The recipe and the
verdict of the System listing are in [the System report](../../Reports/HierarchicalRuntime/Beverland2022.system.json).
