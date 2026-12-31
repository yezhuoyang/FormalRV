# Multiple codes, transfer and correlated streaming

These examples use a **fixed logical layout**: two Steane blocks and one
distance-5 surface block, with 39 resident physical data qubits. They demonstrate
existing PPM operations across code families under explicit test machine inputs.
They do not implement a full paper workload or establish noisy fault tolerance.

## Compile and audit the measurement example

From `compiler/`, with OCaml, Dune and Zarith available:

```powershell
dune build bin/prepare_qec.exe bin/qec_sys_staged.exe
New-Item -ItemType Directory -Force _scratch/readme-demo | Out-Null
dune exec bin/prepare_qec.exe -- examples/multicode/measurement.qppm --code steane --distance 3 --layout examples/multicode/measurement.layout -o _scratch/readme-demo/measurement.qec
dune exec bin/qec_sys_staged.exe -- _scratch/readme-demo/measurement.qec --machine examples/multicode/measurement.machine --system-spec examples/multicode/measurement.sysspec --maintenance explicit -o _scratch/readme-demo/measurement.sysprog
```

From the repository root:

```powershell
python3 -m ftq_vm run-symbolic compiler/_scratch/readme-demo/measurement.sysprog --json
```

The machine has 8 gate slots. The default maintenance of idle blocks, in the background, reserves 22, and the VM
refuses such a listing; `--maintenance explicit` places the maintenance rounds in the schedule.

The compiler reports that it does not check the hypotheses of the Lean theorem for a
multi-family layout (`compile_sound_frontPasses`).
A native VM pass admits the emitted resource upper bound under these inputs; it
does not discharge those semantic obligations. The supplied budgets are loose
test ceilings. The canonical measurement uses the maximum participating
declared distance as its round count; that choice is not a distance theorem.

## Transfer: move the state and clear the source

[transfer.qppm](transfer.qppm) moves logical wire 0 to wire 2, applies X, then
moves it back. Wire 1 is a spectator. Each destination is already encoded; its
previous logical state is discarded.

```math
|\psi\rangle_A|\phi\rangle_B\longmapsto|0\rangle_A|\psi\rangle_B.
```

The transfer channel preserves the source's external entanglement. It does not
physically move a block or change the fixed layout. Use the commands above with
`measurement` replaced by `transfer`; matching layout, machine and specification
files are included.

## Correlated streaming with existing PPM

[streaming.qppm](streaming.qppm) creates a Z-correlated branch on the processor,
applies Z there, then removes the branch by X measurement and corrections.

```math
\alpha|0\rangle+\beta|1\rangle
\ \longmapsto\ \alpha|00\rangle+\beta|11\rangle
\ \longmapsto\ \alpha|0\rangle-\beta|1\rangle.
```

The processor finishes in encoded $`|+\rangle`$. The intermediate state is
correlated, not two independent copies. Erasure inverts the split only on the
appropriate correlated subspace; arbitrary two-wire operations do not preserve
that condition. Both encoded blocks remain allocated.

Use the transfer layout/machine and the streaming specification:

```powershell
dune exec bin/prepare_qec.exe -- examples/multicode/streaming.qppm --code steane --distance 3 --layout examples/multicode/transfer.layout -o _scratch/readme-demo/streaming.qec
dune exec bin/qec_sys_staged.exe -- _scratch/readme-demo/streaming.qec --machine examples/multicode/transfer.machine --system-spec examples/multicode/streaming.sysspec --maintenance explicit -o _scratch/readme-demo/streaming.sysprog
```

Run the native VM from the repository root on that generated `.sysprog`.
The reusable compositions are `move_and_reset`, `split_z` and `erase_z_branch`
in [ppm_transfer.ml](../../lib/qppm_passes/ppm_transfer.ml). This example does not
include geometric patch splitting, yoke checks or paper-specific noise analysis.

## Check the implementations

From `compiler/`:

```powershell
dune exec test/qppm_to_qec/multicode_layout.exe
dune exec test/qppm_to_qec/transfer_protocol.exe -- examples/multicode/transfer.qppm
dune exec test/qppm_to_qec/surgery_semantics.exe
```

The first two run the examples through the compiler's stages, with invalid
layouts and interfaces. The last one compares small encoded channels, including
entangled spectators and deliberately missing corrections. See [supported mapping scope](../../../docs/design/MULTICODE_LAYOUT.md)
and the [VM interpretation](../../../ftq_vm/README.md).
