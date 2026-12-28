# Multiple codes, transfer and correlated streaming

These examples use a **fixed logical layout**: two Steane blocks and one
distance-5 surface block, with 39 resident physical data qubits. They demonstrate
existing PPM operations across code families under explicit test machine inputs.
They do not implement a full paper workload or establish noisy fault tolerance.

## Compile and audit the measurement example

From `compiler/`, with OCaml, Dune and Zarith available:

```powershell
dune build bin/prepare_qec.exe bin/qec_sys.exe
New-Item -ItemType Directory -Force _scratch/readme-demo | Out-Null
dune exec bin/prepare_qec.exe -- examples/multicode/measurement.qppm --code steane --distance 3 --layout examples/multicode/measurement.layout -o _scratch/readme-demo/measurement.qec
dune exec bin/qec_sys.exe -- _scratch/readme-demo/measurement.qec --machine examples/multicode/measurement.machine --system-spec examples/multicode/measurement.sysspec -o _scratch/readme-demo/measurement.sysprog
```

From the repository root:

```powershell
python3 -m ftq_vm run-symbolic compiler/_scratch/readme-demo/measurement.sysprog --json
```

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
dune exec bin/qec_sys.exe -- _scratch/readme-demo/streaming.qec --machine examples/multicode/transfer.machine --system-spec examples/multicode/streaming.sysspec -o _scratch/readme-demo/streaming.sysprog
```

Run the native VM from the repository root on that generated `.sysprog`.
The reusable compositions are `move_and_reset`, `split_z` and `erase_z_branch`
in [ppm_transfer.ml](../../lib/qppm_passes/ppm_transfer.ml). This example does not
include geometric patch splitting, yoke checks or paper-specific noise analysis.

## Check the implementations

From the repository root:

```powershell
python3 -m unittest ftq_vm.test_multicode_layout -v
```

The tests exercise public compiler stages, literal/native resource comparisons
and invalid controls. The compiler's `test/surgery_semantics.exe` separately
compares small encoded channels, including entangled spectators and deliberately
missing corrections.

For the larger LP24/BB18 component, after building the compiler:

```powershell
python3 compiler/examples/multicode/check_actual_codes.py --compiler-dir compiler/_build/default/bin --output compiler/_scratch/readme-demo/actual-codes
```

This is a substantially larger component check. It reads the actual declarations,
compiles fresh stages and records input hashes. Its explicit budgets and machine
are test assumptions; a passing component is not the paper's bridge surgery or
a full-paper result. See [supported mapping scope](../../../docs/design/MULTICODE_LAYOUT.md)
and the [VM interpretation](../../../ftq_vm/README.md).
