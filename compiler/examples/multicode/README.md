# Fixed multiple-code PPM example

This is a compiler regression example, not a paper workload. PPM operations stay
unchanged. Two wires occupy two Steane blocks; the third occupies one distance-5
surface block. The total data footprint is 39 physical qubits. All program stages
after the authored QPPM are compiler output.

From `compiler`, with OCaml/Dune on PATH:

```powershell
dune build --build-dir _build_resource_continuation -j 2 bin/prepare_qec.exe bin/qec_sys.exe
New-Item -ItemType Directory -Force _scratch | Out-Null
./_build_resource_continuation/default/bin/prepare_qec.exe examples/multicode/measurement.qppm --code steane --distance 3 --layout examples/multicode/measurement.layout -o _scratch/multicode_example.qec
./_build_resource_continuation/default/bin/qec_sys.exe _scratch/multicode_example.qec --machine examples/multicode/measurement.machine --system-spec examples/multicode/measurement.sysspec -o _scratch/multicode_example.sysprog
```

Then, from the repository root:

```powershell
python -m ftq_vm.symbolic compiler/_scratch/multicode_example.sysprog --json
```

The machine and deliberately loose system specifications are explicit test
assumptions. The VM checks the emitted physical schedule and resource ceilings.
The canonical parity circuit uses the maximum participating declared distance
as its round count; this does not establish fault tolerance. Cold-storage yokes,
paper-specific bridge surgery, and automatic transfers are not implemented by
this example. See [the supported mapping scope](../../../docs/design/MULTICODE_LAYOUT.md).

## Explicit transfer and return

`transfer.qppm` moves wire 0 to wire 2, applies logical X on wire 2, and moves it
back. Wire 1 is a spectator. `transfer.layout`, `transfer.machine` and
`transfer.sysspec` provide the matching inputs. Use the commands above with
`measurement` replaced by `transfer` and an output stem such as
`_scratch/transfer_example`. The same existing PPM operations compile through
both stages; no QParamQEC primitive was added.

Both operands must already be encoded. The transfer discards the destination's
old logical state and correlations, preserves the source's external entanglement,
and leaves the source in logical zero. It preserves other logicals sharing a
block and retains their physical storage. It does not prepare a physical block,
change the fixed layout, implement cold-storage streaming, or establish fault
tolerance. The round trip returns the processed state to memory and resets the
processor logical. The reusable OCaml composition is `Ppm_transfer.move_and_reset`.
The supplied example passes native resource admission at 39 resident data
qubits, 92 peak qubits and an 847,300 ns reservation horizon under its test inputs.

Run `python -m unittest ftq_vm.test_multicode_layout -v` from the repository root
for public-stage and VM checks. `test/surgery_semantics.exe` checks full compiled
transfer channels using small independently encoded entangled states, including
packed spectators and four deliberately missing corrections.

To check full-size code handling separately, run from the repository root after
building the two compiler executables:

```powershell
python compiler/examples/multicode/check_actual_codes.py --compiler-dir compiler/_build_resource_continuation/default/bin --output compiler/_scratch/transfer_actual_codes_retained
```

This reads the existing actual LP24 and BB18 declarations, constructs PPM, and
compiles both subsequent stages. It uses the existing 11,033-qubit component
machine, selects BB18 for the encoded ancilla type, and keeps all generated
files and a hash-bound result in the selected scratch directory. The default
preserves both PPM gadgets as calls. `--inline` expands them before compilation
and gives their measurements separate source record slots. The earlier
retained-call version timed out after 600 seconds because optional scheduling
reset its work limit for each concrete callee. A shared traversal budget and
cached exported bodies now let it compile within the 180-second test limit.
When that budget is reached, the complete original schedule proceeds to VM
admission. No operation or resource check is omitted.
Use `--profile` for local compiler diagnostics and `--compile-timeout` to set
the per-stage wall-time limit. `--vm-timeout` sets the per-admission wall-time
limit (300 seconds for this large check). No generated QEC or SysProg is edited.
The generic construction has one LP24 and one BB18 data block. It is not the
paper's bridge implementation or a full-paper resource result. Its generous
authored admission budgets are distinct from the VM's body-derived bounds.
The retained-call case passes native admission at 5,526 resident data qubits,
8,530 peak qubits and a 539,716,011,000 ns reservation horizon. The historical
expanded case passes native admission at 5,526 resident data qubits,
8,665 peak qubits and a 539,716,011,000 ns reservation horizon. The report keeps
positive admission separate from unfinished or timed-out negative controls.
Both completed runs reject all three full-size controls (missing data storage,
insufficient physical qubits and zero decoder capacity), using the larger
runner allowance after the no-decoder control exceeded the former 120 seconds.

## Correlated streaming with existing PPM

`streaming.qppm` makes a Z-correlated branch on the processor, applies Z there,
then erases that branch by an X measurement and conditional corrections. The
result is Z on the memory logical and an encoded logical `|+>` processor. Wire 1
is a spectator. The old processor state is discarded before the split.

The split maps `a|0> + b|1>` to `a|00> + b|11>`; it does not create independent
copies of an unknown state. Erasure reverses this isometry on its correlated
subspace. Operations preserving that subspace, such as the example's Z phase,
can intervene. Erasure is not an inverse for arbitrary two-wire operations.
Both blocks stay encoded and allocated throughout.

After building the compiler as above, run from `compiler`:

```powershell
./_build_resource_continuation/default/bin/prepare_qec.exe examples/multicode/streaming.qppm --code steane --distance 3 --layout examples/multicode/transfer.layout -o _scratch/streaming_example.qec
./_build_resource_continuation/default/bin/qec_sys.exe _scratch/streaming_example.qec --machine examples/multicode/transfer.machine --system-spec examples/multicode/streaming.sysspec -o _scratch/streaming_example.sysprog
```

From the repository root, run
`python -m ftq_vm.symbolic compiler/_scratch/streaming_example.sysprog --json`.
The reusable compositions are `Ppm_transfer.split_z` (two fresh records) and
`Ppm_transfer.erase_z_branch` (one fresh record). They introduce no PPM or
QParamQEC primitive. This is a generic logical streaming component: it does not
implement geometric patch splitting, yoke checks, the paper's cold-storage
layout or its error analysis.

The authored example passes resource admission at 39 resident data qubits,
85 peak qubits and a 487,300 ns reservation horizon under these test inputs.
The independent encoded-channel oracle passes twelve split/erase cases and
rejects four missing-correction mutations, including packed spectators, signed
code definitions, reverse direction and retained calls. These are executable
tests, not a formal proof or a fault-tolerance result.
All nine methods in `ftq_vm.test_multicode_layout` pass, including five streaming
cases through both public compiler stages, literal/native VM comparisons, and
missing-data, insufficient-qubit and zero-decoder rejection controls.
