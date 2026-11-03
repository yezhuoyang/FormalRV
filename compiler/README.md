# Compiler: a paper circuit becomes a resource-checkable schedule

The compiler makes hidden costs explicit. A logical measurement becomes encoded
blocks, preparation, physical gates, readout, decoding and timed service requests.
The resulting schedule can be checked by the [independent VM](../ftq_vm/README.md).

```mermaid
flowchart LR
  A[".prog · circuits + specifications"] --> B[".qppm · Pauli measurements"]
  B --> C[".qec · codes + extraction"]
  C --> D[".sysprog · timed physical operations"]
  D --> E["Independent resource audit"]
```

Each stage preserves named gadgets and loops where supported. This keeps a
billion repetitions readable; it does not make every analysis constant time.
Unsupported cases fail or retain their original schedule, rather than dropping work.

## Compile a small example

Prerequisites: OCaml 4.14, Dune 3+, Zarith, and the repository's Lean/Lake toolchain for Lean
certificates and the optional expression-normalization service (`lake build nexpr_canon`).
Use your active opam switch.

From `compiler/`, with OCaml and Dune on `PATH`, compile the one-X
[Pauli program](../FormalRV/Examples/Pauli/Pauli.prog) through all three stages.
The small system contract below asks the VM to check at most nine qubits and
100 ns; the compiler must emit a schedule that fits it.

```powershell
dune build bin/prepare_qppm.exe bin/prepare_qec.exe bin/qec_sys.exe
New-Item -ItemType Directory -Force _scratch/readme-layers | Out-Null
@'
spec program:
  resource { qubits_min: 0 total, qubits: 9 total, runtime_min: 0 ns, runtime: 100 ns }
'@ | Set-Content _scratch/readme-layers/Pauli.sysspec -Encoding ascii
dune exec bin/prepare_qppm.exe -- --source ../FormalRV/Examples/Pauli/Pauli.prog -o _scratch/readme-layers/Pauli.qppm
dune exec bin/prepare_qec.exe -- _scratch/readme-layers/Pauli.qppm --code surface --distance 3 --specialize n=1 -o _scratch/readme-layers/Pauli.qec
dune exec bin/qec_sys.exe -- _scratch/readme-layers/Pauli.qec --machine examples/multicode/measurement.machine --system-spec _scratch/readme-layers/Pauli.sysspec -o _scratch/readme-layers/Pauli.sysprog
```

Then, from the repository root:

```powershell
python3 -m ftq_vm run-sysprog compiler/_scratch/readme-layers/Pauli.sysprog --json
python3 -m ftq_vm run-symbolic compiler/_scratch/readme-layers/Pauli.sysprog --json
```

Both engines report **9 peak physical qubits and 100 ns** for this newly generated
listing. The first is the Python VM, a test oracle that is to be retired once its rules are
ported; the second is the OCaml VM, the evaluator of record. The test machine assigns 100 ns to a frame update. All nine encoded
qubits are resident, although the logical X has support on only three:

```python
@0 ns  pauli_frame_update X data[0], X data[3], X data[6]
```

This records a pending Pauli correction; it reserves no physical gate service
in this model. The example assumes an existing encoded block and includes no
state preparation or syndrome rounds. It demonstrates the full compilation path,
not a complete fault-tolerant workload. The checked-in historical `Pauli.sysprog`
uses different machine inputs; run the newly generated listing above.

For examples with measurement, decoding, code transfer and streaming, follow
the [multicode walkthrough](examples/multicode/README.md).

Program stages under `FormalRV/` may be folders. Always use the shared
[stage readers](../docs/design/PROGRAM_STAGE_FOLDERS.md); do not concatenate a
suffix glob or edit generated member files by hand.

## Source layout

| Folder | Holds |
|---|---|
| `lib/syntax`, `lib/expr`, `lib/inputs` | The four languages' readers and printers, symbolic expressions, machine and contract inputs |
| `lib/prog_to_qppm` | `.prog` → `.qppm` (`progc`, `ppmc` and the selection and allocation passes) |
| `lib/qppm_passes` | Optional `.qppm` → `.qppm` rewrites (grid layers, streamed Z, split residues, Pauli frames) |
| `lib/qppm_to_qec` | `.qppm` → `.qec`: the pass chain (`lower_*`), R1 and the surgery generators |
| `lib/qec_admission` | `.qec` admission: surgery certificates and their algebra |
| `lib/qec_to_sys` | `.qec` → `.sysprog`: the staged compiler (`sysc*`) and its listing checks |
| `lib/legacy_r2` | The earlier `.qec` → `.sysprog` lowering R2, still behind `qec_sys` |
| `lib/export`, `lib/parallel` | Lean exports of compiled artifacts; the worker pool |
| `bin/` | The executables (`main`, `prepare_qppm`, `prepare_qec`, `qec_sys`, `qec_sys_staged`, ...) |
| `test/` | The tests `dune test` runs; `dune build @test/slow` adds the fused CX/CZ channel test |
| `tools/` | Hand-run fixture generators, the R1 equivalence oracle and the staged-listing replay and mutants |
| `analysis/` | Paper models and sensitivity exports (`system_sensitivity`, `residue_instance`) |
| `examples/` | Small `.qppm` inputs and the multicode walkthrough |

## Compilation stages

| Stage | Small example | Newly explicit obligation |
|---|---|---|
| Circuit → PPM | CNOT becomes Pauli-rotation/measurement gadgets | Same quantum channel, with the stated approximation error if applicable |
| PPM → QEC | Measure `Z data[a] Z data[b]` using encoded blocks and fresh helpers | Correct logical product, fresh storage, decoded outcome and corrections |
| QEC → system | Extraction becomes preparation, gates, measurement, routing and decode | Physical identities, timing, bandwidth, capacity and call boundaries |

For a Pauli product $`P`$, an ideal measurement has branch operators
$`M_b=(I+(-1)^bP)/2`$. A local lowering proof relates the implemented branch
channel, after decoding and discarding helpers, to $`\rho\mapsto M_b\rho M_b^\dagger`$.
Composition then connects local rules to the source program. This is stronger
than checking that two circuits have the same gate count.

The [Lean compiler proofs](../FormalRV/Compile/README.md) distinguish three
things: a proved transformation rule, validation of a particular emitted file,
and a complete theorem connecting the selected source and target. An OCaml run,
round trip, or matching snapshot alone establishes none of the latter two.

## Optimizations readers can recognize

**Fuse a gate pattern.** On distinct control and target wires,

```math
H_t\,\mathrm{CX}_{c,t}\,H_t=\mathrm{CZ}_{c,t}
```

`fuse-hcxh` recognizes the
lowered pattern and emits a surgery CZ. The proof must preserve the channel;
the resource benefit is checked on the resulting physical schedule.

**Use one CCZ resource.** `fuse-ccz` replaces a seven-injection decomposition by
CCZ-state teleportation and explicit corrections. `autoccz` can move those
corrections into record-selected readout bases. The factory contract, decoder
response and extra storage still count: fewer injections do not by themselves
prove a faster program.

**Work on a hot copy of a cold logical.** `stream-z` recognizes eligible runs
that read the cold operand only as Z. It creates the correlated encoding
$`\alpha|0\rangle+\beta|1\rangle\mapsto\alpha|00\rangle+\beta|11\rangle`$,
uses the hot branch, and erases it with measurement and corrections. This is
not cloning; arbitrary operations on the two branches need not preserve the
subspace. [The example](examples/multicode/README.md#correlated-streaming-with-existing-ppm)
shows the circuit and its scope. It does not implement an entire paper's
cold-storage architecture or noise analysis.

### Optional pass reference

Select passes explicitly with repeatable `--opt NAME` on `prepare_qec`.
They default off unless a deprecated `FORMALRV_*` environment alias selects them.
The [registry](lib/qppm_to_qec/optional_passes.ml) is authoritative.

| Pass | Rewrite |
|---|---|
| `synth-rotations` | Replace supported rotations by certified Clifford+T words; approximation obligations remain explicit |
| `grid-layers` | Reorder eligible diagonal loop grids into parallel layers |
| `stream-z` | Move eligible Z-only cold-operand work to a hot correlated branch |
| `fuse-toffoli`, `fuse-ccz` | Recognize Toffoli/CCZ patterns and use a CCZ state |
| `ccz-twist`, `autoccz` | Absorb corrections into record-selected readouts / AutoCCZ injection |
| `batch` | Combine three commuting twisted readouts into a merge batch |
| `parallel-toffoli` | Expose independent fused Toffolis to scheduling |
| `fuse-hcxh`, `fuse-cx`, `fuse-cz`, `fuse-h` | Recognize Clifford patterns for surgery implementations |
| `fuse-cx-pair`, `fuse-fanout` | Combine CNOTs sharing a control |
| `reset-read` | Fuse Hadamard, readout and correction into X read/reset |
| `dead-port-read`, `port-read-any-k` | Use transversal readout for eligible terminal ports |
| `pipeline-carry` | Teleport a carried block between loop iterations; on a box lowered by transversal gates, by transversal CX and destructive reads, frames conjugated past the gates |
| `transversal-autoccz` | With `transversal-gates`, couple a written-out AutoCCZ consumption by transversal gates and Z readouts |
| `toggle-fold` | Fold a CNOT right before an X readout of its target into a Z frame on its control |
| `read-frames` | Read an X readout with a lone frame or no correction destructively, with a reset |
| `pauli-autoccz` | Turn seven π/8 helpers on three commuting Pauli axes into one AutoCCZ consumption |
| `carry-fold` | Fold a Gidney adder's carry CNOTs into the next CCZ products; use with `merge-batches` |
| `merge-batches` | Make a run of surgeries on commuting products, two sharing a block, one `mergebatch` |
| `transversal-s` | Lower a Z quarter rotation on a k = 1 code that declares S or Sdg to that gate and one round |
| `record-fanout` | Make a row of record-guarded CZs or CNOTs from one control one product (`mask=record`) |
| `gradient-readout` | Replace a readout's guarded rotations with one addition onto a phase gradient made once |
| `case-rotations` | Make a readout's guarded rotations one rotation per bit, an arm of a case over the last m outcomes; drop the deeper ones (approximate transform) |
| `ancilla-rotations` | Run a synthesised Z rotation's word on a fresh ancilla and teleport it by one Z⊗Z coupling, correcting at twice the angle down to a Pauli frame |
| `zone-to-use` | With `--point`: an address zone every window shares (`zoneBase` is its first parameter) takes one window's zone, the registers above it move down, and its reservation `M*zoneStride(...)` is restated as `zoneStride(...)` (CainXu2026 F22) |
| `compact-layout` | With `--point`: place registers at their smallest, reusing wires between non-overlapping top-level statements |
| `rank-copies`, `shape-copies` | With `--point`: one gadget per recursion level, or per value of a formal that reaches a loop bound; a shape copy's `requires` states its values |
| `root-inline` | Replace the program body's calls with their gadgets' bodies (`FORMALRV_ROOT_INLINE_DEPTH` levels), so each phase is a statement of the program frame (the VM's idle cadence sees idle blocks only there) |
| `clone-fan-widths` | One gadget copy per word width its calls pass, so a family merge has a literal size |
| `merge-grids`, `pending-release`, `half-lookup` | Merge phase grids, leave a release's corrections to the next phaseup, run a lookup over two half products |
| `parallel-copies` | Start the CNOT trips of a nest on separate wires together |
| `semiclassical-readout`, `recycle-exponent`, `drop-read-copies` | Read the inverse Fourier readout bit by bit, reuse exponent wires, drop a readout's coherent copy |
| `prefetch-requests` | Move a gadget's first top-level magic request to its callers |
| `boundary-contacts` | With `merge-batches`: commuting products that touch a shared block with different Paulis join one batch, their contacts ordered only on the qubits they share |
| `factory-ancillas` | Take a fix-up's \|+⟩ ancilla from a block of the magic state its teleport has read in X, with a frame Z on that outcome |
| `interleave-carry` | Run Draper's carry tree and its inverse as two interleaved sweeps, about 4 log n layers per addition |
| `clifford-frames` | Keep a body's unconditional quarters as a compile-time Clifford frame (`Pbc_frame`), flushed at its boundaries |
| `frame-families` | With or without `clifford-frames`: a loop whose trips leave commuting Cliffords on wires affine in its index carries them as one frame family; a join whose arms leave different frames carries them selected on its index predicate or record; a read the frame cannot decide becomes a classical choice; a loop over a literal range with piecewise-affine wires is split by piece |
| `frame-contracts`, `frame-entries` | With `clifford-frames` or `frame-families`: gadgets export the frame they leave and callers carry it; a gadget called under a frame (a family too) gets a conjugated copy, at most 4 a gadget, so the frame crosses calls, T and CCZ helpers included (`Pbc_frame.across`, shared with `prepare_beverland_psspc`) |
| `record-frames` | Keep a body's record-guarded quarters as a run-time Clifford frame; later measurements are measured conjugated |
| `defer-frames` | Move a loop's frame updates to a loop of their own after it, when every later operation on their blocks commutes with them; not with `frame-layers` |
| `carry-ahead` | Run each trip's trailing CNOTs of a ripple chain after the next trip's body; not with `pipeline-carry` |
| `defer-fixups` | With `--point`: an in-place CZ fix-up of a measured uncomputation joins a later phaseup grid with a cell on its two wires, when nothing in between has an X factor on them |

The production dispatcher selects the pass chain where supported and reports
R1 fallback for options implemented only there. Currently `ccz-twist`, `autoccz`,
`batch`, `parallel-toffoli`, `reset-read`, `fuse-fanout` and `pipeline-carry` use
that fallback. A selectable pass is not automatically a covered Lean theorem.
See [pass coverage](../FormalRV/Compile/Passes/README.md).

## Machine inputs and contracts

`bin/distance_budget.exe pick` reads a VM verdict and a paper's error model and
prints the smallest odd code distance whose logical failure on that run stays
within the budget; `scale` writes the machine at that distance by the distance
rule (`FormalRV/QParamSpecSys/Machine/DistanceScaling.lean`). Recompiling at the
picked distance until it repeats is the fixed point. `bin/service_check.exe
factory` with `requests=N` prices a factory's rejections over a run the VM
checked under the supply rule: the reserve of finished states each slot keeps,
and its run time and qubits.

A machine file may declare a paper's premise, a construction the paper relies
on and does not demonstrate, priced at the paper's claim with its source line
(`spec premise.NAME`; [premise layer](../docs/design/PREMISE_LAYER.md)).
`qec_sys_staged --opt premise=NAME` lowers that construction to one `premise`
operation (`bridged_measure`, `in_block_measure`, `one_round_prep`); a verdict
that uses one lists it and is conditional on it, and the audited figure is the
one without. `bin/premise_attribution.exe` turns the verdicts with and without
into the table of each premise's share of the gap.

Every quantity has a unit: `qubits: 100 total`, `gate2q_ns: 200 ns`,
`classical_data_bandwidth: 64 bits/us`. Time is normalized to nanoseconds.
Missing units and incomplete machine inputs are errors. QEC cycle duration is
derived from operations and services, not supplied as an independent `cycle_ns`.

A system contract names the whole program and its gadgets. Factories also need
explicit output size, workspace, latency and service reservations. The direct
`qec_sys` entry point requires program lower and upper qubit/runtime fields;
emission does not establish those lower claims. The VM's symbolic mode checks
upper admission, **not** the declared lower bounds.

Calls keep physical ownership and private-memory reservations. Record-dependent
corrections wait for measurements and decoding. When a latest writer cannot be
resolved statically, the source record register preserves the mutable source
cell rather than guessing which result to use.

`--specialize n=3` fixes a declared scalar and propagates constant actuals through
closed-file gadget calls; the output applies to that slice only. `--layout FILE`
assigns logical ranges to code families. `--compact-expressions` on `qec_sys`
shares scalar expressions without adding physical operations; its executable
checks are separate from the existing Lean compiler certificates.

The separate staged system compiler, `qec_sys_staged`, exposes pass dumps,
optimization choices and derived-contract modes. Follow its
[design and command modes](../docs/design/QEC_TO_SYS_PASSES.md); its flags and
proof coverage differ from `qec_sys`.

## Reproduce the checks

From `compiler/`:

```powershell
dune runtest
dune exec test/surgery_semantics.exe
```

The circuit oracle compares small generated channels with independent ideal
calculations and checks deliberate corruptions. These tests complement proofs;
they do not prove arbitrary-size fault tolerance. `progc --check` compares current
emission with saved artifacts (normalizing line endings); it is a regeneration
check, not independent agreement with the Lean compiler.

For resources, inspect the VM's machine assumptions, status and input hashes.
For semantics, inspect the applicable Lean endpoint and all of its premises.
For paper results, continue to the [paper audits](../FormalRV/Audit/README.md).
