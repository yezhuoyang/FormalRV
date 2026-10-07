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

Prerequisites: OCaml, Dune 3+, Zarith, and the repository's Lean/Lake toolchain for Lean
certificates and the optional expression-normalization service. Use your active
opam switch. `ocamlenv.sh` is a convenience script for the original author's
Windows installation; its absolute paths are not portable.

From `compiler/`, with OCaml and Dune on `PATH`:

```powershell
dune build bin/prepare_qppm.exe bin/prepare_qec.exe bin/qec_sys.exe
New-Item -ItemType Directory -Force _scratch/readme-demo | Out-Null
dune exec bin/prepare_qec.exe -- examples/multicode/measurement.qppm --code steane --distance 3 --layout examples/multicode/measurement.layout -o _scratch/readme-demo/measurement.qec
dune exec bin/qec_sys.exe -- _scratch/readme-demo/measurement.qec --machine examples/multicode/measurement.machine --system-spec examples/multicode/measurement.sysspec -o _scratch/readme-demo/measurement.sysprog
```

Then, from the repository root:

```powershell
python -m ftq_vm run-symbolic compiler/_scratch/readme-demo/measurement.sysprog --json
```

This is a mixed Steane/surface-code **component example**, with explicit test
machine assumptions. Its multi-family layout is executable but its L4/L5 Lean
proof remains pending. See [examples](examples/README.md) and the
[transfer/streaming walkthrough](examples/multicode/README.md).

To begin from an authored circuit instead, the explicit-source entry point is:

```powershell
dune exec bin/prepare_qppm.exe -- --source ../FormalRV/Examples/Pauli/Pauli.prog -o _scratch/readme-demo/Pauli.qppm
```

Program stages under `FormalRV/` may be folders. Always use the shared
[stage readers](../docs/design/PROGRAM_STAGE_FOLDERS.md); do not concatenate a
suffix glob or edit generated member files by hand.

## What changes at each stage?

| Stage | Small example | Newly explicit obligation |
|---|---|---|
| Circuit → PPM | CNOT becomes Pauli-rotation/measurement gadgets | Same quantum channel, with the stated approximation error if applicable |
| PPM → QEC | Measure `Z data[a] Z data[b]` using encoded blocks and fresh helpers | Correct logical product, fresh storage, decoded outcome and corrections |
| QEC → system | Extraction becomes preparation, gates, measurement, routing and decode | Physical identities, timing, bandwidth, capacity and call boundaries |

For a Pauli product $P$, an ideal measurement has branch operators
$M_b=(I+(-1)^bP)/2$. A local lowering proof relates the implemented branch
channel, after decoding and discarding helpers, to $\rho\mapsto M_b\rho M_b^\dagger$.
Composition then connects local rules to the source program. This is stronger
than checking that two circuits have the same gate count.

The [Lean compiler proofs](../FormalRV/Compile/README.md) distinguish three
things: a proved transformation rule, validation of a particular emitted file,
and a complete theorem connecting the selected source and target. An OCaml run,
round trip, or matching snapshot alone establishes none of the latter two.

## Optimizations readers can recognize

**Fuse a gate pattern.** On distinct control and target wires,
$H_t\,\mathrm{CX}_{c,t}\,H_t=\mathrm{CZ}_{c,t}$. `fuse-hcxh` recognizes the
lowered pattern and emits a surgery CZ. The proof must preserve the channel;
the resource benefit is checked on the resulting physical schedule.

**Use one CCZ resource.** `fuse-ccz` replaces a seven-injection decomposition by
CCZ-state teleportation and explicit corrections. `autoccz` can move those
corrections into record-selected readout bases. The factory contract, decoder
response and extra storage still count: fewer injections do not by themselves
prove a faster program.

**Work on a hot copy of a cold logical.** `stream-z` recognizes eligible runs
that read the cold operand only as Z. It creates the correlated encoding
$\alpha|0\rangle+\beta|1\rangle\mapsto\alpha|00\rangle+\beta|11\rangle$,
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
| `pipeline-carry` | Teleport a carried block between loop iterations |

The production dispatcher selects the pass chain where supported and reports
R1 fallback for options implemented only there. Currently `ccz-twist`, `autoccz`,
`batch`, `parallel-toffoli`, `reset-read`, `fuse-fanout` and `pipeline-carry` use
that fallback. A selectable pass is not automatically a covered Lean theorem.
See [pass coverage](../FormalRV/Compile/Passes/README.md).

## Machine inputs and contracts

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
For paper results, continue to the [three paper audits](../FormalRV/Audit/README.md).
