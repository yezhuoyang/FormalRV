# `qppmc` — the OCaml compiler

PPM compilation now accepts an optional `--layout FILE` mapping fixed wire ranges
to multiple stabilizer-code families. Existing PPM measurements and frames lower
to typed QEC and separate physical storage, with code-specific extraction and
maintenance. See the [runnable example](examples/multicode/README.md) and
[supported scope and proof limits](../docs/design/MULTICODE_LAYOUT.md).

The separate `qec_sys` executable compiles the supported direct QEC text fragment:

```
qec_sys input.qec --machine input.machine --system-spec input.sysspec -o output.sysprog
```

For schedules with large repeated expressions, the optional
`--compact-expressions` flag shares expressions using existing zero-period
singleton SysProg loops. It adds no QParamQEC syntax or physical operations.
Large gadget spans can use extra ordinary scalar arguments whose values are
computed from the original span at each call; the VM checks the duration as usual.
Scalar definitions remain inside their original control scope; relative-coordinate
preparation helpers retain their original printer. The native resource VM treats
these singleton loops as scalar bindings in the same allocation frame. This path
has executable regression checks and still requires independent resource
admission; it is not covered by the existing Lean compiler certificates.

Machine quantities require explicit units. Named system contracts are required for
the program and every emitted gadget. The program contract must contain
`qubits_min`, `qubits`, `runtime_min`, and `runtime`, with `total` and `ns` units.
The compiler searches concrete schedules under machine and gadget reservations;
the independent VM and Lean certificates must separately validate the result and
the schedule-independent lower claims. This is a heuristic search, not a proof of
global optimality. See [paper components](../FormalRV/Audit/Resource/PaperInputs/components/README.md)
for supported syntax, assumptions, regression inputs, and remaining proof limits.

The current QPPM-to-QEC surgery design, Lean proof boundaries, and regression commands are
documented in [Compile/README.md](../FormalRV/Compile/README.md). In particular, the canonical
merged code is a construction over distinct operand blocks with explicit ancilla preparation;
an ideal instrument proof is not an end-to-end proof of this OCaml executable or a proof of
fault-tolerant QLDPC surgery.

Source ancilla preparations now export their exact logical ports through retained calls,
including argument substitution and nested call bases. Unprepared inputs, ambiguous latest
writers, and unresolved loop, guard, or recursive preparation outputs are refused. The public
AST entry point also rejects reserved `rv_*` source identifiers, including free occurrences.
The system lowerer keeps allocation maps local to each unit. Using a callee's prepared output
or a parent allocation inside a loop is currently refused: physical port export, ownership
during loop rebasing, and the corresponding extended lifetime still need explicit support.

Two front ends, one binary.

The resource scheduler also carries local syndrome-output readiness summaries through retained
nested calls. Parent response checks consume these summaries; unsupported imported or conditional
outputs retain the source schedule. The summaries are untrusted metadata and need local Lean
certificates. See [DecoderPorts](../FormalRV/Examples/DecoderPorts/README.md) for the reusable
rules, machine-sensitive regressions, independent VM audit, and remaining synthesis limitations.

```
qppmc progc [--check] [--write] [names...]   .prog  -> .qppm      (new, 2026-09-01)
qppmc progc --out DIR [names...]              .prog  -> .qppm      simplified via `lake build nexpr_canon`, written under DIR only; `--no-canon` opts out
prepare_qppm UNIT -o candidate.qppm         generate without replacing the canonical input
prepare_qppm --source input.prog -o candidate.qppm  compile an explicit authored source path
qppmc qec    <in.qppm> [--machine FILE] [-d N] [-o out.qec]
qppmc sys    <in.qppm> [--machine FILE] [-d N] [-o out.qec]
qppmc lower  <dir> [--machine FILE] [--check | --write [--force]]
qppmc census <in.qppm>                       source arm census
qppmc corpus <dir>                           R1 over every .qppm
```

## Building

The `qec` and `sys` commands run R1 and R2 together and require a complete machine input:
`--machine FILE`, a sibling `<input-stem>.machine`, or a complete inline declaration. File
and inline declarations together are rejected. `lower` uses each source's sibling unless a
shared file is explicitly supplied. Missing/incomplete inputs return a nonzero exit status.
The OCaml R2 entry point is `Rules2.compile ~m ...`: the machine argument is mandatory.
Inputs and outputs use `machine { key: value unit, ... }`. Every field requires its own unit:
`total`, `ns`/`us`, `bits/us` or `qubits/us`. Time converts exactly to nanoseconds, with overflow
checked; missing or dimensionally incorrect units are compilation errors.
Machine latencies and factory size affect emitted instructions, and the selected capacities
are carried into the output for resource verification. Capacity admission still requires the
resource checker; successful compilation alone does not prove that the schedule fits.
See [example machine inputs and contracts](../FormalRV/Examples/SYSTEM_SPECIFICATIONS.md).
Authored system budgets use `spec gadgetName:` followed by an indented
`resource { qubits: N total, runtime: T ns }`. `spec program:` supplies the whole-program
target; `spec factory:` states implementation resource assumptions. `lower` preserves both
lines of each named block, with their authored values, across regeneration.

The QEC `resource { merges: ..., calls: ..., loops: ... }` footer is a static syntax
census. It counts each retained loop and gadget body once, without expanding calls or
multiplying by trip counts. It is not an execution-resource bound; use the allocation and
service-resource certificates for capacity, total work and timing claims.

⚠ **opam is installed per-user via winget and its switch is NOT on the default `PATH`.**
Without the environment `dune build` reports `Program ocamlc not found`, which reads like a
missing dependency rather than a missing path entry.

```sh
. compiler/ocamlenv.sh          # from the repo root
cd compiler && dune build
```

## `progc` — `.prog` → `.qppm`

`progc --check` returns nonzero on a differing or missing artifact, or a refused
source. Its equality check normalizes CRLF; the summary calls this line equality.
`prepare_qppm` uses the same compiler and reads its result back with the QPPM
parser, checks the expanded include source again, then installs the requested
output atomically. Use it to review candidate outputs before reconciling
hash-bound proof inputs. Repeatable output is not semantic correctness.

### What it is

A faithful port of the Lean pipeline:

| stage | Lean | OCaml |
|---|---|---|
| `use` expansion | `Core/SourceLoad.expandUses` | `progc.ml` §1 |
| parse `.prog` | `QParamSpec/Parser.lean` | `prog.ml` §5 |
| `#rec` / §9.6 rebase | `Parser.resolveRecArgs` | `progc.ml` §3–§4 |
| lower to PPM | `Descent/CoherentPPM.toQParamPPMAST` | `ppmc.ml` §1–§5 |
| Clifford merge | `QParamPPM/RotMerge` + `PauliAlgebra` | `ppmc.ml` §2–§3 |
| resource count | `countsWith` + `buildMemo` | `ppmc.ml` §6, `progc.ml` §5 |
| print | `QParamPPM/Render.lean` | `ppmc.ml` §7 |
| assemble | `scripts/emitters/EmitQppmExamples.lean` | `progc.ml` §6 |

### ⚠⚠⚠ AND SINCE 2026-09-04 IT NO LONGER TESTS AGREEMENT — ONLY IDEMPOTENCE

`--check` compares against the artifact ON DISK.  The September 4 example review
(`FormalRV/Audit/ExamplePipelineReview_2026_09_04/`) named three defects in this file — literal
`m[]` record indices, a body footprint priced with `eval0`, and `trips * body` applied to a body
that mentions its binder — and fixing them changed the emitted text.  The artifacts were
regenerated FROM THIS COMPILER, so the 22/22 below is now this compiler against its own output.

★ THE LEAN EMITTER IS THE ONE THAT IS BEHIND.  `scripts/emitters/EmitQppmExamples.lean` still produces the
old text, defects included, so re-running it would REVERT three findings.  Do not treat a
divergence between the two as evidence about this side until that emitter carries the same three
fixes; `FIXES.md` in the review folder lists them and the Lean reader arms the lower two layers
now need.

### The simplification pass — on by default, `--no-canon` opts out (2026-09-21)

`docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.6–3.7.  Before any emitter prints a symbolic
expression — a `.qppm` body index, header width or resource column, every `.qec`/`.sysprog`
index — the expression is spelled through the VERIFIED Lean normaliser
`FormalRV/Core/Symbolic/Poly.lean`, which this compiler does not copy: it runs the executable
built by `lake build nexpr_canon` (`FormalRV/Tools/NExprCanon.lean`) as a child process and
exchanges structural S-expressions with it (`lib/canon_service.ml`).  `Qppm_ast.map_exprs` is
the pass over a body.  `--no-canon` restores the unsimplified spelling (for diagnosing the
lowering, never for an artifact).  `progc --out DIR` writes compiled units under DIR so output
can be inspected without touching an artifact.  `test/canon_service_test.ml` asks the service
the shape pins of `FormalRV/Core/Symbolic/Pins.lean` and drives the corpus agreement test
(`scripts/generators/extract_corpus_exprs.py`, `scripts/lean_checks/CheckNatPolyAgreement.lean`).

A placement rides on the instruction: `g(args) @ shift(e)`.  The parser used to turn that into
a placed BLOCK `@ shift(e):` and the emitter printed it back; the Lean reader refuses that form
(`Parser.lean`: "a placed BLOCK is not syntax") and so does the owner, so `prog.ml` keeps the
map on the call and `render_body` refuses to print a block.  Downstream, the `.qec` lowering
(`rules1.ml`, R1.7') lowers a placed call as the call under an `Embed` of its offset — the same
composition into the flat source index that the block form got — instead of refusing it.

⚠ The `.sysprog` renderer's cache scope (`Sys_ast.with_render_cache`) used to REPLACE the
installed normaliser with the cached legacy `norm`, so the pass never reached a `.sysprog`
listing while the flag said otherwise.  It keeps an installed normaliser now (the canonical
pass memoises on its own) and only falls back to the legacy cache when none is installed; the
`.qec` region printer (`Qec_print.fmt_region`) goes through `fold_pr` like every other index.
The Lean emitter runs the same pass through `QppmFile.canonExprs`
(`FormalRV/QParamPPM/CanonExprs.lean`).

### ★★★ The acceptance test is BYTE IDENTITY, and nothing else would do

A `.qppm` is an **input to proofs** — `qppm_spec_def` reads it off disk, and
`Examples/<Example>/ArtifactIsTheCompilation.lean` and each rung's
`Examples/<Rung>/PPMSpecSat.lean` `decide` against it. So a one-character difference
is a different program and every theorem about it is about something else. `--check` diffs
against the shipped artifact and reports the **first divergent line with both sides**; a diff
with no location is not a diagnosis.

```
$ ./compiler/_build/default/bin/main.exe progc --check
  ...
  20 byte-identical, 0 differ, 2 refused
```

⚠ **The two refusals are real and named, not silent.** `50_Shor` and `ex_Shor` contain a
quantum control over a gadget CALL, which needs the control pre-pass
(`elimCtrlG` / `ctlClose`, `FormalRV/Audit/Vanilla/Semantic/Composition/CtrlDescend.lean`). That pass takes a **slot
table that is an INPUT, not a derivation** — at the naive value the inner copy address collides
with the outer and the emitted instruction becomes `CX q q`, which CLEARS the wire and silently
zeroes the control. Porting it means porting that hand-validated table, so `progc` refuses those
two by name rather than emitting something plausible. Use the Lean emitter for them.

⚠ **Nothing is written unless the compiler's own `.qppm` reader takes it back**, with the same
gadget count. Not ceremony: a printer that emits text its own reader rejects makes an artifact
nobody can round-trip, and a gadget COUNT alone is blind to a statement dropped *inside* a
gadget — the defect that once cost all fourteen artifacts lines while every count stayed right.

### Speed

Measured on the full 22-unit corpus, warm:

| | wall clock |
|---|---|
| `lake env lean --run scripts/emitters/EmitQppmExamples.lean` | **36.5 s** |
| `qppmc progc --check` (compiles **and** byte-compares) | **0.28 s** |

≈ **130×**. ⚠ **The speed-up is not from doing less.** The site counter is threaded exactly as
the Lean emitter threads it, the Clifford merge stops at exactly the same undecidable pairs, and
the resource count folds in exactly the same places — which is what byte identity on 20 of 22
artifacts demonstrates. The difference is that this is compiled native code and the Lean emitter
runs in Lean's interpreter.

### Four things that cost a debugging cycle each

1. **`c: K` carries `#rec + K`.** `parseGadgetHead` bases the declared record width the same way
   it bases the slots, so a program prints `c: <qubits>+K` and a gadget prints `c: K`. Parsing
   `K` bare made every program header differ.
2. **`(e >> k) % 2 = 0` is the SAME predicate with the polarity bit set.** `GPred` has no
   negation; `not` is realised by swapping the branches of the `ite` it guards.
3. **There is no `Circ.callRev` constructor.** A reversed call is a call to `!rev!g` — the
   direction rides on the NAME, so it survives substitution, placement, `peval` and fuel
   exhaustion, the four places an `inv` node could be separated from its body.
4. **`≠`/`≤`/`≥` round-tripped through latin-1 and double-encoded**, so the replace never fired
   and every `if i ≠ 0:` in the corpus was refused. The source now uses ASCII escapes.


### Machine supply and factory implementation contracts

The QEC-to-system compiler rejects `cycle_ns` and `factory_tiles` as machine inputs.
QEC cycle duration must be derived from a schedule and primitive latency/service constraints.
There is no independent cycle header or implicit 1000-ns conversion.

A configuration file selected by `--machine FILE` (or the sibling `.machine` path) may contain
both a `machine { ... }` block and a separate `spec factory:` block. The factory contract uses
physical `output_qubits` and `workspace_qubits`, a `latency` in ns, and explicit gate, decoder,
classical-bandwidth and routing-bandwidth reservations. It is emitted unchanged as a contract;
an existing output contract must agree during regeneration. Magic lowering requires this explicit
workspace contract and continues to emit allocation and release of that workspace. Its resource
proof remains an obligation of the chosen factory implementation.

The compact resource scheduler uses the same structural path for supported rectangular loops
with symbolic or literal bounds. It schedules their closed leaf once and retains named calls.
Knowing the count does not license unrolling a loop at this entry point. Unsupported changing
footprints or triangular loops retain their original schedules and still require admission.
Concrete call analysis shares its 200,000-node traversal budget across all fresh callee
instances. Fixed exported bodies and identical-argument summaries are reused. Reaching
the budget preserves the complete input schedule; it does not omit operations or establish
resource admission. The independently checked VM remains responsible for admission.
`Examples/HierarchicalScalability` checks literal billion-trip compilation and reuse of existing
Lean resource theorems at large symbolic counts. Other caller/callee analysis paths still need
parameterized summaries; this is not a claim that all compiler analysis avoids expansion.

# Ancilla preparation bandwidth

Production machine input requires `ancilla_bandwidth: 64 qubits/us` (replace 64 with the
authored hardware assumption). The compiler preserves it in the emitted machine block.
Strict Lean resource admission reserves `ceil(1000 * count / duration_ns)` throughout each
ancilla request and sums overlapping reservations. The duration remains `reset_ns`.
Factory workspace acquisitions also pay preparation bandwidth over their request window.
Allocations remain charged to physical qubit capacity until explicitly released.
An emitted schedule still needs its Lean admission proof; emission alone is not admission.


### No call is inlined; the source record register

A call is always one node, at every layer. The compiler never expands a gadget at
its call sites, and a caller never supplies a callee's state. A record read whose
latest write R1 cannot name statically reads the *source record register*: one
mutable cell per source record index, in source coordinates, which every write of
that source register stores. That covers a record no writer in the read's unit
accounts for (a record a caller measured, or the program's input), a newer write
that may alias the read (an unproved index separation, a loop that may rewrite the
slot, a recursive call's writes), and a latest write that a runtime guard may have
skipped.

| Layer | Store, after each write of the register | Read |
|---|---|---|
| `.qec` | `source c[i] <- c[lo,hi)` | `when source c[i]:`, `frame on source c[i] ...` |
| `.sysprog` | `c[band] -> parity bits=N ⊕ v < 1 . (c[band] ∧ 1) -> source c[i]` | `source c[i] -> pauli_frame_update ...`, `when source c[i]:` |

A gadget names a cell by the source index its own formals give, so nothing is
passed implicitly and the source language is unchanged. R1 turns the register on
per source register (`c`, `m`) only when some read needs it; every other artifact
is byte-identical. Once a register is kept, every conditional frame and runtime
guard that reads it reads the cell (`Rules1.read_record`), even where the static
lookup would name the writer's bits; a record-parity family keeps its per-trip
bands. The choice then depends only on which registers are kept, and the Lean
layout (`LayoutDerive`) makes the same one. A cell has no declared width, no loop or call relocates it, and
it is exempt from record SSA (a store overwrites it). Both VMs accept it; the
literal VM (`ftq_vm/sysprog.py`) reads a cell only after a store has completed.
The Lean pass chain reads it too (`FormalRV/Compile/Passes/README.md`): every
program that keeps a register validates against R1's output.

`prepare_qec --specialize NAME=NAT` substitutes a declared scalar parameter and
propagates a constant argument that every call site in the file supplies into the
callee's formals (`Qppm_specialize`); gadget bodies and calls are kept.

### Retired: `--select-record-writers` and `--zero-on-skip`

Both options were retired on 2026-09-28 (`docs/design/QPPM_TO_QEC_PASSES.md`
§8.8). `--select-record-writers` lowered an ambiguous record read to a cascade of
equality-guarded frames over at most 32 candidate writers; `--zero-on-skip` let a
command line assert that a skipped guarded call leaves its records zero, an
assumption nothing checked. The source record register (above) reads every such
record soundly, with no candidate bound and no assumed contract, and every default
output is byte-identical to what it was. `prepare_qec` now refuses either option
with this explanation. The independent trace oracle that tested the selection
(`test/record_traces.ml`) now checks the default path.

### Optional passes: `--opt NAME`

Every optimization of `.qppm → .qec` is an optional pass, off by default, and
selected by name: `prepare_qec --opt NAME`, repeatable (`r1_corpus_oracle` takes
the same option). `Optional_passes` is the one registry of names; R1, the rotation
synthesis and the carry pipelining read its cells, not the environment.
`prepare_qec` with no valid arguments lists every pass with its IR and rewrite.

| Option | Former variable | Rewrite |
|---|---|---|
| `synth-rotations` | `FORMALRV_SYNTH_ROTATIONS` | `ppmrot` at a literal depth → certified Clifford+T block gadget |
| `fuse-toffoli` | `FORMALRV_FUSE_TOFFOLI` | Toffoli through one CCZ state, target coupled in `X` |
| `fuse-ccz` | `FORMALRV_FUSE_CCZ` | seven `π/8` injections → CCZ-state teleportation |
| `ccz-twist` | `FORMALRV_CCZ_TWIST` | with a CCZ fusion: fixups absorbed into record-selected readouts |
| `batch` | `FORMALRV_QEC_BATCH` | with `ccz-twist`: the three twisted readouts as one `mergebatch` |
| `parallel-toffoli` | `FORMALRV_PARALLEL_TOFFOLI` | independent fused Toffolis in one-trip loops |
| `fuse-hcxh` | `FORMALRV_FUSE_HCXH` | `H·CX·H` → one surgery CZ |
| `reset-read` | `FORMALRV_RESET_READ` | `H`, `Z` readout, flip → transversal `X` read and reset |
| `fuse-cx-pair` | `FORMALRV_FUSE_CX_PAIR` | two CNOTs sharing a control → one with target `X_t X_u` |
| `fuse-cx`, `fuse-cz` | `FORMALRV_FUSE_CX`, `FORMALRV_FUSE_CZ` | rotation patterns → surgery CNOT, CZ |
| `fuse-h` | `FORMALRV_FUSE_H` | `R(Z) R(X) R(Z)` → `H` through one `\|+⟩` block |
| `fuse-fanout` | `FORMALRV_FUSE_FANOUT` | a guarded-CX loop with one control → one fan-out CNOT |
| `dead-port-read` | `FORMALRV_DEAD_PORT_READ` | last measurement of a port → transversal readout |
| `port-read-any-k` | `FORMALRV_PORT_READ_ANY_K` | the port readouts also at `k > 1` |
| `pipeline-carry` | `FORMALRV_PIPELINE_CARRY` | a loop carrying one block → teleported trips |

`autoccz` (`FORMALRV_AUTOCCZ`) is registered but refused: R1 defines its lowering
and never calls it, so it would change nothing.

The former environment variables still select their passes, so existing scripts
keep working; `prepare_qec` reports each one set as deprecated. Selecting by
option and by variable gives byte-identical output. The R2 binary `qec_sys` and
`Rules2` still read `FORMALRV_PIPELINE_CARRY`, `FORMALRV_RESET_READ` and
`FORMALRV_PORT_READ_ANY_K` themselves.

### Compiling an explicit parameter slice

Repeatable `prepare_qec --specialize NAME=DECIMAL_NATURAL` options fix declared
scalar parameters before lowering. The source file is preserved. The generated
QEC applies only to those explicit values; a witness alone never specializes
the source. Unknown, duplicate, negative, table-valued or witness-conflicting
bindings refuse. The pass substitutes header bounds and bodies without capturing
gadget formals or loop/sum binders, and removes fixed globals from the parameter
and witness lists.

In this mode, a retained gadget formal is also fixed and removed when every call
in the closed source file supplies the same constant. Its actual is removed at
all call sites together, repeatedly through wrappers. Differing call-site values
keep the formal. This changes internal gadget interfaces for this program;
it is not compilation of an externally callable library. No quantum loop is
unrolled and no QParamQEC primitive is added. Specialization and call expansion
are executable transformations without source-refinement certificates.

### Exact table bounds in QEC indices

QEC indices support `tablemax(table, bound)`, the maximum of the table entries at
indices `0 <= i < bound`. Its value is zero for an empty range. Table entries need
not be monotone. The operator uses the same declared table environment as `table[i]`.
It belongs to the QEC index language; the source QPPM expression parser rejects it.

R1 bounds binder-dependent reads by `tablemax(table, upper + 1)` when its bound analysis
derives the index upper bound `upper`. Nested maxima are allowed. This preserves symbolic
loops and gadget calls in the Shor examples. A maximum bounds the per-trip pitch;
it does not assert that the total resource declaration is minimal. An unsupported
index-bound expression still produces a refusal, rather than an assumed table shape.

Each `ppmrot` invocation reserves fresh workspace. Its source-local ancilla and record
bands are translated together at both endpoints, preserving their exact lengths.
The Lean local matcher permits this translation; the independent file-scope checker
still requires the resulting reservations to be within their headers and disjoint.
`QParamQEC.TableMax`, `Compile.BandRelocation`, `Compile.ResourcePitch`, and
`Compile.NativeResourceRegions` prove the corresponding finite-maximum and allocation laws.
These component proofs do not claim refinement of the whole OCaml implementation.

The direct `qec_sys` text reader now also accepts `when c[lo,hi), syndrome[lo,hi):`
blocks, nested ascending loops, and `frame on <explicit bands> <Pauli factors>`.
It preserves empty and overlapping parity groups and rejects malformed/trailing input.
Merge-seam aliases remain refused by this reader because it does not yet reconstruct
their binding context. These additions reuse R2 guard lowering and its existing selector
service scheduling. `FormalRV/Examples/CompiledTextGuards` contains fresh direct CLI outputs,
two machine/spec inputs, source-linked Lean control proofs, and independent VM audits.


`export_lean --source-only` emits the actual parsed source tree and exact source/QEC text,
while omitting the Lean target-tree definition. R1 still compiles the source and saves its
actual `.qec` output. This smaller export is useful for source-only obligations such as the
ranked recursive Lookup fuel proof; it is not target validation. The default full export is
unchanged. Combining `--source-only` with `--certificate` is refused before writing outputs.
