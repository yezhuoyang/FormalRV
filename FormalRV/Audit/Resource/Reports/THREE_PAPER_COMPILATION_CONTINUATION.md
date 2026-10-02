# Three-paper compilation continuation — 2026-09-24

**Admitted full-paper resource validations: 0/3.** Compilation, executable
resource admission, quantum semantics and formal proof are separate claims.
No QParamQEC primitive syntax has been added. Canonical proof-bound QPPM and the
historical GE2021 QEC were preserved. `GENERATION_STATUS.json` remains `FAIL`:
fresh generation is repeatable, but those stored snapshots are not reproduced.

The latest [staged GE exponent-boundary candidate](../../GidneyEkera2021/Resource/Reports/EXPONENT_BOUNDARIES.md)
uses the paper's 2026/1003-bit register split and 3029 actual exponent bits within
606 five-bit lookup windows. It addresses two of the five identified entry
conflicts on top of the workspace repair. All 29 focused tests pass, fresh QPPM
and distance-27 QEC repeat, and full OCaml SysProg compilation completes in
868.443 seconds, emitting 81,282,514 bytes. The native VM reports nine missing
scalar inputs; it does not execute the body. Its over-capacity control rejects.
Three width/preparation conflicts, complete execution data, and the paper's
recycled physical schedule remain open. Canonical program/Lean files are
unchanged for the concurrent source-bound audit. This adds no full-paper
validation or formal proof. The [receipt](../../GidneyEkera2021/Resource/Reports/EXPONENT_BOUNDARIES_AUDIT.json)
binds the exact artifacts, tool hashes and native VM outcomes.

The earlier [staged GE2021 workspace repair](../../GidneyEkera2021/Resource/Reports/WORKSPACE_REUSE.md)
also compiles through the complete public OCaml pipeline. QPPM and distance-27
QEC repeat exactly; full SysProg generation takes 757.599 seconds and emits
80,982,786 bytes. Source-derived initial data falls to 13,662,918 qubits. The
native VM now refuses missing execution inputs instead of initial data capacity,
and its over-capacity control still rejects. Eight coherent component/address
methods and eight generation CLI methods pass. The candidate remains isolated
from the ongoing canonical Lean build; source-bound proof updates and all five
paper-point input/width conflicts remain. This adds no full-paper admission.

The focused GE2021 follow-up now has a concrete negative VM result on the
complete historical SysProg: **39,626,982 initial data qubits exceed its
20,000,000-qubit machine**, before body execution. The partial inputs use the
minimum layout derived from the source; they are not a full execution witness.
Five selected paper values also violate the authored entry contract. These
findings supersede “missing inputs alone” as GE's next blocker. See the
[execution-input audit](../PaperInputs/GE2021/ExecutionReadiness/README.md).
The current authored layout/parameterization must be repaired before a justified
full-paper run; the conditional source theorem does not establish paper-point
admission. No authored source or generated program was changed by this check.

The latest checkpoint is
[loop record preservation and canonical rendering](LOOP_RECORD_PRESERVATION_CONTINUATION.json).
The compiler now preserves an incoming record across a loop when a conservative
write-set analysis proves every loop write is separate from that record. It
includes overwritten writes, nested loops, retained calls and both scalar
branches, with separate C/M namespaces. Unknown cases keep the original
refusal; previous-iteration value selection remains unsupported. No source
precondition or witness is silently assumed.

This passes 648 independent write-set cases and 35,744 source/target traces.
The ten-method public pipeline/VM suite passes, covering ordinary/compact SysProg
and native/literal VM checks. Two of those methods initially timed out after
the shared repository enabled verified canonical rendering by default. The
service's cached replies were decoded into fresh identical trees, causing
printer-cache collision chains. Exact decoded-subtree reuse, with a 65,536-entry
cache limit, repairs this without changing arithmetic or the service protocol.
The captured case now compiles in 17.481 seconds after exceeding 180 seconds.
Canonical pins, cold/warm decoding, cache turnover and bounded-sum restoration
also pass. The earlier complete compiler/VM suites below were not rerun or
relabelled as this checkpoint's checks.

Current fresh generation repeats for all three papers. The default distance-27
GE2021 QEC remains byte-identical to the previous review candidate. The current
Gidney source still refuses possible loop-carried aliasing at the six explicit
Table 5 values; its scratch/recBase separation still needs checked transport.
No paper program has been replaced with a simplified stand-in.

| Paper | Fresh QPPM → QEC | Full QEC → SysProg / VM |
|---|---|---|
| Gidney–Ekerå 2021 | Complete, repeatable distance-27 review candidate from fresh OCaml QPPM. | Historical full compilation emitted 681,075,103 bytes. Its latest VM attempt rejects 39,626,982 initial data qubits against 20,000,000; the selected paper point also conflicts with the authored entry contract. No full-paper resource total is admitted. |
| Gidney 2025 | Fresh QPPM from the current repaired source repeats byte-for-byte. Optional nested record selection at six explicit Table 5 scalar values passes the lookup export; distance-25 lowering now refuses a possible loop-carried overwrite. | No complete QEC or SysProg. Cold-storage/yoke composition also remains absent from the paper input. |
| Cain–Xu 2026 | Complete, repeatable all-LP24 comparison using the actual code declaration. | This comparison refuses the missing factory workspace contract. It is not the selected heterogeneous LP24/BB18 architecture; no full-paper SysProg or VM admission is claimed. |

The Cain–Xu source/profile distinction remains material: the authored arithmetic
follows the time-efficient structure, while the selected 11,033-qubit LP24/BB18
space-efficient profile uses Gidney2025 arithmetic. The all-LP24 comparison stays
in compiler scratch. Generic PPM transfer and correlated logical streaming
examples stay outside paper program roots; they do not implement the paper's
bridge, independent cold-check phases, yokes or factory packing.

## Current compiler and VM work

The optional `qec_sys --compact-expressions` pass uses existing zero-period
singleton loops to share repeated arithmetic. It interns exact syntax, selects
dependencies using their remaining size after child sharing, and processes outer
lexical regions before their children. Fresh names, scope admission and local
placement preserve loop/guard environments and skipped-body behavior. Its
initial 64-node threshold and 4,096-binding regional cap are text-generation choices;
the threshold rises until the complete candidate set fits, avoiding starvation
of large expressions late in a region. They add no physical operations.
A regression shrinks 2,048,451 bytes to 6,021.

Large gadget spans can be passed through an extra ordinary scalar argument,
computed from the original span at each call. Extraction interfaces and the
relative preparation helper are excluded. Caller/global capture and relocated
frame dependencies retain their original headers. The VMs still check the body
against the duration: both reject a deliberately shortened span with `CALL_SPAN`.

Folding, normalization and printing caches now end at each gadget boundary.
The arithmetic and precedence rules are unchanged. Nested cache restoration,
including exceptions, is tested. The earlier full run is retained separately in the JSON checkpoint.

The native VM interprets exact zero-period singleton loops in the original
allocation frame, extending only the scalar environment. Flat lifetime checks
remain active. Exact 128-bit singleton endpoints and zero affine coefficients
are covered, and refusal diagnostics have a bounded UTF-8 excerpt.

Native `table[index]` and `tablemax(table, bound)` now read explicit finite tables
from `--inputs FILE`. That file can also supply the missing scalar witness,
without overriding existing witness values or modifying generated stages.
Nonmonotone maxima, exact large integers and affine table segments are supported;
nonuniform single-index reads use bounded exact partitioning. Missing entries,
unsupported cases and exhausted limits refuse. The launcher streams hashes of
the program, evaluator and inputs before and after execution.

## Executable evidence

- The complete OCaml `dune runtest` suite passes after per-gadget renderer caches.
  The subsequent adaptive threshold has separate AST and four public-pipeline
  checks; the earlier whole-suite result is not relabelled as a later run.
- Nine focused public-pipeline/native/literal methods pass at the dependency-order
  checkpoint. Four public-pipeline methods pass again after the adaptive threshold.
  These sets overlap; they are not thirteen independent new tests.
- Independent AST traces check 200 numeric-field/order/time cases, nested call
  execution and spans, capture/frame restrictions, empty loops, skipped guards,
  deterministic output and the limited-binding regression.
  The adaptive threshold also checks a late expression after many earlier candidates.
- Printer/normalizer checks cover 800 exact printer comparisons, 800 normalized
  tree comparisons, 500 cache-turnover controls and nested cache restoration.
- The root VM suite checkpoint passes: 929 methods in
  344.998 seconds after native table/input support. Fifty-five
  focused methods pass after the subsequent strict-decimal input check, including
  30 seeded table programs compared with
  the independent literal VM and rejection controls. The public PPM pipeline
  emits actual `tablemax` expressions and matches a separately compiled constant
  source with both ordinary and shared SysProg output. No generated stage is edited.
- Actual LP24 and BB18 extraction were recompiled with the final system compiler
  and readmitted by the native VM. Their bytes and one-round bounds are unchanged:
  8,147 qubits / 3,828,147,000 ns and 436 qubits / 250,373,000 ns, respectively.
  These are components, not full-paper totals.
- Audit layout validation passes. No Lean proof was added or extended by this work.

## GE2021 execution boundary

GE2021 full public OCaml compilation completed in 1,739.144 seconds and emitted 681,075,103 bytes. The actual VM attempt reports `ERROR` / `WITNESS`; no full-paper resource total is admitted.

Earlier bounded runs and saved-AST diagnostics are retained in the checkpoint.
The body-only sharing run timed out after 1,800.873 seconds with more than
2.2 GB accumulated during rendering. That was an in-memory prefix, not an emitted
program or a resource result. Saved-AST diagnostics are not substitute public
compilations; the public runs have their own executable and input hashes.

The actual VM refusal is now `WITNESS`, replacing the earlier unsupported-table
implementation boundary. The fresh QEC declares 30 scalar parameters and has no execution witness. The
existing capacity witness supplies only eight, leaving 22 unspecified. It has
been passed separately through `--inputs`; the VM confirms those 22 missing
values. No generated stage was modified. The table reads `T`, `Tbar`,
`synthAnc`, `synthBits` and `tSynth` still require actual paper execution data.
Finite-table evaluation is now implemented; the missing values are not invented.
The JSON records both actual VM attempts. Full SysProg byte reproducibility
has not been established by repeating the final long-running command.

The existing dense-layout necessary-condition check needs at least 25,967,709
resident data qubits, exceeding the fixed 20-million machine before ancillas or
factories. This is a statement about the repository program's current layout,
not a full VM peak or a refutation of the paper. Logical scratch reuse and the
complete physical protocol still require implementation and validation.

## Gidney2025 source and record boundary

The ongoing proof task confirmed its repair of twelve bounded classical
discrete-log rows and two arithmetic existence preconditions. The current
authored SHA is `2caf1b6a96006eb19695d1f7a5fe83274f37feacdd2b07da5616a03d5ee63ae3`.
Quantum gadget bodies and outcome bounds are unchanged. The new source was
compiled into separate review candidates, preserving canonical proof snapshots;
its QPPM repeat is identical and its QEC refusal is recorded under that new hash.

`--zero-on-skip gLoop4Step:mxDescending` remains an explicit source semantic
assumption with separate executable controls. It does not apply to the arbitrary
incoming `cb+rOff` bit in `gUnloop3Step`. The source precondition places this bit
outside the local scratch footprint; `HoareUnloop3StepCells.layout_of_requires`
and `flag_dance` address that source-level separation. The retained-call compiler
still lacks its input-record transport and binding checks. Suppressing the
refusal or replacing the bit by zero would change the program.

The [incoming-record continuation](INCOMING_RECORD_CONTINUATION.json) now records
an optional `--inline-gadget NAME` compiler pass. Selected consumers are expanded
inside their callers while loops and other calls remain symbolic/retained.
Incoming-record components pass 73 independent source traces, the complete
compiler test suite and six public compiler-to-VM integration methods. The
default GE2021 QEC is byte-identical to its previous output.

The earlier expansion-only full Gidney attempt refused: its caller-level index can alias
a newer scratch write without the authored separation precondition. This pass
does not assume that precondition or replace the input bit. No full Gidney QEC
or new full-paper resource total is claimed. See the
[implementation boundary](../../../../docs/design/PAPER_PIPELINE_CONTINUATION.md#conditional-source-records).

See the [hash-bound checkpoint](THREE_PAPER_PIPELINE_CHECKPOINT.json) for commands,
executable/input hashes, VM reports, exact checkpoints and remaining obligations,
and the [implementation notes](../../../../docs/design/PAPER_PIPELINE_CONTINUATION.md)
for the compiler settings. Existing single-code Lean certificates do not certify
these new executable transformations or the missing paper-specific protocols.

## Earlier record-selection continuation — 2026-09-21

`prepare_qec --select-record-writers` composes with selected call expansion.
It chooses the newest source writer for a single Pauli-frame correction using
existing scalar equality and zero-or-one-trip QEC loops. Scalar-conditional
presence and membership in one injective affine producer loop are checked;
the actual lower bound permits `trip-1` over `[1,n)`. Each candidate retains
its own allocation depth. Source preconditions are not silently assumed.

The full compiler suite passes, as do 12,064
independent source/target record traces and all 7 public
compiler/VM methods (71.634 seconds). The new method
covers six scalar/loop parameter settings with ordinary and compact SysProg on
both VMs. This does not rerun the historical 929-method root VM checkpoint or
prove the quantum implementation of measurement. Native-plan certificate export
explicitly refuses the new mode. The default GE2021 QEC is byte-identical.

That earlier full Gidney2025 retry refused a nested lookup-record export whose source
index includes `(2^j-1)*2^(2*w3-j)-j+(k-1)`, with `k`'s range depending on `j`.
The export representation stores one producer binder; choosing this two-binder
writer is not established. Runtime-guarded, loop-carried and overlapping-loop
ordering barriers also remain. No complete Gidney QEC or new full-paper resource
total was produced. Cold-storage/yoke and other physical-protocol gaps persist.

See [exact commands, hashes and evidence](RECORD_SELECTION_CONTINUATION.json).

## Nested records and explicit parameter specialization — 2026-09-21

Nested producer binders now survive call transport. The optional record-selection
path expands bounded outer metadata in newest-iteration-first order, keeping
quantum loops symbolic. It requires one export per source register, at most 32
outer iterations, 32 resulting exports and 256 metadata visits. Ambiguous ordering
among multiple producer body positions still refuses.

The new `--specialize NAME=DECIMAL_NATURAL` compiler setting fixes declared scalar
values without changing language syntax or editing source files. A VM witness
alone does not specialize the program. Constants pass through retained wrappers
only when all call sites agree; differing values retain the formal. These are
closed-program interfaces, not an externally callable library.

The actual Gidney retry uses `w1=6`, `w3=3`, `w4=5`, `f=33`, `ell=21`, `m=1280`
from [the paper's RSA-2048 Table 5](https://arxiv.org/html/2505.15917v1).
This partial parameter slice is not a complete execution witness. It passes the
earlier nested lookup and now refuses a possible loop-carried overwrite. The
source's `recBase`/scratch separation precondition has not been transported as a
checked compiler fact. The existing explicit `gLoop4Step:mxDescending` zero-on-skip
assumption remains unproved. No complete Gidney QEC or resource result is claimed.

A concurrent authored-source change was detected before publication. Two fresh
QPPM generations from the changed source were byte-identical, and the repeated
optional paper attempt reached the same loop-carried refusal. The earlier attempt
remains associated with its original source hash; canonical stages were preserved.

The native VM now evaluates small dependent inner-loop bounds using its existing
bounded exact partition mechanism. Ownership, address, service and capacity
checks remain active; a wrong release and a larger unsupported range still refuse.

The complete compiler checkpoint passes, together with
24,480 independent source/target record
traces, 14 specialization traces, all nine public compiler/VM methods
(179.472 seconds), and 50 additional VM regression
methods (29.928 seconds). Ordinary and
compact generated SysProg are checked against the native and literal VMs. Empty
repeated bodies retain a conservative symbolic horizon. The default GE2021 QEC
is byte-identical and audit layout passes. The historical 929-method root suite
was not rerun. These are executable checks, not new formal proofs.

The full-paper total remains **0/3**. GE2021 still needs execution inputs, and
Cain–Xu's selected heterogeneous architecture and factory workspace remain
incomplete. Paper-specific cold-storage/yoke protocols remain unresolved.
See the [nested-record checkpoint](NESTED_RECORD_CONTINUATION.json) for exact
commands, hashes, test scope, earlier failed attempts and the remaining refusal.
