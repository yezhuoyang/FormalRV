# Three-paper executable audit continuation

**Full-paper resource validations: 0/3.** This continuation checks repository
files and local primary-paper sources. It does not import the previous task,
add formal proofs, or replace a missing paper protocol with another code.
The associated compact [JSON evidence](RESOURCE_CONTINUATION.json) records
checks and hashes; disposable logs stay in `compiler/_scratch`.

## Current executable evidence

| Check | Result and scope |
|---|---|
| Root `ftq_vm` discovery | 892 test methods passed, including native OCaml comparisons and resource rejection controls. This does not include every other repository test. |
| New generation CLI tests | Five passed: repeatability, preservation of canonical inputs and existing destinations, failing exit statuses, CRLF comparison, and transitive include changes. |
| OCaml compiler tests | Complete `dune runtest` passes in the isolated `_build_resource_continuation` build directory. |
| Cain–Xu LP24/BB18 | Both real code components rebuilt and readmitted; all fourteen mutations rejected. The separate literal VM agrees on BB18's one-round result. |
| Fresh authored-program generation | GE2021 (35 gadgets), Gidney2025 (53), Cain–Xu (63) each reproduce QPPM bytes in two isolated runs. Fresh GE2021 distance-27 QEC also reproduces. |
| Stored generated stages | Still differ from the current compiler. Canonical proof inputs were preserved; [generation status](GENERATION_STATUS.json) intentionally remains `FAIL`. |
| GE2021 necessary data capacity | Fresh `.prog` → QPPM → distance-27 QEC still requires at least 25,967,709 data qubits against 20,000,000. All seven controls pass. This is rejection, not a peak/runtime certificate. |
| Layout | `scripts/check_audit_layout.py` passes. |

The component bounds remain:

| Code | Repetitions | Peak qubits | Reservation horizon |
|---|---:|---:|---:|
| LP24 | 24 | 8,147 | 91,852,528,000 ns |
| BB18 | 18 | 436 | 4,489,714,000 ns |

These use the existing explicit engineering machine assumptions. They do not
include simultaneous residence/maintenance of the full architecture, transfers,
the arithmetic workload or factory composition, and cannot be added into a
full-paper estimate. Magic production may remain an explicit VM service call.

## Repairs

`progc --check` previously returned zero even when it printed `DIFFERS`. It now
fails on differences, missing artifacts and source refusals, and accurately
labels its CRLF-normalized comparison as line equality. `prepare_qppm UNIT -o
candidate.qppm` emits a review candidate through the existing OCaml compiler,
checks it with the QPPM parser and checks the expanded source again before an
atomic replacement. The generation report binds transitive `use` sources and
keeps fresh repeatability separate from agreement with historical artifacts.

The GE2021 necessary-capacity audit previously started from the stale canonical
QPPM. It now starts from the authored `.prog` and includes, checks preservation
of the complete gadget set, and records fresh QPPM and executable hashes. It
does not change the algorithm or its scratch layout.

The earlier eleven VM failure entries were stale lower-bound expectations.
All charged decoder jobs in those cases require a measurement of at least
500 ns before any decoder work can begin. Independent feasible schedules
attain the improved bound, a delayed schedule leaves it unchanged, and a claim
one nanosecond higher is rejected. Tests retain the separate raw decoder-work
and release-floor assertions. The native OCaml admission mode still does not
certify lower bounds.

The broader rerun found controls targeting deleted comment headers. They now
change the executable machine declarations and still require the intended
resource/readiness failures. Fixture generators no longer reinsert those
comments; explanations remain in Python/documents and the JSON manifest.
The time-unit failure came from a test reading UTF-8 with Windows' default
encoding; the fixture itself was valid. The test now reads UTF-8 explicitly.

## Unresolved paper work

* **Cain–Xu:** the direct QEC system driver remains homogeneous. Memory–processor
  surgery, bridges, maintenance and full workload composition are missing.
  The local primary source, `Library/2603.28627/source/main.tex`, Appendix
  `app:surgery_concrete`, describes dynamic graph surgery but defers exact
  constructions to later work. Counts of vertices/checks alone cannot determine
  the check matrices, decoder or physical circuit. Canonical product surgery
  must not be substituted for these graphs as a paper implementation.
* **Gidney2025:** explicit yoked cold storage and streaming are missing. The
  local primary source, `Library/2505.15917/source/main.tex`, lines 1177–1180,
  explicitly leaves workload-dependent cold-storage analysis/simulation open.
  The distance-25 hot-patch components do not implement the million-qubit
  architecture's cold memory or its stream to hot storage.
* **GE2021:** the fresh program has 35 gadgets, including `holdCtrl` and
  `mulInPlaceConst`; the previous experimental system-contract list lacks those
  two. A scratch-only attempt with explicit provisional ceilings still timed
  out at 75 seconds during lowering. This is a bounded diagnostic run, not a
  resource result or a precise performance benchmark. The resident-data
  rejection already prevents admission of the current dense layout. Scratch
  reuse needs a justified implementation change; complete valid system
  contracts, lowering and VM admission remain necessary afterward.

Coordination with the active QPPM-to-QEC task reserved its Lean proof and
ResourceComposition artifacts. This continuation changed no Lean declarations
and made no new claim of compiler quantum correctness or fault tolerance.

## Reproduction

Build `bin/main.exe`, `bin/prepare_qppm.exe`, `bin/prepare_qec.exe` and
`bin/qec_sys.exe` in the OCaml compiler environment. Then run from the root:

```text
python scripts/check_paper_generation.py --compiler compiler/_build_resource_continuation/default/bin/main.exe
dune build --root compiler ./bin/qec_data_probe.exe
compiler/_build/default/bin/qec_data_probe.exe FormalRV/Audit/Resource/PaperInputs/GE2021/FullDataCapacity/program.qec FormalRV/Audit/Resource/PaperInputs/GE2021/FullDataCapacity/input.machine FormalRV/Audit/Resource/PaperInputs/GE2021/FullDataCapacity/parameters.witness --path gModExpIdealLoaded,gMultiplicationRwLoaded,gMultiplyAddRwLoaded,gLaRwAtLoaded,copyWindowTo
python scripts/vm_audits/audit_cainxu_code_blocks.py
python -m unittest discover -s ftq_vm -p test_*.py
python -m unittest discover -s compiler/test -p test_generation_cli.py
python scripts/check_audit_layout.py
```

Set `PROGC_BIN` to another built `main.exe` to relocate the CLI tests.
The generation check should currently return nonzero. The capacity probe returns
an expected rejection (status 2); it is not resource admission.
