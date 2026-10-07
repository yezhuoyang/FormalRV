# FormalRV

Machine-checked resource estimation for fault-tolerant Shor's algorithm.

[![Lean 4](https://img.shields.io/badge/Lean-4.29.1-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.29.1)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.29.1-orange.svg)](https://github.com/leanprover-community/mathlib4)
[![CI](https://github.com/yezhuoyang/FormalRV/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/yezhuoyang/FormalRV/actions)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

API docs: <https://yezhuoyang.github.io/FormalRV/>

## What this is

FormalRV writes a quantum algorithm as a parametric program, compiles it through four
languages down to a scheduled program for a fault-tolerant machine, and checks each step.
The programs are text files on disk. Lean 4 parses them, states their specifications and
proves the gadgets and compiler passes. An OCaml compiler produces the lower stages, and
independent resource VMs replay the final `.sysprog` against an explicit machine description.
The main use is auditing published resource estimates for factoring RSA-2048: each paper's
algorithm is written as a `.prog`, compiled, and its claimed qubit count and runtime are
compared with what the checked pipeline gives. Whatever cannot be proved is stated as an
explicit gap or hypothesis.

> **Snapshot status (2026-10-06).** This commit records work in progress from several
> parallel lines of work, including an in-progress reorganisation of the CainXu2026 proof tree.
> The last full green build of `FormalRV.Targets.All` was on 2026-10-04 (11,882 jobs, commit
> `e7365e37`). This snapshot has not been rebuilt as a whole. Figures marked *provisional*
> below may still change.

## Language design

Each stage is a separate language with its own parser, semantics and specification layer in
Lean. Every stage is a plain-text file that a person can read and review.

| Stage | Level | Language (Lean) | Spec layer | Compiler proofs for the step down |
|---|---|---|---|---|
| `.prog` (QParam) | gate-level source | [`FormalRV/QParam`](FormalRV/QParam) | [`FormalRV/QParamSpec`](FormalRV/QParamSpec) | `.prog` to `.qppm`: [`FormalRV/Descent/Passes`](FormalRV/Descent/Passes) |
| `.qppm` (QParamPPM) | Pauli-product measurements | [`FormalRV/QParamPPM`](FormalRV/QParamPPM) | [`FormalRV/QParamSpecPPM`](FormalRV/QParamSpecPPM) | `.qppm` to `.qec`: [`FormalRV/Compile/Passes`](FormalRV/Compile/Passes) |
| `.qec` (QParamQEC) | code blocks and lattice surgery | [`FormalRV/QParamQEC`](FormalRV/QParamQEC) | [`FormalRV/QParamSpecQEC`](FormalRV/QParamSpecQEC) | `.qec` to `.sysprog`: [`FormalRV/Compile/SysPasses`](FormalRV/Compile/SysPasses) |
| `.sysprog` (QParamSys) | timed machine schedule | [`FormalRV/QParamSys`](FormalRV/QParamSys) | [`FormalRV/QParamSpecSys`](FormalRV/QParamSpecSys) | resource replay in [`ftq_vm`](ftq_vm) |

- **`.prog`: parametric gate-level circuits.** The language has loops, gadget calls, explicit
  register placement and mid-circuit measurement. The parameters are symbolic (for example the
  modulus width `n`), so one program and one proof cover every size, including RSA-2048. Each
  gadget carries a `requires / assumes / ensures / outcomes` specification, and the outcome rows
  state success probabilities.
- **`.qppm`: logical Pauli-product measurements.** Programs measure Pauli products, track
  Clifford frames and consume magic states (`|T>`, `|CCZ>`). Each printed specification states a
  trace-distance bound `||Tr_anc(.)||_1 <= E + 2·L`:
  - `E` is the synthesis error, for example from approximating the inverse QFT's rotations.
  - `L = pM·N_M + pY·N_Y + pT·N_T + pI·V` is the logical-noise sum over located operations.
    Each count is derived from the program. The rates are declared in a `noise` block.

  See [`LOGICAL_NOISE_LOCATIONS.md`](docs/design/LOGICAL_NOISE_LOCATIONS.md).
- **`.qec`: code blocks and lattice surgery.** Qubits here are virtual and fully connected. Every
  ancilla preparation gets a fresh logical block, in SSA style. Surgery geometry and routing are
  left to the system layer.
- **`.sysprog`: the machine schedule.** A timed program of system calls (route, surgery, decode,
  maintenance rounds) for an explicit machine description (a `.machine` input file). The
  description fixes the qubit count, decoder count, classical bandwidth, reaction model and code
  parameters. Nothing is assumed about the machine beyond that file.
  - Every instruction and its machine constraints are listed in [`MachineSpectable.md`](MachineSpectable.md).
  - The compiler generates explicit contracts for each gadget
    ([`SYSPROG_GENERATED_CONTRACTS.md`](docs/design/SYSPROG_GENERATED_CONTRACTS.md)).
- **Program stage folders.** A stage is a folder `NAME.<ext>/` holding a header, one file per
  gadget plus its `.spec`, `main`, and a `sources` build list. Joined, the files are
  byte-identical to the single-file program they replace
  ([`PROGRAM_STAGE_FOLDERS.md`](docs/design/PROGRAM_STAGE_FOLDERS.md)). Read stages only through
  the shared readers named in [`AGENTS.md`](AGENTS.md).

The general theory under these layers lives beside them:
- [`FormalRV/Shor`](FormalRV/Shor): order finding, success probability, Ekerå–Håstad.
- [`FormalRV/Arithmetic`](FormalRV/Arithmetic): adders, multipliers, lookup.
- [`FormalRV/QEC`](FormalRV/QEC): CSS codes, lattice surgery.
- [`FormalRV/Core`](FormalRV/Core): gate semantics, symbolic index arithmetic.

## Compiler design

**Passes are derivation rules.** Each step down the stack is a chain of single-purpose passes.
Each pass is a fixed set of rewrite rules, and each rule is proved sound once in Lean. The
OCaml compiler emits the lower stage, and Lean checks that emitted artifact against the rules
(translation validation). So, for the first two steps, the OCaml compiler is not part of the
trusted base: a wrong output fails the check instead of producing a wrong theorem. Optional
optimisations are separate passes, off by default, each with its own soundness argument.

| Step | Passes | Main Lean results | Status |
|---|---|---|---|
| `.prog` to `.qppm` | P0–P8 ([design](docs/design/PROG_TO_QPPM_PASSES.md)) | `compile_sound`, `compiled_run_lowers`, `ground_endpoint_mixed_ct`, located noise `LocatedAs.close`, `SpecText.specs_are_the_transport` | complete for all three papers; control elimination still in scratch |
| `.qppm` to `.qec` | L0–L6 ([design](docs/design/QPPM_TO_QEC_PASSES.md)) | `EndToEnd.compile_sound`, `Certify.compile_sound_certified` | complete against the ideal (noise-free) semantics; per-artifact checks not yet rerun for the newest programs |
| `.qec` to `.sysprog` | P0–P7 ([design](docs/design/QEC_TO_SYS_PASSES.md)) | `Syscall.check_runs`, `Capacity.capOK_sound`, `Allocation.bands_disjoint`, `Spans.within_span`, `Chain.unit_resource_sound`, `Certificate.checkTree_sound` | per-check lemmas only, with no end-to-end theorem yet; the OCaml checkers (C2, C4–C6, K4–K6, L1–L3) are trusted, and only the C4 export is re-checked in Lean |

**Independent resource VMs.** A `.sysprog` counts as a resource result only after it passes the
VM. The VM replays the schedule against the machine file and checks registers, allocations,
exclusive use, capacities and timing budgets. It is independent of both the compiler and Lean.
Two implementations exist, a Python text VM and an OCaml symbolic VM. The symbolic VM runs
loops symbolically instead of unrolling them, which is what makes RSA-2048 sizes feasible. A
differential campaign checks the two VMs against each other. It found four VM soundness
defects between 2026-10-04 and 2026-10-06; three are fixed, and the fourth is partly fixed
(`a10cb1c0`).

## Verification results

### Semantic correctness (Lean)

| Paper | Source program | Compiled `.qppm` | At the RSA-2048 point |
|---|---|---|---|
| [GidneyEkera2021](FormalRV/Audit/GidneyEkera2021) | `rw_top_semantic`: `Pr[ehRecoverable] ≥ 1 − ehTail − 2^−ehB` (Ekerå A.2 offset reduction) | all 45 gadgets are verbatim the pass chain's output; `artifact_meets_spec_e2e`; `artifact_meets_printed_spec`: `‖Tr_anc‖₁ ≤ E + 2L`, `Pr ≥ … − E − L` | success bound 0.991950 ≥ 0.99; `E` and `L` not yet instantiated |
| [Gidney2025](FormalRV/Audit/Gidney2025) | every spec row from the top down to the leaves; `top_outcomes_of_gap`: `Pr ≥ 1/8` under the paper's **Assumption 2**, kept as a named hypothesis | 51 of 53 gadget rows; printed spec `1/8 − E − L` | `paper_point_meets_printed_spec`, with Assumption 2 and the layout as hypotheses |
| [CainXu2026](FormalRV/Audit/CainXu2026) | `cx_top_semantic`: same form as GE2021 | 58 of 58 gadgets; end-to-end and printed-spec theorems | success bound 0.991950 |
| [Vanilla](FormalRV/Audit/Vanilla) (textbook Shor) | `shor_correct`; `Pr ≥ κ/(log₂N)⁴` with κ = 4e⁻²/π² | (none; reference lane) | (none) |

### Resources (compiler + VM)

| Paper | Our compiled figure | Paper's claim | Status |
|---|---|---|---|
| GidneyEkera2021 | **16.304 d**, peak 16,096,437 qubits on a 22,325,184-qubit machine | 7.31 h with retries ("8 hours"), about 20 M qubits | VM-admitted in measured-services mode; **provisional** until the full run on the VM with the fourth fix |
| Gidney2025 | **63.1 d**, peak 1,329,658 qubits on a counterfactual 3 M-qubit machine | about 12 h per shot, 897,864 qubits on 1 M | VM-validated 2026-10-06, but before the last two VM fixes; on the paper's 1 M-qubit machine both our layouts are refused (511 hot blocks against the paper's ~270) |
| CainXu2026 | declared span 6.41×10⁷ d; data register 211,120 qubits | 97 d, 102,000 qubits | compiler-checked only; no VM replay yet |

These are figures for *our* compilation of each paper's algorithm on an explicitly stated
machine. They are not lower bounds on what the paper's authors could achieve. Each paper's
`Resource/Reports` folder attributes the difference to specific causes:
- serial structure in our schedule, for example 87–90 % of a Gidney2025 loop-1 trip is our
  serial lookup fan-out;
- a reaction time derived from a decoder model instead of a fixed 10 µs;
- machine parameters the paper leaves implicit.

The GE2021 sensitivity study is
[`GAP_AND_SENSITIVITY_2026_10_02.md`](FormalRV/Audit/GidneyEkera2021/Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md).
The CainXu2026 gap report is
[`CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md`](FormalRV/Audit/CainXu2026/Resource/Reports/CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md).

### Trust base and scope

- **Axioms:** only the standard ones (`propext`, `Quot.sound`, `Classical.choice`). The
  `#verify_clean` gate ([`FormalRV/Verifier/ProofGate.lean`](FormalRV/Verifier/ProofGate.lean))
  enforces this.
- **No `sorry` or `admit` in proof position.** 26 `native_decide` uses remain in `FormalRV/QEC`
  surface-code demos; the audit closures do not depend on them.
- **Scope:** compiler verification is with respect to ideal semantics. Physical noise and fault
  tolerance are out of scope. Logical noise enters only as declared located rates in `L`.
- **Trusted below `.qec`:** the `.qec` to `.sysprog` OCaml checkers and the VMs. The VMs check
  resources, not quantum semantics or routes.
- **Main open gaps:**
  - `E` and `L` are not instantiated at the paper points.
  - No Lean theorem covers `.sysprog` timing.
  - Some `.qec` to `.sysprog` separations are unproved (C5, C6 trip pairs).
  - Classical memory is not yet modelled.
  - CainXu2026 has no VM replay.

## Reproducing the results

The repository holds what reproduces the results: the Lean proofs, the compiler, the VMs, every
paper's program stages, and their machine and execution inputs. Times and memory below are the
ones recorded in the reports. Run all commands from the repository root.

### 0. Tools

| Tool | Version | Install |
|---|---|---|
| Git LFS | any | `git lfs install`, then `git clone https://github.com/yezhuoyang/FormalRV` (the CainXu2026 `.sysprog` stage is in LFS) |
| Lean | 4.29.1, pinned in `lean-toolchain`; Mathlib v4.29.1 | [elan](https://github.com/leanprover/elan) |
| OCaml | 4.14.1 with `dune` and `zarith` | `opam switch create 4.14.1 && eval $(opam env) && opam install dune zarith` |
| Python | 3.12 | `pip install -r ftq_vm/requirements.txt` |

On Linux and macOS, run `ulimit -s unlimited` before the `.qec` to `.sysprog` compiler. It recurses
deeply on large listings; the Windows binaries reserve a 2 GiB stack at link time instead.

### 1. Lean proofs (the semantic results)

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build FormalRV.Targets.All
```

- To build one paper, use `FormalRV.Targets.GidneyEkera2021`, `.Gidney2025`, `.CainXu2026` or
  `.Vanilla` instead.
- A green build checks every theorem in [Semantic correctness](#semantic-correctness-lean).
- The `#verify_clean` gate fails the build if a checked theorem uses an axiom beyond `propext`,
  `Quot.sound` and `Classical.choice`.
- Each `lean` process is capped at 8 GB.

### 2. Compiler and VM

```sh
(cd compiler && dune build && dune test)
dune build --root ftq_vm/ocaml ./resource_vm.exe
B=compiler/_build/default/bin
VM=ftq_vm/ocaml/_build/default/resource_vm.exe
```

### 3. `.prog` to `.qppm` for all three papers

```sh
$B/main.exe progc --check GE2021 Gidney2025 CainXu2026
```

This compiles each authored `.prog` and byte-compares the result with the tracked `.qppm` stage.
It exits non-zero on any difference.

### 4. GidneyEkera2021: 16.304 d, 16,096,437 qubits

Replay the tracked listing on the independent VM (1.2 to 2.3 h, 4.5 GB):

```sh
G=FormalRV/Audit/GidneyEkera2021; I=$G/Resource/Inputs/RuntimeGap
FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 \
  $VM $G/GE2021.sysprog --json --validate-resources --inputs $I/execution.inputs
```

Expected: `RESOURCE_VALIDATED` in `measured-services` mode, runtime 1,408,696,391,683,647 ns
(16.304 d), peak 16,096,437 qubits. The declared span alone takes 5 to 12 min and 2 to 3 GB:

```sh
python $G/Resource/Tools/sysprog_span.py $G/GE2021.sysprog $I/execution.inputs
```

To recompile the listing from the `.qppm`:

```sh
python scripts/program_sources.py join $G/GE2021.qppm ge.qppm
$B/prepare_qec.exe ge.qppm --code surface --distance 27 --requires \
  --opt synth-rotations --opt grid-layers --opt fuse-cx --opt fuse-cz --opt fuse-fanout --opt fuse-ccz \
  --opt fuse-toffoli --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh \
  --opt pipeline-carry --opt autoccz -o ge.qec
SYSC_CLEAN_MEMO=1 $B/qec_sys_staged.exe ge.qec --machine $I/paper_route100.machine \
  --system-spec $I/gadgets.sysspec --maintenance background --point $I/execution.inputs \
  --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips \
  -o ge.sysprog
```

- The `.qec` step takes about 2 s. The `.sysprog` step takes about 16 min and 4 GB, and runs the
  compiler's own checks.
- The sensitivity sweep and the paper-model rerun are in
  [§9 of the gap report](FormalRV/Audit/GidneyEkera2021/Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md).

### 5. CainXu2026: declared span 6.41×10⁷ d

Recompute the span of the tracked listing:

```sh
C=FormalRV/Audit/CainXu2026; F=$C/Resource/System/Full
python FormalRV/Audit/GidneyEkera2021/Resource/Tools/sysprog_span.py $C/CainXu2026.sysprog $F/CainXu2026.paper_point.inputs
```

Expected last line: `program end: 5,541,160,853,073,787,024,000 ns = … = 64133806.170 d`
(see [`runtime_at_paper_point.txt`](FormalRV/Audit/CainXu2026/Resource/System/Full/runtime_at_paper_point.txt)).

To recompile:
- The `.qec` command is in [`Resource/System/Full/README.md`](FormalRV/Audit/CainXu2026/Resource/System/Full/README.md).
- For the listing, run `python scripts/regenerate_paper_listings.py --papers CainXu2026 --out DIR`
  (about 3.5 h; the checker verdicts to expect are in `final_compile_run3.report.txt`).
- A full VM replay needs about 30 GB and has not been run yet.

### 6. Gidney2025

- **Semantic results:** reproduced by step 1 (`FormalRV.Targets.Gidney2025`).
- **Resource figure (57.2 d, 1,324,152 qubits, provisional):** the cold, fused listing on the paper
  machine with `qubits` raised to 1,500,000 and every service limit the paper's, validated by the VM
  with all soundness fixes of 2026-10-06 (`a10cb1c0`). Inputs, stage, VM reports and commands:
  [`Resource/Inputs/Counterfactual_q1500k`](FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1500k/README.md).
  Provisional because its `.qec` comes from the uncommitted `fuse-fanout` pass (Lean proof open); a
  verified recompile will replace it.
- **Earlier figure (63.1 d, 1,329,658 qubits, provisional, superseded):** the counterfactual run in
  [`RUNTIME_ATTRIBUTION.md`](FormalRV/Audit/Gidney2025/Resource/Reports/RUNTIME_ATTRIBUTION.md).
  Its inputs, stages and commands are in
  [`Resource/Inputs/Counterfactual_q3M_cdb`](FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q3M_cdb/README.md).
  The steps there:
  - Check out the compiler at `1816cd96` and compile the installed cold `.qec`. This gives the
    installed listing byte for byte (checked 2026-10-06; 190 min, 1.9 GB).
  - Raise the machine's `classical_data_bandwidth` in a copy of the listing (one line, md5-checked).
  - Run the VM at `9351f04a`. Expect 5,455,734,410,801,514 ns = 63.1 d (about 5 min, 4.3 GB).
- **What a clone cannot regenerate:** the cold `.qec` itself. It came from a `fuse-fanout` pass that is
  not committed and whose Lean proof is open, so it is installed as is.
- **Why provisional:** the VM run predates two VM soundness fixes, and final cold listings will
  replace it.
- **Tracked paper-root stages:** `Gidney2025.qec` and `.sysprog` are the earlier hot-layout listing
  for the paper's 1 M-qubit machine.

### Caveat: same tools, not the same build

The installed GE2021 and CainXu2026 listings were compiled from working trees that were never
committed as such, and the GE2021 VM verdict came from a VM build before the fourth soundness fix.
The committed compiler and VM are later versions, so a fresh run can differ from the recorded
figures. That is why GE2021 is marked *provisional*. The reports record the exact builds used:
- GE2021: [gap report §2](FormalRV/Audit/GidneyEkera2021/Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md).
- CainXu2026: `final_compile_run3.compiler_head.txt` and `final_compile_run3.compiler_dirty.txt`.

## OCaml compiler

[`compiler/`](compiler) is one dune project with one library, `compiler/lib`, and the
executables in `compiler/bin`. Each step has two implementations; the design documents describe
the pass chains and the Lean proofs that match them:

| Step | Executable | OCaml sources | Design |
|---|---|---|---|
| `.prog` to `.qppm` | `main.exe progc`, `prepare_qppm` (fused); `prog_passes` (pass chain) | `progc.ml`, `ppmc.ml`; `passes.ml`, `pass_*.ml` | [`PROG_TO_QPPM_PASSES.md`](docs/design/PROG_TO_QPPM_PASSES.md) |
| `.qppm` to `.qec` | `prepare_qec` | `lower_*.ml` (falls back to `rules1.ml`) | [`QPPM_TO_QEC_PASSES.md`](docs/design/QPPM_TO_QEC_PASSES.md) |
| `.qec` to `.sysprog` | `qec_sys_staged` (staged), `qec_sys` (`rules2.ml`) | `sysc_*.ml` | [`QEC_TO_SYS_PASSES.md`](docs/design/QEC_TO_SYS_PASSES.md) |

Build it with `cd compiler && dune build` (toolchain in [Reproducing the results](#reproducing-the-results);
`compiler/ocamlenv.sh` only puts the author's Windows opam switch on `PATH`).

Command-line options and inputs (machine files, system specs, optional passes) are in
[`compiler/README.md`](compiler/README.md). Disposable output goes to `compiler/_scratch`.

## Resource VMs

[`ftq_vm/`](ftq_vm) replays a `.sysprog` against the machine and resource specs it declares.

```sh
python -m ftq_vm run-sysprog PATH.sysprog --json            # Python text VM (ftq_vm/sysprog.py)
dune build --root ftq_vm/ocaml ./resource_vm.exe            # OCaml symbolic VM (ftq_vm/ocaml/resource_vm.ml)
ftq_vm/ocaml/_build/default/resource_vm.exe PATH.sysprog --json --validate-resources --inputs POINT.inputs
```

Call `resource_vm.exe` directly for paper listings. The `python -m ftq_vm run-symbolic` launcher stops
after 120 s. The VM reads a stage folder or a single joined file. See
[`ftq_vm/TEXT_SYSPROG.md`](ftq_vm/TEXT_SYSPROG.md) and [`ftq_vm/SYMBOLIC_OCAML.md`](ftq_vm/SYMBOLIC_OCAML.md).
A full CainXu2026 replay needs about 30 GB of memory; run one at a time.

## Paper audits

Each paper has a folder under [`FormalRV/Audit`](FormalRV/Audit) holding its authored `.prog`,
the OCaml-generated stages, and `Resource/` and `Semantic/` proof branches
([index](FormalRV/Audit/README.md)).

- [`Gidney2025`](FormalRV/Audit/Gidney2025): [arXiv:2505.15917](https://arxiv.org/abs/2505.15917); `.prog`, `.qppm`, `.qec`, `.sysprog`.
- [`GidneyEkera2021`](FormalRV/Audit/GidneyEkera2021): [arXiv:1905.09749](https://arxiv.org/abs/1905.09749); `GE2021` stages `.prog`, `.qppm`, `.qec`, `.sysprog`, plus the shared source library `GE2021.shared.prog`.
- [`CainXu2026`](FormalRV/Audit/CainXu2026): [arXiv:2603.28627](https://arxiv.org/abs/2603.28627); `.prog`, `.qppm`, `.qec`, `.sysprog`. The `.sysprog` stage (347 MB) is stored in Git LFS.
- [`Vanilla`](FormalRV/Audit/Vanilla): textbook Shor, the reference lane; proofs only, about [`FormalRV/Examples/Shor/Shor.prog`](FormalRV/Examples/Shor/Shor.prog).

Proofs shared across papers are in [`FormalRV/Audit/Semantic/Shared`](FormalRV/Audit/Semantic/Shared).
Run `python scripts/check_audit_layout.py` after changing the audit layout.

## Building

```sh
git lfs install                                      # once, before cloning (CainXu2026 .sysprog)
lake exe cache get                                   # prebuilt Mathlib
LEAN_NUM_THREADS=2 lake build                        # core: FormalRV.lean
LEAN_NUM_THREADS=2 lake build FormalRV.Targets.Gidney2025
LEAN_NUM_THREADS=2 lake build FormalRV.Targets.All   # everything (CI)
```

- The default target `FormalRV` is the core: the language stack, the compiler proofs, Shor,
  Arithmetic and QEC.
- [`FormalRV/Targets`](FormalRV/Targets) holds the other aggregators: `Examples`, `Gidney2025`,
  `GidneyEkera2021`, `CainXu2026`, `Vanilla`, `AuditShared`, and `All`, which imports all of them.
- Memory caps from [`lakefile.toml`](lakefile.toml): each `lean` process runs with `-M 8000`
  and aborts at 8 GB. Lake has no `-j` flag; `LEAN_NUM_THREADS=2` on the `lake` process limits
  the build to two workers. CI uses the same cap.
- Run one `lake build` at a time on a shared `.lake` cache.

Run `python scripts/codemap/codemap.py stats` for current module counts and which of them each
target builds.

## Finding code

The code map indexes every Lean module (namespace, declarations, imports, build membership)
and the OCaml, Python and script sources. Start with [`docs/codemap/README.md`](docs/codemap/README.md).

```sh
python scripts/codemap/codemap.py where "<what you are about to write>"
python scripts/codemap/codemap.py area FormalRV/Compile
python scripts/codemap/codemap.py module FormalRV/QParamQEC/File.lean
python scripts/codemap/codemap.py search "<words>"
```

The same queries are available to agents through the MCP server `formalrv-codemap`,
registered in [`.mcp.json`](.mcp.json). Curated component purposes are in
[`docs/codemap/areas.json`](docs/codemap/areas.json).

Other documentation:
- [`docs/README.md`](docs/README.md): the index.
- [`docs/design`](docs/design): the current design of each pass chain.
- [`docs/maintenance`](docs/maintenance): handoffs and cleanup records.

## Where things go

[`AGENTS.md`](AGENTS.md) has the rules:
- where audit proofs, reports and machine inputs go;
- the program-stage folder format;
- no `#` comments in program files;
- what may sit at the repository root.

Reusable regression examples go in [`FormalRV/Examples`](FormalRV/Examples).

## License

[MIT](LICENSE) © 2026 John ye. Built on [Mathlib](https://github.com/leanprover-community/mathlib4);
the Shor layer ports [SQIR](https://github.com/inQWIRE/SQIR); `FormalRV/Qualtran` bridges
[Qualtran](https://github.com/quantumlib/Qualtran).
