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

## Language stack

| Stage | Language (Lean) | Spec layer | Compiler proofs for the step down |
|---|---|---|---|
| `.prog` (QParam), gate-level source | [`FormalRV/QParam`](FormalRV/QParam) | [`FormalRV/QParamSpec`](FormalRV/QParamSpec) | `.prog` to `.qppm`: [`FormalRV/Descent/Passes`](FormalRV/Descent/Passes) |
| `.qppm` (QParamPPM), Pauli-product measurements | [`FormalRV/QParamPPM`](FormalRV/QParamPPM) | [`FormalRV/QParamSpecPPM`](FormalRV/QParamSpecPPM) | `.qppm` to `.qec`: [`FormalRV/Compile/Passes`](FormalRV/Compile/Passes) |
| `.qec` (QParamQEC), code blocks and lattice surgery | [`FormalRV/QParamQEC`](FormalRV/QParamQEC) | [`FormalRV/QParamSpecQEC`](FormalRV/QParamSpecQEC) | `.qec` to `.sysprog`: [`FormalRV/Compile/SysPasses`](FormalRV/Compile/SysPasses) |
| `.sysprog` (QParamSys), machine schedule | [`FormalRV/QParamSys`](FormalRV/QParamSys) | [`FormalRV/QParamSpecSys`](FormalRV/QParamSpecSys) | resource replay in [`ftq_vm`](ftq_vm) |

The general theory under these layers lives beside them: [`FormalRV/Shor`](FormalRV/Shor)
(order finding, success probability, Ekerå–Håstad), [`FormalRV/Arithmetic`](FormalRV/Arithmetic)
(adders, multipliers, lookup), [`FormalRV/QEC`](FormalRV/QEC) (CSS codes, lattice surgery) and
[`FormalRV/Core`](FormalRV/Core) (gate semantics, symbolic index arithmetic).

A program stage is a folder `NAME.<ext>/` with a header, one file per gadget and its spec,
`main`, and a `sources` build list ([`docs/design/PROGRAM_STAGE_FOLDERS.md`](docs/design/PROGRAM_STAGE_FOLDERS.md)).
Read stages only through the shared readers named in [`AGENTS.md`](AGENTS.md).
Every `.sysprog` instruction and its machine constraints are listed in
[`MachineSpectable.md`](MachineSpectable.md).

## OCaml compiler

[`compiler/`](compiler) is one dune project with one library, `compiler/lib`, and the
executables in `compiler/bin`. Each step has two implementations; the design documents describe
the pass chains and the Lean proofs that match them:

| Step | Executable | OCaml sources | Design |
|---|---|---|---|
| `.prog` to `.qppm` | `main.exe progc`, `prepare_qppm` (fused); `prog_passes` (pass chain) | `progc.ml`, `ppmc.ml`; `passes.ml`, `pass_*.ml` | [`PROG_TO_QPPM_PASSES.md`](docs/design/PROG_TO_QPPM_PASSES.md) |
| `.qppm` to `.qec` | `prepare_qec` | `lower_*.ml` (falls back to `rules1.ml`) | [`QPPM_TO_QEC_PASSES.md`](docs/design/QPPM_TO_QEC_PASSES.md) |
| `.qec` to `.sysprog` | `qec_sys_staged` (staged), `qec_sys` (`rules2.ml`) | `sysc_*.ml` | [`QEC_TO_SYS_PASSES.md`](docs/design/QEC_TO_SYS_PASSES.md) |

Build it with:

```sh
. compiler/ocamlenv.sh          # puts the opam switch on PATH
cd compiler && dune build
```

Command-line options and inputs (machine files, system specs, optional passes) are in
[`compiler/README.md`](compiler/README.md). Disposable output goes to `compiler/_scratch`.

## Resource VMs

[`ftq_vm/`](ftq_vm) replays a `.sysprog` against the machine and resource specs it declares.
It is independent of the compiler and of Lean.

```sh
python -m ftq_vm run-sysprog PATH.sysprog --json    # Python text VM (ftq_vm/sysprog.py)
python -m ftq_vm run-symbolic PATH.sysprog --json   # OCaml symbolic VM (ftq_vm/ocaml/resource_vm.ml)
```

See [`ftq_vm/TEXT_SYSPROG.md`](ftq_vm/TEXT_SYSPROG.md) and
[`ftq_vm/SYMBOLIC_OCAML.md`](ftq_vm/SYMBOLIC_OCAML.md). A full CainXu2026 replay needs about
30 GB of memory; run one at a time.

## Paper audits

Each paper has a folder under [`FormalRV/Audit`](FormalRV/Audit) holding its authored `.prog`,
the OCaml-generated stages, and `Resource/` and `Semantic/` proof branches
([index](FormalRV/Audit/README.md)).

- [`Gidney2025`](FormalRV/Audit/Gidney2025): [arXiv:2505.15917](https://arxiv.org/abs/2505.15917); `.prog`, `.qppm`, `.qec`, `.sysprog`.
- [`GidneyEkera2021`](FormalRV/Audit/GidneyEkera2021): [arXiv:1905.09749](https://arxiv.org/abs/1905.09749); `GE2021` stages `.prog`, `.qppm`, `.qec`, `.sysprog`, plus the shared source library `GE2021.shared.prog`.
- [`CainXu2026`](FormalRV/Audit/CainXu2026): [arXiv:2603.28627](https://arxiv.org/abs/2603.28627); `.prog`, `.qppm`, `.qec`, and a kernel `.qppm`/`.qec`/`.sysprog`.
- [`Vanilla`](FormalRV/Audit/Vanilla): textbook Shor, the reference lane; proofs only, about [`FormalRV/Examples/Shor/Shor.prog`](FormalRV/Examples/Shor/Shor.prog).
- [`Babbush2026`](FormalRV/Audit/Babbush2026), [`Peng2022`](FormalRV/Audit/Peng2022), [`Pinnacle`](FormalRV/Audit/Pinnacle), [`Xu2024`](FormalRV/Audit/Xu2024): index pages and earlier reports; no program stages.

Proofs shared across papers are in [`FormalRV/Audit/Semantic/Shared`](FormalRV/Audit/Semantic/Shared).
Run `python scripts/check_audit_layout.py` after changing the audit layout.

## Building

```sh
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

Other documentation: [`docs/README.md`](docs/README.md) (index), [`docs/design`](docs/design)
(current design of each pass chain), [`docs/maintenance`](docs/maintenance) (handoffs and
cleanup records), [`archive/README.md`](archive/README.md) (retired lanes, not built).

## Where things go

[`AGENTS.md`](AGENTS.md) has the rules: where audit proofs, reports and machine inputs go,
the program-stage folder format, no `#` comments in program files, and what may sit at the
repository root. Reusable regression examples go in [`FormalRV/Examples`](FormalRV/Examples).

## License

[MIT](LICENSE) © 2026 John ye. Built on [Mathlib](https://github.com/leanprover-community/mathlib4);
the Shor layer ports [SQIR](https://github.com/inQWIRE/SQIR); `FormalRV/Qualtran` bridges
[Qualtran](https://github.com/quantumlib/Qualtran).
