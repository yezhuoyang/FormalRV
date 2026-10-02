# Gidney2025: handoff for compiling `.prog` → `.qppm` → `.qec` → `.sysprog` (2026-10-01)

This record is for the session that compiles the Gidney2025 audit through the lower layers. It
states where the audit stands, which existing compilers, languages and proofs to reuse (GE2021 is
the worked example), and what is known to be missing.

## 1. Where Gidney2025 stands

- **Source layer: done.** See [GIDNEY2025_CLOSURE_2026-09-30](GIDNEY2025_CLOSURE_2026-09-30.md).
  - Every spec row of `FormalRV/Audit/Gidney2025/Gidney2025.prog` is proved from the parsed
    callee rows, with standard axioms.
  - The top row `Semantic/Composition/TopRow4`; `top_outcomes_of_gap` gives `Pr ≥ 1/8` under
    `Assumption2Gap`, the paper's Assumption 2, kept as an explicit hypothesis.
  - Non-vacuity: `TopNonvacuous.top_premises_satisfiable`.
  - The shared whole-tree build of 2026-10-01 09:21 built every module of the lane.
- **`.qppm` layer: generated, partly verified.**
  - `Gidney2025.qppm` (53 gadgets) was regenerated from the installed `.prog` on 2026-09-30 by
    `compiler/_scratch/gidney-regen-20260928/regen.sh`. It carries:
    - a `noise` block (`pL` for measurements and `|Y+>` preparations, `pT` for `|T>`/`|CCZ>`, `N_L`,
      `N_T`, a count function per gadget);
    - `within ||Tr_anc(.)||_1 <= …` on `spec gGradientPrep` and `spec program`, where the program
      bound is the synthesis error plus `((1+pL)^(N_L)*(1+pT)^(N_T)-1)`, with
      `outcomes Pr[…] ≥ 1/8 - …`.
  - Proved: `Semantic/Compilation/ArtifactIsTheCompilation` (the file is the pass-chain output,
    `qppm_kernel_rfl`, 53 gadgets) and `ArtifactMeansSource.artifact_means_source` (an `OCapsule`
    against the source channel, per-point `admitLB` hypothesis). Both built 2026-10-01.
  - Missing, compared with GE2021: `ArtifactMeetsSpec`, `ArtifactMeetsSpecCT`, `Admission/*`,
    `EndToEnd`, `PrintedSpec` (`artifact_meets_printed_spec`, `noise_tables`, `noise_program`),
    and `Validation/PaperPointRequires`. Nothing yet connects `TopRow4` to the artifact.
- **`.qec` layer: nothing current in the audit folder.**
  - HEAD still tracks a `Gidney2025.qec`/`.sysprog` from 2026-09-05 (`Surface [[9,1,3]]`); both
    are deleted in the working tree and marked `REMOVED_NONFAITHFUL_SURROGATE` in
    `FormalRV/Audit/Resource/PaperInputs/profiles.json`.
  - Scratch only: `compiler/_scratch/stage-design/baseline2/audit/FormalRV_Audit_Gidney2025_70_Gidney2025.qec`
    (d=3, 09-29). The verified chain validates Gidney2025 end to end by evaluation
    (`docs/design/QPPM_TO_QEC_PASSES.md` §8, scoping fix). The kernel chain
    (`compiler/_scratch/stage-design/lean/src/FormalRV/Examples/CompilerExport/KernelChecked/Gidney2025`)
    passed 126 of 133 parts; gadgets 51 and 52 (358k- and 400k-character call nodes) exceeded
    38 GB and wait on a faster normaliser (§7.2).
  - Older d=25 attempts with `prepare_qec` refused on record aliasing, loop-carried overwrite and
    nested export (`FormalRV/Audit/Resource/Reports/THREE_PAPER_COMPILATION_CONTINUATION.md`).
    These predate the verified chain and the source-register work; re-check before trusting them.
- **`.sysprog` layer: nothing.** Component inputs only:
  `FormalRV/Audit/Resource/PaperInputs/components/Gidney2025Surface25{,Fast}/` (d=25 hot patches;
  `one.machine` says it "does not instantiate the cold yoked memory or a magic factory").

## 2. The GE2021 path to repeat

The paths are under `FormalRV/Audit/GidneyEkera2021/` unless stated otherwise.

| Layer | Tool | Proof |
|---|---|---|
| `.prog`→`.qppm` | `main.exe progc [--check] [--write]`; `prepare_qppm`; check `scripts/check_paper_generation.py` | `Semantic/Compilation/`: `ArtifactIsTheCompilation`, `ArtifactMeetsSpec(CT)`, `Admission/*` (`main_admitted`), `EndToEnd.artifact_meets_spec_e2e`, `PrintedSpec.artifact_meets_printed_spec`, `Validation/PaperPointRequires` |
| `.qppm`→`.qec` | `prepare_qec SRC --code surface --distance D [--requires] [--opt …]`; production = the verified chain (`compiler/lib/qec_lowering.ml`) unless `--r1`, `--layout` or an R1-only pass | Generic: `FormalRV/Compile/Passes` (`compile_sound*`, `Certify.compile_sound_certified`, `ValidateRenamed`, kernel chains). No GE2021-specific module |
| `.qec`→`.sysprog` | staged `qec_sys_staged QEC --machine M --system-spec S -o OUT --maintenance background --opt …` (R2 `qec_sys` is comparison only: it leaves 2q gates unrouted) | OCaml checkers C2/C4/C6 per program; Lean `FormalRV/Compile/SysPasses` (rulebooks, no end-to-end theorem); VM `ftq_vm/ocaml` `resource_vm` |

- GE2021 headline recipe (`Resource/Reports/RUNTIME_GAP_ATTRIBUTION_2026_09_29.md`): `prepare_qec
  --code surface --distance 27 --requires --opt synth-rotations --opt grid-layers --opt fuse-cx
  --opt fuse-cz --opt fuse-fanout --opt fuse-ccz --opt fuse-toffoli --opt dead-port-read --opt
  fuse-cx-pair --opt reset-read --opt fuse-hcxh --opt pipeline-carry --opt autoccz`, then
  `qec_sys_staged … --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items`.
  Machine `Resource/Inputs/RuntimeGap/paper_route100.machine`; system spec from
  `Resource/Tools/make_staged_inputs.py`; bound by `Resource/Tools/sysprog_span.py`. Result 23.94 d,
  an admissible bound (C2/C4/C6); the VM does not admit the whole listing.
- That run used a scratch one-zone source (`compiler/_scratch/onezone_parity/out`), not the
  checked-in `.qppm`; no GE2021 `.sysprog` is checked in.
- Verified versus unverified optional passes: `docs/design/QPPM_TO_QEC_PASSES.md` §8.5 and
  `compiler/lib/optional_passes.ml`. Verified (Lean simulation lemma): fuse-toffoli, fuse-ccz,
  fuse-hcxh, fuse-cx-pair, fuse-cx/cz, fuse-h, dead-port-read. R1-only and unverified: ccz-twist,
  autoccz, batch, parallel-toffoli, reset-read, fuse-fanout, pipeline-carry; grid-layers and the
  synth-rotations pass itself are unverified (its words are certified). The staged sys options have
  no Lean lemmas; the C2/C4/C6 checkers guard each output.
- Faithfulness bookkeeping: `Resource/Reports/FAITHFULNESS_LEDGER.md` (F/A/G per assumption).

## 3. Approximation and logical error at `.qppm`

- **Approximation (synthesis):** `synthEps` per depth, `ctDepthEps` (`FormalRV/Descent/Passes/CliffordTDepth.lean`,
  `CliffordTEndpoint.lean`), printed as `within ||Tr_anc(.)||_1 <= E`; numbers by
  `scripts/cliffordt/`. Gidney2025 adds the paper's own approximations, which are SOURCE-level and
  already in the proved rows (truncated residues, `P_deviant`, Assumption 2) — do not double count.
- **Logical error:** the `.qppm` `noise` block and `NoisyPrinted.noisy_counts_printed` give the
  sound but vacuous `(1+pL)^N_L(1+pT)^N_T − 1`. The non-vacuous bound is `LocationNoise.success_close`
  (`docs/design/LOGICAL_NOISE_LOCATIONS.md`): `Pr ≥ exact − E − L`, `L = Σ V_k ε_k + Σ M_r q_r +
  Σ Q_s μ_s` with counts from the VM schedule and rates as stated hypotheses with break-even
  values. Reports quote the location bound.

## 4. What the paper does at the QEC layer (`Library/2505.15917/source/main.tex`)

- Hot storage: d=25 surface patches, 1352 qubits each (l.1161–1162).
- Cold storage: surface codes yoked by a 2D parity-check code, 430 qubits per logical (l.1135–1149,
  1163); loop-1 streaming between cold and hot storage is left as future work (l.1176–1180).
- Magic states: cultivation to 1e-7, then 8T→CCZ, < 1e-12 per CCZ, 150 rounds each (l.1185–1190).
- Assumptions: 0.1% gate error, 1 µs cycle, 10 µs reaction time (l.91, 1223) — the reaction time is
  a gap to derive, never an input (standing rule).
- Claims: 897,864 qubits, 12.07 h per shot, 4.96 days expected (l.1168–1174, 1215–1220); error
  budget 1e-15 per logical-qubit round over 6.9e13 rounds (l.1158–1159).

**Support in the repo:** none for yoked codes or code switching.
- `.qec` codes: one `codes:` block per file (surface, steane, lp*, fivequbit); `--layout`
  assigns code families to wire ranges but is R1-only, excluded from the Lean chain, and makes no
  fault-tolerance claim (`docs/design/MULTICODE_LAYOUT.md`).
- Gap audit: `docs/design/QEC_STORAGE_SURGERY_CAPABILITIES.md` (yoke phases unimplemented).
- Cultivation: only a factory timing model (`FormalRV/QEC/Kernel/Timing.lean`
  `cultivationStyleBank`) and `.machine` `spec factory*` blocks.

## 5. Known defects to check first

- GE2021's checked-in `.qec` prints `ppmrot(-pi/2^i + m*qecParam69 - u + 2)` where the `.qppm` has
  `-pi/2^(i+m·wExp-u+2)` (lines 3922–3924): a printer precedence defect or a reader convention.
- `Gidney2025/Semantic/Compilation/ArtifactIsTheCompilation.lean` l.52 docstring names
  `GE2021.qppm` (copy slip).
- Uncommitted shared work: the staged sys compiler OCaml, the one-zone switch, the verified
  `.qppm`→`.qec` chain modules and this lane's Lean are in the working tree, not in git.
