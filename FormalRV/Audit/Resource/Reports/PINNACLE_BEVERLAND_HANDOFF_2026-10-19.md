# Pinnacle and Beverland2022 handoff — 19 October 2026

## Continuation update (20 October 2026, night)

**Pinnacle: 37.5% (3/8). Beverland2022: 37.5% (3/8). Change: 0 points each.**

**Beverland.** The independent VM now gets through most of the whole listing at the assumed point
but has no verdict. `df349e7f` (resource VM, gated: suite, corpus, vm-random, GE2021, Gidney 2025,
large examples) makes residue-class quotients exact, hulls and counts per class, cuts a first-trip
`case`, keeps table-sum steps as declared steps, cuts multi-index tables and closed-form-less sums
exactly, and reuses multiplication summaries across exponent steps. The System listing was rerun
with `--opt derive-contracts,min-arms` (scratch `BeverlandMinArmsSystem.sysprog`, SHA256
`ef8eb451...`): the default schedule bounded each `hadamards` window by its larger arm, a start
time that moved with the exponent index. On it the VM passes coset preparation, the adder chains
and the first multiplications, and walks the readout's semiclassical rotations exactly; the
307-trip exponent loop of `bvRecycled` is cut to exact single trips and grows about 1.1 GB per
minute (14.5 GB half way). It was stopped for machine memory (another session held 23 GB).
Command (scratch receipts `BeverlandVMFinal.*`): `vm_classq10/resource_vm.exe
BeverlandMinArmsSystem.sysprog --json --validate-resources --inputs BeverlandVM.inputs --machine
Inputs/Assumed/assumed_ns_e4.machine` with `FORMALRV_VM_STRUCTURE_LIMIT=60000000
FORMALRV_VM_CACHE_LIMIT=256`. Next: run it with 32 GB free, or cut what each exact trip keeps (a
live-heap profile, `FORMALRV_VM_MEMPROF_LIVE=1` with `FORMALRV_VM_TIME_LIMIT`, names it).

**Pinnacle.** `38b17f2f` memoizes the admission's family-bound proofs: byte-identical QEC (sha1
`ba88aafc`), admit families 17,416 s to 3,685 s. The System stage on the banked QEC with
`Inputs/Assumed` has not been run (the 54 MB QEC needs more memory than was free).


## Continuation update (19 October 2026, evening)

**Pinnacle: 37.5% (3/8). Beverland2022: 37.5% (3/8). Change: 0 points each.**
Supersedes the afternoon frontier. User decisions of 19 October 2026: missing
paper inputs are **chosen by us and reported as gaps** (never asked of authors);
the System language gets a **negated record guard**. Commits since `ce2af038`:

| Commit | Change |
|---|---|
| `cbe4f3fe`, `10aa153a` | `Nat_inequality`: exact remainders, constant-factor products, a cased-monus retry; every Pinnacle program-body operand resolves. |
| `9aa24150`, `952fed24`, `75bdbd79` | Beverland `Inputs/Assumed`: chosen `cm`, `nA`, `ehL`, register bases, ten machine services, `decoder_window_rounds = 10`, a factory contract; labelled chosen. |
| `bce51196` | `.sysprog` negated guard `when ¬c[..]:` (Sysc_ir/Sys_ast `GuardNot`, staged lowering, VM, tests; Lean semantics not written). |
| `53c4092a` | Profile stages after gadget allocation in `Lower_passes`. |
| `7e50499a` | Layout merges count blocks by allocation scope before relocation (a loop's fresh block at local index 0 was counted as the enclosing block 0). |
| `b4a71daf` | `Sysc_lin`: opaque normal-form atoms keyed by structure (C2 compared equal record cells under different ids). |
| `989c98f7` | P4 lifetimes/routes, `Sysc_alloc.self_calls` and the legacy outline walk negated guards. |

Each fix has a regression that fails without it. Compiler `@test/runtest`
fails only `pass_state_reset`, `recursive_record_context` and `stream_z`, as at
`1d1eaf31`. Opaque keys and merge counting change other papers' outputs where
they apply; those artifacts were not regenerated.

**Beverland.** QEC regenerated after `7e50499a` (`BeverlandEmitScopes13`,
3,707 s, 4.54 GB, SHA256 `a5ddc9b9...`). The System stage at the assumed point
(`qec_sys_staged --opt derive-contracts --point Assumed.inputs --machine
assumed_ns_e4.machine`) now passes C2 for the whole program (1,254 merges, 0
unverified, 8 side conditions) and C4; run 7 then reached its 7-GB cap.
`BeverlandAssumedSystem8` (16-GB cap, `SYSC_PROFILE=1`) was running. About
three quarters of each run's wall time is the Lean normaliser child
(`nexpr_canon`). Milestone 4 (PSSPC packing, fast-block region, k=2
preparation/readout) stays open, so a System listing at the assumed point does
not by itself close milestones 5-7.

**Pinnacle.** The `10aa153a` production retry reached the 4-h cap after
allocating every gadget; ~7,200 CPU s followed with no profile line.
`PinnacleProfiledBanked254` (driver at `989c98f7`, 6-h / 6.5-GB caps) was
running to name that phase.

## Continuation update (19 October 2026, afternoon)

**Pinnacle: 37.5% (3/8). Beverland2022: 37.5% (3/8). Change: 0 points each.**
The sections after this one describe the morning checkpoint; this section
supersedes their frontier statements. Commits on this branch since `1d1eaf31`:

| Commit | Change (all tested; details in the paper Validation reports) |
|---|---|
| `c76aaa91` | `Split_residues.subst_body` falls back to the existing whole-language `Stream_z.subst_g` only when `Gexpr.subst_idx` refuses a conditional (Beverland `IfLt` refusal). |
| `61c4f23c` | `Site_facts`: caller-loop ranges `p + 1 <= H` for formals that scale a wire; inference continues while a round changes the table. |
| `827e9914` | `Data_footprint.bounded_part` (proposal-only subset of an unknown footprint); `Site_facts` proposes from it; up to six extra rounds. |
| `b55ce66d` | `Site_facts`: also formals a gadget only passes on (`pnReverseRound.j`). |
| `8d261cd8` | Entry-contract specialization drops and reports a conjunct that overflows native integers (`N < 2^bits`): **user decision of 19 October 2026**. |
| `ce2af038` | `Nat_inequality.le` finite check reads a trip fact `v + c <= hi` as `v <= hi - c` (Pinnacle release operand). |

**Beverland.** With the public slice `--specialize bits=2048 --specialize wExp=5
--specialize wMul=5` (from `PublicKnown.inputs`), `BeverlandEmitTwoQubit13`
emits a full-program QEC on the two-qubit data family: exit 0, 4,413.78 s,
peak 4.56 GB (a 12-GiB cap; the earlier 4-GiB run stopped at the cap during
emission), 35,084,557 bytes, SHA256 `2507f1ab...`, built-in parser readback
passed. It stays in scratch, not installed. Gaps: 144 layout obligations, nine
quantified table clauses not carried, `N < 2^bits` not carried. Next: System
generation needs the nine missing machine services (no substitutes), and
milestone 4 still needs PSSPC packing, the fast-block region/schedule and k=2
preparation/readout. Compile time is dominated by eight `gMultiplyAddRwLoaded`
copies resolved separately (238-389 CPU s each, identical allocation).

**Pinnacle.** `PinnacleReverseRangeBanked254` (`b55ce66d`) passes both
`cxCascade` boundaries and stops at `pnTailPhase -> powerProductRelease__k_v4...`
(`pnB + v + 2^(3-u)`), which `ce2af038` repairs in the focused
`--pinnacle-selector` reproduction. The production retry
`PinnacleTripBoundBanked254` from `ce2af038` (driver `ea76cf52...`, caps
14,400 s / 6 GiB) was running at this checkpoint. Inference cost rose from 744
to 2,866 CPU s with these changes; watch the cap.

**Receipts and tools.** All receipts are in
`compiler/_scratch/audit-continuation-20261017/` (`*.run.json`, `.stdout.log`,
`.trace.log`); the session's receipt runner records `HEAD` at launch from these
runs on (earlier receipts note where `launch_head` was read at exit). Private
builds: `_build_audit_beverland_20261019b`, `_build_audit_beverland_20261019c`,
`_build_audit_pinnacle_20261019`. `stream_z` fails on unchanged `HEAD`
("the straddling call was lowered without the pass"); it is not caused by these
changes. These inference changes affect every layout compile; other papers'
artifacts were not regenerated.

## Current state (morning checkpoint)

**Pinnacle: 37.5% (3/8). Beverland2022: 37.5% (3/8). Change: 0 points each.**
These are fixed delivery milestones, not effort, confidence or time remaining.
The first three cover authored sources and diagnostic compiler stages. Neither
paper has a paper-faithful admitted full System listing or resource-VM verdict.
Component tests, single-family diagnostics and equation replay do not close one.

The user requested consolidation for a fresh agent. All production compilers
and supervisors are closed; no run remains to be watched. No new syntax was
introduced. No Lean work was performed in the latest continuations.

## Workspace and source of truth

- Worktree: `C:/Users/yezhu/.codex/worktrees/audit-logical-checkpoint/FormalRV`.
- Branch: `codex/audit-logical-checkpoint`.
- Remote: `https://github.com/yezhuoyang/FormalRV`.
- Last implementation: pushed `3ced7fb94392794df74de98dc6304dc1db1923d7`,
  `Preserve negated record guards in address specialization`. The commit
  containing this handoff adds documentation, not compiler behavior.
- The main checkout `C:/Users/yezhu/Documents/FormalRV` has unrelated work.
  Do not implement or stage there. Only this session's ownership row was changed.
- Manuscript: `C:/Users/yezhu/Documents/ResourceVC`, clean at pushed `d7c3ecf`
  on `main`. `appendix_details.tex` contains the representative literature/layer
  table: 26 studies (11 Oratomic-corpus entries plus 15 others), not 26 audits
  and not an exhaustive literature claim. Do not redo it without new evidence.

Read the current [Pinnacle validation](../../Pinnacle/Resource/Reports/Validation.md),
[Beverland validation](../../Beverland2022/Resource/Reports/Validation.md),
[PSSPC guide](../../Beverland2022/Resource/Inputs/PSSPC/README.md), and
[Pinnacle System plan](../../Pinnacle/Resource/System/README.md).
Older evidence in those files is explicitly separate from the current frontier.

## User requirements and operating rules

- Prioritize full-stack results and language adequacy. Reuse existing OCaml
  compiler, VM, analyses and tests. Avoid extended semantic proofs and repeated
  checks without a new concern.
- No new syntax without user approval. Public evidence only; missing inputs
  stay explicit. No toy workload, substitute code family, guessed machine
  service or hand-edited generated program stage under a paper name.
- Every progress report includes percentage, completed milestones, change and
  next open milestone. Each completed milestone earns 12.5%; partial earns zero.
- Commit/push explicit paths for continuation from another computer. Preserve
  other sessions' work; never stage the entire shared tree.
- Read `AGENTS.md` and `docs/codemap/README.md`; query the map before new files,
  claim paths before edits, and coordinate with existing owners. The outgoing
  session releases its claims with this handoff; other owners remain in force.
- Read program folders only with `Artifact_io.read_file`,
  `FormalRV.ProgramSource.readText`, or
  `scripts.program_sources.read_program/read_program_bytes`.
- New judging/evaluation code must be OCaml. Follow required duplication checks
  for definition changes. Broad Lean builds are unnecessary for these fixes.
- Scratch/private builds remain local and ignored. A previous automatic
  approval review rejected their cleanup; do not retry that deletion. Retain
  evidence, and inspect hashes before reusing any old executable.

## Installed changes to reuse

- The logical implementations and earlier proof checkpoint are already committed.
- `Code.two_qubit_surface` constructs the actual six-boundary 2d-by-d, k=2 patch.
  At d=13 it has 338 data qubits and 336 independent checks. Existing algebra,
  logical/boundary and catalog tests pass. This is not a distance proof or a
  fast-block schedule. Private ancillas remain ordinary surface-13. Inputs are
  `TwoQubitSurface13.codes` and `.layout` in the PSSPC directory.
- `ebba0820`: Site_facts uses known transitive footprints for call-only helper
  candidates and existing contradiction proofs at literal empty call sites.
  Every reachable call is checked; unknown footprints provide no facts.
  Existing tests and the actual Beverland helper diagnostic pass. This resolves
  the earlier `geFoldOne -> relocAdder` refusal.
- `3ced7fb9`: user-approved six-traversal CondNot repair in
  `compiler/lib/qppm_passes/split_residues.ml`, one branch in existing
  `compiler/test/qppm_oracle.ml`, and tests in existing `test/split_residues.ml`.
  Polarity, scope, order, budgets and syntax are preserved. Independent applied
  diff review passed. Test build: 7.4527738 s. Existing split-residue and
  specialization suites: PASS in 0.5926537 s and 0.4968852 s. All ten duplication
  categories pass. This precise approval is fulfilled; do not ask again for
  the installed patch or treat it as authorization for unrelated changes.

## Pinnacle frontier

Last run: `PinnacleFiniteBanked254`, source
`93d4b5b725109ec1a242f45b28aac514a5491ae4`, frozen executable SHA256
`c50d97b30a364e61450ec1d97844a29e471dbf56e89e9d6642c9a76278c15009`.
The current source contains later Beverland changes absent from that binary.

```text
compiler/_build_audit_fullstack_20261018/default/bin/prepare_qec.exe FormalRV/Audit/Pinnacle/Pinnacle.qppm --closed-program --code PinnacleGB254 --distance 16 --codes-from FormalRV/Audit/Pinnacle/Resource/Inputs/PinnacleCodes.codes --layout FormalRV/Audit/Pinnacle/Resource/Inputs/PinnacleGB254.layout --specialize w1=7 --requires --entry-contract --opt synth-rotations --opt clone-by-value --opt merge-windows -o compiler/_scratch/audit-continuation-20261017/PinnacleFiniteBanked254.qec
```

Natural exit 1 after **4,231.1891729 wall seconds**, 4,167.1875 sampled CPU;
peak private memory 2,476,941,312 bytes. Neither 10,800-second nor 4-GiB cap was
reached. No QEC/System/VM artifact. All three Jones rounds retained 6/6 required
Processing bounds. Complete selection took 1,795.984 CPU seconds; its retry
reused selection (0 CPU seconds, 36 allocated words). Phase return is not admission.

Final refusal follows `program -> qecEntryContract0 -> pnAllPrimes -> pnPrimeStep
-> pnResidueForward -> pnForwardStep -> cxCascade__tBase_e7f9684`: no single
code family established for `cBase + qecSpecial155`. The previous `pnLoop1`
selected-address refusal is no longer the first reported failure.

Read-only diagnosis: actual cascade inputs are `cBase=pnR+k*w3`,
`n=min(w3,ell-k*w3)`, `tBase=pnB+ell+1`. Actual caller loops provide
`j in [2,W3a)`, `k in [0,W3b)`, `W3a=W3b=(ell+w3-1)//w3`, but
`pnForwardStep` itself only requires `pnTop<=dim`. Site_facts records zero
wrapper facts and two cascade-clone facts (identities not logged). Candidate
discovery misses scalar ranges under multiplication. For unrestricted k, an
unconditional endpoint bound can fail even when n=0; this is not evidence of
an executed source overrun.

Next narrow route, not yet run for this failure:
`multicode_layout.exe --pinnacle-footprint SOURCE CODES LAYOUT cxCascade__tBase_e7f9684`.
Investigate propagation of actual wrapper scalar ranges using existing
every-call/trip proofs before repeating the long compilation. Do not invent
wrapper assumptions or label the static diagnosis a tested repair.

Architecture remains open: complete PBC/frame elimination, bank admission,
shared-engine production/delivery, maintained memory, two-slot protocols,
concrete optimizer/input tables and machine/factory/error contracts.

## Beverland2022 frontier

Last run: `BeverlandNegativeGuardsTwoQubit13`, source `3ced7fb9`; separate
production build PASS in 6.0101843 s. Executable SHA256:
`ffd9c2937eddc3449e8314d586588135a5adabf69e5e6e8025d05c01bb919682`.

```text
compiler/_build_audit_beverland_20261019/default/bin/prepare_qec.exe FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/Beverland2022.qppm --closed-program --specialize bits=2048 --code surface --distance 13 --codes-from FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/TwoQubitSurface13.codes --layout FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/TwoQubitSurface13.layout --requires --entry-contract --opt reset-read --opt fuse-hcxh --opt fuse-cx --opt fuse-cz --opt fuse-h --opt clone-by-value -o compiler/_scratch/audit-continuation-20261017/BeverlandNegativeGuardsTwoQubit13.qec
```

Natural exit 1 after **3.7100354 wall seconds**, 2.0 sampled CPU; peak private
memory 61,448,192 bytes. No QEC/System/VM; neither 300-second nor 4-GiB cap reached.
The CondNot crash is gone. New refusal before inference, after bits specialization
and propagation through 16 interfaces:
`Gexpr.Refused("a conditional (IfLt) has no index image and must not reach the index language")`.

Static review identifies a concrete matching path:
`Split_residues.apply -> loop substitution -> subst_body -> Gexpr.subst_idx`.
`Gexpr.subst_idx` explicitly refuses IfLt. The actual `bvRecycled` source contains
conditional widths such as `min(5,nA+ehL-5m)`. The first executed stack is NOT
confirmed because the receipt lacks a backtrace. A separate latent issue is Eq
clone naming via index-only `Gexpr.pp`; its missing IfLt arm would cause a
different exception. Do not confuse that with the observed Refused.

Next: capture the exact stack using existing runtime diagnostics (verify that
the caught exception actually exposes the backtrace), then coordinate a narrow
general-expression substitution/printing repair. Existing `Prog.subst_e` and
`Prog.pretty` support IfLt, but any reuse must preserve TableMax and binder
behavior. No repair is implemented or approved for this new boundary.

Public contracts and `PublicKnown.inputs` fix bits=2048, g=7, wExp=5, wMul=5.
Existing scalar specialization may use these values without guessing. Source
equalities also fix W=2048, gSep=2048, tSize=1024. No safe option was found that
removes symbolic nA/ehL-dependent conditions. These parameters and cm remain
missing, as do tables. Preserve default copy/unroll budgets: 256 copies,
2,048 total unrolled trips, maximum 16 for a short literal loop.

Other gaps: 73 quarter sites; planar fast-block measurement-ancilla region and
extraction schedule; k=2 prep/readout preserving the spectator logical qubit.
Existing System gates can express candidate circuits, but providers/lowering
lack needed combined-parent transitions. A pure-Z seam from Litinski Figure 40a
is a derived, unexecuted candidate, not a validated physical protocol.

After faithful QEC, reuse `qec_sys_staged.exe` with the paper machine and
`--opt derive-contracts --point PublicKnown.inputs`. Current machine inputs
omit decoder_latency_ns, route_latency_ns, reset_ns, pauli_frame_update_ns,
decoders, max_parallel_gates, classical_data_bandwidth, qubit_routing_bandwidth,
ancilla_bandwidth. No default/fixture substitutes. Machine-free Sysc_admit is
structural admission, not System scheduling or a VM result.

## Unapplied proposals and approval boundaries

Local `compiler/_scratch/audit-continuation-20261017/` retains:

- `BeverlandAssembly.pending.patch`: assembly profiling/memo reuse; shared
  progc.ml coordination pending. Previous expanded-source run hit a one-hour
  cap after transformation, before assembly completed.
- `PinnacleGraphPair.pending.patch` and `PinnacleTwoSlotSelection.pending.patch`:
  two-slot backend/selection proposals, unapplied/unbuilt/untested. Concrete
  plans/hashes are in the Pinnacle System README. Coordination pending;
  preserve the newer two-qubit code constructor when reconciling.
- `BeverlandNegativeGuards.pending.patch`: historical preparation of installed
  3ced7fb9. Do not apply it twice.

Scratch patches/receipts are local-only, not guaranteed on another computer.
Tracked plans and validation reports are the portable record. Earlier approvals
covered narrow division, loop-bound, empty-arm allocator and earlier coordinated
Pinnacle changes; they are not blanket approval for new shared-file changes.

## Toolchain and evidence

Use default opam under `C:/Users/yezhu/AppData/Local/opam`; set OPAMROOT to that
path and OPAM_SWITCH_PREFIX to its `default` directory. Prepend `default/bin`
and `.cygwin/root/bin` to PATH. Use existing dune targets with bounded jobs:

```text
opam exec --switch=default -- dune build --root compiler --build-dir _build_audit_beverland_20261019 -j 2 bin/prepare_qec.exe
```

Receipts use `FORMALRV_PROFILE=1 FORMALRV_SITE_FACTS_LOG=1`; Pinnacle also uses
`FORMALRV_SITE_FACTS_TRACE=jonesFourT`. Some work was concurrent; timings are
diagnostic. The authored joined QPPM bytes remain unchanged:

| Stage | Bytes | SHA256 |
|---|---:|---|
| Pinnacle/Pinnacle.qppm | 3,799,911 | ae2a8cace3dafcbd8ee5ac50830cb2406b49a14686ad2f38b50ced36dd935a55 |
| Beverland2022/Resource/Inputs/PSSPC/Beverland2022.qppm | 1,769,793 | 7062527a576675ee5da3947117078c64052e74a6d332a6ce4ee22a57164667e6 |

Start at the two concrete compiler boundaries and advance actual programs toward
QEC admission, System generation and VM validation. Do not redo old proofs or
the literature table, and do not claim full-stack completion from a component.
