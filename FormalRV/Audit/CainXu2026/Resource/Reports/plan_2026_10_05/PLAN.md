# CainXu2026: implementation plan for S1–S5 and the small machines / ECC (3a/3b)

Date: 2026-10-05 (Mon). Status: plan only; nothing built. Inputs: the reviewed designs in this folder
(`S1_*`, `S2_*`, `S3_*`, `S4_*`, `S5_*`, `small_machines_*`, `ecc_*`, each with its `_review.md`),
`owner45_views_notes.md`, the gap report `CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md` §4–§5, and
`docs/codemap/owners.json`. Ladder figures come from `plan_ladder.py` in this folder. They are a MODEL on the
report's COMPILED unit costs and are reported as ranges.

## 0. Headline

- **Order.** Start S2 (a `.prog` edit plus Lean re-proof, CainXu lane) and S4 (`fan-ladders`, formalrv-45) at the
  same time. Then S1 phase 1, then S3, both formalrv-45. Then S1 phase 2 if the owner approves it, then S5. Small
  machines (3a) run in parallel in formalrv-0e's lane. ECC (3b) is docs now and components after 3a.
- **Most important finding for the owner.** The reviewed designs reach about **0.6–0.7 M days** without any
  language or VM change. The report's 4.7×10⁴–9.8×10⁴ d assumed the lookup's fan-out becomes one fused operation
  per address. That needs **S1 phase 2**, a new `.sysprog` masked block-product op, which is a language and VM
  change. Without it the lookup stays about 70 % of the program after S1–S4, and S5 cannot help it. Phase 2 is the
  approval that decides whether the 10⁵-day band is reachable.
- **Single-pen bottleneck.** S1, S3, S4 and the staged half of S5 are all in `compiler/lib/qec_to_sys/sysc*.ml`,
  where formalrv-45 holds the pen (`owner45_views_notes.md`: designs go to formalrv-45 before any edit). They
  therefore land serially. A realistic calendar is about 7 weeks to the end state, with milestones roughly weekly.
- **Heavy-run queue.** Each full CainXu `.qec → .sysprog` takes about 3.5 h, and only one heavy run may go at a
  time. The queue is shared with item 2 (sensitivity points) and formalrv-0e's Gidney cold compile. Snapshot the
  installed CainXu artifacts before every regeneration.

## 1. Ladder in the planned order (MODEL on COMPILED unit costs)

Components today (report §4.2): fix-up 39.09 M d, lookup CX 19.39 M d, adder 5.45 M d (of which 4.51 M d is pitch
slack), word-bit readout 0.088 M d, internal nodes 0.105 M d, rest about 0.02 M d. The S4 range ×10.5–12 uses the
reviewer's corrected workspace-rooted fan-out (round 1.45–1.55 ms).

| # | Step (planned order) | Program after | Factor | Evidence | Report ladder for comparison |
|---|---|---:|---:|---|---|
| 0 | Compiled listing today | 64.13 M d | — | COMPILED | 64.13 M d |
| 1 | **S2** `.prog`: one `maskedPhaseParity` per unlookup | 25.06 M d | ×2.56 | COMPILED + MODEL | (S1+S2) 5.68 M d |
| 2 | **S4** `fan-ladders` (round 31.6 → about 1.5 ms) | 2.1–2.5 M d | ×10–12 | MODEL | after S1–S3 ×12–14.5 |
| 3 | **S1 phase 1** (shared-block families, members serial per block) | 0.98–1.12 M d | ×2.2 | MODEL | — |
| 4 | **S3** `presence-split` + `dyadic-clocks` | 0.61–0.69 M d | ×1.6 | MODEL (adder ×5.82 exact from the listing) | 1.17 M d before S4 |
| 5 | **S1 phase 2** (owner approval: masked block-product op) | 0.18–0.23 M d | ×3 | MODEL (weak) | — |
| 6 | **S5** A/B/D now, C (twist+batch) after approval and proof | 0.04–0.12 M d | ×1.9–4 | MODEL (weak) | ≈ 4.7×10⁴ d (3.8–5.6×10⁴) |
| 6′ | S5 without phase 2 | 0.47–0.58 M d | ×1.2 | MODEL | — |

Notes:
- S2 alone is exact arithmetic on compiled slots: 2,097,152 → 1,024 guarded CZ slots per unlookup. With the
  doubled exclusive-arm pitch unfixed the fix-up is 19,086 d; with it fixed, 9,543 d. After S4 either value is
  under 2,000 d, so the arm-pitch fix is low priority (§3, item P9).
- S1 phase 1 is worth ×1.19 on today's listing but ×3.7 on the lookup after S4. After S4 a fused member costs
  24 × (0.5 ms ladder + 0.95 ms extraction), about 35 ms, against 129 ms for a CX. That is why it goes after S4.
- S3 is ×5.82 on the adder in every order; its share of the program depends on what came before.
- Step 5 assumes the lookup falls to 0.2 % of today's before S4 (from the S1 design), i.e. 4–39 k d after S4.
- Step 6 assumes:
  - twist+batch takes the adder and the internal nodes ×3.5;
  - `shallow-prep` takes the word-bit readout from 88 k d to 10–45 k d (weak: the encoder overlap is unmeasured);
  - fold plus transversal readout gives ×1.7 on the remaining CX and CZ legs.
- The paper-side premises A1–A4 (report §5) are untouched by this plan. Even at step 6 the program stays
  roughly 400–1,200× the paper's 97 d.

## 2. Ordered work items

Effort figures are the reviewers' corrected ones. "Verified by" states the owner-rule category explicitly.

### Wave 0: now (10-06, ≤ 1 day each, no compiler semantics)

| Item | What | Owner lane | Approval |
|---|---|---|---|
| W0.1 | Owner decision round (all items in §4) in one message | orchestrator | — |
| W0.2 | Report fixes: 5.541×10¹⁸ s → 5.541×10¹² s in §1/§4.2. The S1 rung becomes "phase 1 ×1.19; ×1.43 needs phase 2". Fix the stray `--opt fuse-fanout` in `Resource/System/Full/README.md:14`, since the installed `.qec` has no family. | formalrv-8e (CainXu2026/**) | no |
| W0.3 | `pipeline-carry` defect: catch all three `Unsupported` exceptions in `Spacelike_pass.apply` (`spacelike_pass.ml:284`) and add a k=1 / no-other-live-logical guard. It is a bug fix with no effect on CainXu, but it must land before anyone turns on `port-read-any-k` (S5-A). | R1 lane: formalrv-a4 if live, else as assigned (no owners.json entry; `rules1.ml`/`spacelike_*` history is snapshot commits) | owner go-ahead for the shared R1 file |
| W0.4 | R1 `lower_h` conjunction-frame fix (`rules1.ml:1544-1545`: split into single-selector frames). Prerequisite for ever enabling `fuse-h` under R1. | same | owner go-ahead (shared production file) |
| W0.5 | ECC T0: record the gap. Babbush2026 READMEs and gap report §9/§10 get findings (a)–(e); (c) is softened to "cost transfer secp256k1 → P-256 unproved"; (e) is "no public ECC-256 circuit appears to fit lp20's 1,224 logicals", to verify from sources. Add Library sources if approved. | orchestrator / formalrv-8e for the CainXu report | downloads need approval |

### Wave 1: S2 and S4 in parallel (10-06 → about 10-16)

**S2. `.prog` edit, route (a)** (design `S2_phase_fixup.md`, review: SOUND_AND_FEASIBLE)
- Change, in the `CainXu2026.prog/` stage folder:
  - add `maskedPhaseParity{,.spec}.prog`, byte-identical to GE2021's;
  - in the header, add `parityPhase`, set `czUnlookup` to `2^halfLo(w)*2^halfHi(w)`, and drop `czMasked`;
  - replace `cxPhaseFixup`'s per-bit tail with one `maskedPhaseParity(...)` call followed by the X-correction loop;
  - delete `maskedPhaseFlips`;
  - update `sources`;
  - regenerate `.qppm`/`.qec`/`.sysprog` with progc, prepare_qec (same `--opt` list) and the staged R2.
  - No compiler change, no new language: the record-parity guard is already approved and installed.
- Verified by: the Lean re-proof of the `cxPhaseFixup` row on top of the transported GE2021
  `mpp_rowAction`/`mpp_parsedCall`, plus the installed parity-guard checkers (progc admission, R1 record
  footprint, R2 C2/C5/L2/L3/C6, VM PARITY). `S2_phase_fixup_check.py` is illustration only.
- Lean: Transport, `PhaseFixup.lean` (model it on GE2021 `UnlookPhaseup.lean`), Admission
  Lookup/Contracts/Top, `HoareDeferredLowering`, Resource `Program.lean` and `Status.lean`. The `cxPhaseFixup` spec
  is textually unchanged, so nothing above it breaks.
- Owner: formalrv-8e, sole agent on `FormalRV/Audit/CainXu2026/**`, for the `.prog` edit, Lean and Resource.
  The GE2021 rows are read-only (formalrv-3c).
- **Install as one unit**, on a branch or as one install: `.prog` edit, regeneration and Lean re-proof together,
  so the `cxPhaseFixup` row and `qppm_kernel_rfl` are never red on the shared tree. One lake build at a time.
- Effort: 0.5 d edit plus 5–8 d Lean, total 6–9 d. Compile: 1 full R0→R2 run (about 4 h).
- Tests:
  - progc + `check_paper_generation`; the `.qppm` diff touches only `cxPhaseFixup`, `maskedPhaseParity`, the
    dropped `maskedPhaseFlips` and the header defines;
  - one-gadget `cxUnlookup` at W=4, w=4 on LP24: 16 `parity` ops and 16 guarded CZs, where the per-bit form has 64;
  - dune tests `record_parity_text`, `surgery_semantics`, `record_import`; `ftq_vm/test_ocaml_record_parity.py`;
  - full recompile: the `cxUnlookup` span goes from 77.36 d to about 0.24 d.
- Approval: covered by decision 1 (report §10). Confirm with the owner that formalrv-8e may break and re-prove
  the `cxPhaseFixup` row. Route (b), a general parity-fold pass, stays deferred: it needs two approvals
  (an encapsulation exception and an exact-cost change).

**S4. `fan-ladders`, a general optional P2 pass** (design `S4_ppm_lowering.md`, review: NEEDS_CHANGES, applied)
- Change, in `sysc_expand.ml` (`ladder_alt`, `ladder_helper`, `dispatch`/`expand_merge`), `sysc_templates.ml` and
  `sysc_listing.ml` (`check_dispatch` ×2), and `sysc.ml` (opt name, header totals at :686-697, `derived_contract`):
  - **Workspace-rooted** fan-out per arm: `CNOT cq→cw0`, doubling layers inside cw only, the row cut into m_j
    chunks each controlled by a distinct cw, the layers reversed, `CNOT cq→cw0`, then `Z cq` iff the row is
    negative.
  - One workspace group is hoisted per merge.
- Present it to formalrv-45 as the coherent (unmeasured) form of their preferred "cat chunks inside the
  representative's helper" (`owner45_views_notes.md` S4(a)). The coherent form keeps merge certificates unchanged
  and adds no records, decodes or parities. formalrv-45 decides the form; the checker rules below apply to either.
- Verified by: translation validation. The in-order copy-tracking rule in C2 and in L1 `check_dispatch` replaces
  "every gate controlled by cq". With m=1 it is today's rule, so the whole corpus is re-checked by it. A **new
  refusing caller rule** in C2 and L1: cw is the base of a requested group of sufficient width, touched only by
  fan-ladder calls between request and release. Optional Lean lemma `Ladder.fanout_ctrl`. Not fault-tolerant, as
  today; the report keeps the ideal-scope caveat.
- Owner: formalrv-45. VM coordination: formalrv-0e (`resource_vm.ml`), on releasing an unmeasured workspace.
- Effort: 5–7 d, plus 1–2 d for the Lean lemma.
- Tests:
  - staged corpus k=2 symbolic-index `.qec` (`QEC_TO_SYS_PASSES.md:977`) through `sysc_listing_mutants`, with
    mutants (dropped unfan CNOT, chunk before copy, site dropped or doubled, Z on the workspace, CNOT onto cq) and
    caller mutants (workspace too narrow, written between calls, not requested);
  - stabiliser simulation of LP24 arms (row 0, the heaviest Z, a negative Y);
  - the `unaryQROMSegCoh` gadget with and without the option: the Z ladder goes 30.64 → about 0.5 ms;
  - option off: corpus and GE2021/Gidney listings byte-identical.
  - Do not use legacy `surgery_semantics.ml:345`.
- Approval: no language or VM change. Adding `fan-ladders` to CainXu's fixed opt set (owner, 10-03/04) needs OK.
  Exact per-arm spans (S4(b)) are not proposed: the residual is ≤ 1.2×, and it would be a VM change.
- **Checkpoint compile M1**: R2 only, on today's `.qec` with `fan-ladders` (one heavy run). Expected about 5–6 M d.
  This isolates S4's effect before S2 lands.

### Wave 2: S1 phase 1 (formalrv-45, about 10-15 → 10-23)

(design `S1_fanout_shared_blocks.md`, review: NEEDS_CHANGES, applied)
- Change:
  - `sysc_expand.ml`: `members_injective` gates `family_binders` and the "members are distinct blocks" text. A
    symbolic `member` dispatches through `logicalLadder<K>`, which after S4 is the fan-laddered helper. **The cat
    path is used only for injective families**; otherwise use the plain `fan_ladder` from c0, which avoids about
    49 k live cat qubits.
  - `sysc_templates.ml` `family_instances`: shared-block, straddle and dispatched instances; wide shapes are
    sampled, with an obligation recorded when no instance is found.
  - `under_unit_facts` is moved or shared from `sysc_templates.ml:679`.
- **Make the scheduling guard real.** Either C6 trips refuses `trip_unverified` family loops that move data, or
  `patch_of`/`cells_meet` learn floor quotients `(a+v)/K`, so shared-block overlap becomes a definite conflict.
- Verified by:
  - R1 `fuse-fanout` is VQEC^R: the `fused_cx.ml check_fanout` dense-state test plus counted obligations; no Lean
    `MergedBlock` family. Discharge CainXu's distinct-targets obligation; do not just count it.
  - R2: `check_dispatch`, `check_merge` at representative 0, and C2 families-as-emitted (sizes ≤ 3; template
    uniformity above that).
  - The report states this level.
- Owner: formalrv-45. Coordinate with the multi-code/cold-storage lane (f3439200, 6a70e9b3, e976e7ad; formalrv-0e),
  which also touched these files. The CainXu `.qec` regeneration with `--opt fuse-fanout` is formalrv-8e's artifact.
- Effort: 6–8 d. Compile: R1 regeneration plus R2 (one run), after the S2 install.
- Tests:
  - LP2 `[[6,2,2]]` code via `--codes-from`, with a `fanMasked` gadget, over every cst in 0..7 (dense state);
  - corpus example `FormalRV/Examples/FanoutSharedBlock/`;
  - mutants: drop a member; change a selector; swap or merge two same-block members (formalrv-45's control);
    force `family_binders`, which must now be refused by the strengthened guard;
  - GE2021/Gidney byte-identical; corpus 65/66;
  - CainXu acceptance: C2 family instances > 0, including shared-block ones; 0 "C6 trips unverified" for
    `cPrepMasked`/`unaryQROMSegCoh`.
- Approval: none for phase 1 itself. Re-enabling `fuse-fanout` in CainXu's prepare_qec opts needs OK.

### Wave 3: S3 (formalrv-45, about 10-26 → 11-04)

(design `S3_adder_packing_notes.md`, review: NEEDS_CHANGES, applied)
- Change:
  - (A) `presence-split` in `sysc_opt.ml`, applied **after** `unroll-small`, then `unroll_small`/`monus_bounds`
    again. Presences are decided only by a Sysc_lin certificate; otherwise the loop is left alone.
  - (B) `dyadic-clocks` in `sysc_schedule.ml loop_at`, used only in the fallback branch (piped = None,
    indep = None). It gives a telescoping closed-form step with no Σ. This matches formalrv-45's "use the existing
    clocked form, step derived from the trip's span"; confirm with them that the dyadic step derivation is
    acceptable as that.
  - (C) Prover facts F1–F3 in `sysc_prove.ml`, with Lean mirrors in `ProverFacts.lean` and the telescoping corollary
    in `Spans.lean`.
  - (D) **Required**: C6 trips counts a declared-step loop as serial only when its fits are proved with
    base ≤ min start (formalrv-45's "first gap"); otherwise `uncompared` with `sequential_loop`.
- Verified by:
  - presence-split: a Lean loop-split lemma plus a pre/post-opt unit-census equality check that refuses. K4–K6 and
    C2 do not see this pass, and L2 refuses only a shortfall.
  - dyadic-clocks: C6 spans fits plus the Σ bound, with a Lean lemma for each new fact. The VM's STEP_FIT/CALL_SPAN
    re-check is a bounded per-trip walk (≤ 12 trips).
- Owner: formalrv-45. The opt in `scripts/regenerate_paper_listings.py` is formalrv-45's file.
- Effort: 6–8 d. Compile: R2 only; batch it with the S1 run if both are ready.
- Tests:
  - T1 `compiler/test/dyadic_clocks.ml`, a three-unit `.qec`, with mutants: a step shortened by 1; the majorant
    replaced by A/2^E − 1; a breakpoint trip decided as present (the census check must refuse); a (D) fit base above
    an operation's start;
  - T2: VM replay of T1;
  - T3: corpus and GE2021/Gidney byte-identical with the flags off;
  - T4 CainXu: `qclaRunwayAddC` 928,798 → 159,579 s; C6 spans 0 open; L2 unproved 0 with no new `more` rows;
    "not compared" stays at 35; no loop that is pipelined or independent today becomes clocked.
- Approval:
  - (i) adding `presence-split,dyadic-clocks` to CainXu's opts;
  - (ii) whether to enable them on GE2021/Gidney2025, which changes validated listings and needs a VM rerun;
  - (iii) whether the bounded per-trip VM walk (≤ 12 trips) is acceptable under the 09-28 "sums, never per trip"
    rule. If not, a Symsum telescoping rule is a VM change (formalrv-0e).

### Wave 4: S1 phase 2 (needs approval; formalrv-45 plus formalrv-0e for the VMs; about 11-05 → 11-17)

- A masked block-product ladder `.sysprog` op. Per block, it applies CNOT(cq→q) iff the XOR over the selected
  members of [q ∈ supp X_L(v)] is 1; at most n gates per block per round, split by S4's fan-ladders.
- Sign: Z on cq for an odd number of selected negative rows. One Pauli kind per op.
- The GF(2) parity job is charged at the machine's classical bandwidth, never as a uniform reaction time.
- Touches: `.sysprog` syntax and printer, Lean `QParamSys/Parser.lean`, both VMs (formalrv-0e), C2 (independent
  XOR-product recomputation) and the L2 census.
- Effort: 7–10 d. Expected (MODEL, weak): 0.61–0.69 → 0.18–0.23 M d.
- **This is the lever that makes the report's 10⁵-day band reachable.** If the owner declines, the end state is
  about 0.5 M d and the report must say so.

### Wave 5: S5 (about 11-05 → late November; A/B/D formalrv-45, C split with the R1/Lean lanes)

(design `S5_overheads.md`, review: NEEDS_CHANGES, applied)
- **D, `shallow-prep`.** Zero code: only an opt in `regenerate_paper_listings.py` (P2 +320 s, listing about
  +50 MB). Checked by `verify_y_plus` plus L1. It can ride on the **M2 compile** (§3) if the owner approves early;
  it affects only the readout row.
- **A, transversal port readout at any k.**
  - Select prepare_qec `--opt port-read-any-k` (Lean ReadoutPass). This needs W0.3 landed first.
  - Staged `expand_measure` allows a destructive read of a port at k≠1.
  - New staged invariant check: no logical ≠ 0 factor or frame on the port, and the block was prepared by
    PFresh or Magic in scope.
  - A C2 readout template.
  - 1–1.5 d.
- **B, `fold-port-rounds`.**
  - Fold only when the next statement on P in the same straight-line sequence is a merge extracting all of P's
    checks for ≥ `Code.rounds` rounds.
  - The merge's decode must produce P's first-round Z frame, and the merge record must take its parity.
  - L2 gets an independent copy of the rule; C2 simulates the real decode and record arithmetic.
  - 2–3 d.
- **C, ccz-twist + batch.**
  - Land after S4, specified against fan-ladders.
  - `lsel` becomes a guarded ladder segment with unguarded routes.
  - C2 cases per selector assignment, including a preceding frame; the mergebatch template must handle blocks
    shared across products (the same case as S1).
  - **Before it counts in the audited figure**, it needs an exact proof or validation: Lean from
    `CczAlgebra.fixups_shift` plus the chain port, or a per-instance validator. At minimum an exact stabiliser dune
    test, labelled as such. The `_scratch` random-state script is not enough.
  - 5–7 d OCaml plus 6–10 d Lean.
  - Approval: the `QParamQEC.Syntax` selector and mergebatch semantics (a shared Lean file).
- **E, `fuse-h`.** Only after W0.4.
- Not ported: PLUS_PREFETCH (0 s measured on CainXu), `parallel-toffoli` (about 0 gain), `pipeline-carry` (not
  applicable at k>1).
- Expected (MODEL, weak):
  - on today's listing about ×1.10;
  - after S1–S4 plus phase 2, ×1.9–4, to 0.04–0.12 M d;
  - without phase 2, about ×1.2, to 0.47–0.58 M d.

### Parallel lane 3a: small machines (formalrv-0e; first listing about 10–14 working days after start)

(design `small_machines_notes.md`, review: NEEDS_CHANGES, applied)
- Program: `Gidney2025.qppm` unchanged at the RSA-2048 point. Two machines:
  - 11,033 atoms: LP24 memory, BB18 processor, BB18 factory;
  - 13,255 atoms: LP24 memory, LPProc(3,5)20 processor, BB18 factory.
- Start conditions: formalrv-0e's Gidney cold staged compile has finished (run3 refused at C6, the 10-03 prepare
  refused on layout); the owner has chosen M1 option A or B.
- M1, processor wires. Either:
  - (A) a `scratch` / `stage-to=` layout extension (layout contract change, approval); or
  - (B) no format change: specialise `top = 1791 + k`, re-prove `PaperPointRequires`, and restore the scratch to
    |0> at the end.
  - Soundness is stated with the scratch traced out (the Tr_anc form).
- M2, new general pass `--opt stage-proc`. Moves only as `split_z; erase_z_branch` (MoveSound).
  - A call is relocated as a unit only when its span fits; multi-base and stride relocation only under
    validation; otherwise inline. `inline_sound` is new Lean work: `ScopedCalls.inlineAt` is not a source inliner,
    and that file belongs to formalrv-46.
  - The validator refuses: a move_out onto a live or resident h; aliased c_i/h_i across binders; any access to c
    while it is resident; no-move-back without proved deadness (default: always move back).
  - Hoist condition: h reserved and c untouched. Drop "every trip touches it".
- M3, `check_staging`: memory-side and factory-side forms; list the fuse passes that are compatible.
- M4, inputs, placed under `CainXu2026/Resource/System/SmallMachines/`; placement needs approval and formalrv-8e
  writes the files.
  - Factory: **1 factory at 12 ms per CCZ** (or the concurrency charge confirmed), so we do not inflate the
    capacity verdict ourselves.
- Prerequisites for meaningful numbers: S4 (ladders) and S1 phase 1 (in-block fan-out; the processor is a single
  block). Compile the first listing for checker coverage early. Take the runtime after Wave 2 lands.
- Run first on an unlimited twin machine for the runtime, then on the paper machines for the capacity verdict.
  A refusal at 11,033 / 13,255 is expected because of our 2-block memory register.
- Effort: 18–28 d in total; 10–14 d to a first listing.
- Model: 8–46× the paper is a **floor**. Recompute it from a leaf census including the per-bit lookup CXs.

### Parallel lane 3b: ECC-256 (after 3a's first listing)

- The Babbush 2026 circuit is withheld behind an SP1 ZK proof, so no audited `.prog` is possible. T0 is in Wave 0.
- T1: the paper's own component derivation in `FormalRV/Examples/SmallMachineArith/`, never under a paper name.
  - `gidneyAddMeasured(256)`;
  - a new `gidneyCtrlAddMeasured` that follows Gidney 2018 exactly, once the source is in Library;
  - `lookupChunked` over the existing `tOff` parameter, with the last chunk W_j = min(c, W − cj). Its Lean proof
    needs a k-dependent frame lemma, or a framed `unaryQROMCoh` spec (an approval: spec edit);
  - an LP20 component;
  - table contents declared as an input.
- Report seconds per counted Toffoli, not τ_s, after S4; or report both.
- Check that recursion stays symbolic through R0, R1 and R2 before going to d=16.
- Smallest test: basis-state simulation of the compiled q_a=3, q_w=6 lookup (c=7 and c=2) and `ctrlAdd(4)`; the
  dropped-chunk mutant must fail.
- Effort: 9–15 d after 3a. Owner: a new lane, with formalrv-0e for the machines.
- The result is labelled a MODEL (compiled component rates × the paper's assumed 40/50/10 mix), never an ECC
  runtime.

## 3. Compile milestones (heavy-run queue, one at a time, snapshot first)

| Milestone | Earliest | Run | Contents | Expected (MODEL) |
|---|---|---|---|---|
| M1 | about 10-14 | R2 on today's `.qec` | S4 | 5–6 M d |
| M2 | about 10-16 | R0→R1→R2 | S2 installed, S4 (+ `shallow-prep` if approved) | 2.1–2.5 M d |
| M3 | about 10-24 | R1 (`+fuse-fanout`) → R2 | S1 phase 1 | 0.98–1.12 M d |
| M4 | about 11-05 | R2 | S3 (merge M3 into M4 if S1 slips) | 0.61–0.69 M d |
| M5 | about 11-18 | R2 | S1 phase 2 (if approved), S5 A/B/D | 0.15–0.22 M d |
| M6 | late Nov / early Dec | R1 (`+port-read-any-k, ccz-twist, batch`) → R2 | S5 C once proved | 0.04–0.12 M d |
| SM-1/2 | after 0e's cold compile | Gidney2025 small machines (twin, then paper) | 3a | first compiled small-machine numbers |

Notes on the queue:
- Interleave with item 2's sensitivity points (3.5 h each) and formalrv-0e's runs.
- CainXu VM replays (about 30 GB each) are not planned. If one is attempted, it runs alone with ≥ 30 GB free.
- After each milestone, formalrv-8e updates report §4–§5 with COMPILED figures, replacing the MODEL rungs.
- P9, the exclusive-arm doubled row pitch (`.sysprog else:`; the cause of report row 1b): diagnose it at M2.
  Fix it only if cheap; after S2 and S4 it is worth under 2 k d.

## 4. Owner decisions needed (one round, Wave 0)

1. **S2**: confirm formalrv-8e may break and re-prove the `cxPhaseFixup` row, installed together (6–9 d).
   Route (b) stays deferred.
2. **CainXu opt set** (fixed by the owner on 10-03/04):
   - add `fan-ladders` (S4);
   - re-enable `fuse-fanout` (S1);
   - add `presence-split,dyadic-clocks` (S3);
   - add `shallow-prep,fold-port-rounds` (staged) and `port-read-any-k,ccz-twist,batch` (R1) for S5;
   - drop the inert `reset-read`/`autoccz` only if CainXu moves to the chain.
3. **S3**: enable on GE2021/Gidney2025 too, which needs VM reruns? Accept the bounded per-trip VM walk, or fund a
   Symsum telescoping rule (VM change)?
4. **S1 phase 2**: new `.sysprog` op plus both VMs plus the Lean parser. **This decides 0.5 M d vs about 10⁵ d.**
5. **S5-C**: the Lean shared-syntax change (`LFactor` selector, mergebatch semantics); the twist's required
   verification level before it enters the audited figure.
6. **R1 shared file** `rules1.ml`/`spacelike_pass.ml` (W0.3, W0.4): go-ahead and lane assignment (no owners.json
   entry).
7. **3a**: M1 option A (layout format) or B (`top` specialisation); placement under `SmallMachines/`; accept two
   LP24 memory blocks as our gap, or fund verified register coalescing; the rounds policy (max operand d against
   2d/3).
8. **3b**: Library downloads (2603.28846 plus Zenodo, 1709.06648, 1805.03662); the component-MODEL scope; the T2
   choice; possibly a framed `unaryQROMCoh` spec.

## 5. Calendar (working days; start Tue 10-06)

| Week | formalrv-8e (CainXu) | formalrv-45 (sysc_*) | formalrv-0e (Gidney / VM) | R1 lane | orchestrator |
|---|---|---|---|---|---|
| 10-06 | W0.2; S2 `.prog` edit on a branch; Lean re-proof starts | S4 fan-ladders | finish cold compile; 3a M3/M4 prep | W0.3, W0.4 | W0.1, W0.5 |
| 10-13 | S2 Lean done → install → M2 | S4 tests → M1; start S1 phase 1 | 3a M1 (A/B) + M2 start; VM unmeasured-release check for S4 | — | queue |
| 10-20 | report update (M1/M2) | S1 phase 1 → M3 | 3a M2 | — | — |
| 10-27 | report update (M3) | S3 | 3a first listing (twin machine) | — | ECC T1 lane opens |
| 11-03 | — | S3 → M4; S5 A/B/D | 3a capacity run; phase-2 VM work (if approved) | twist/batch chain port (if approved) | — |
| 11-10 | report update (M4) | S1 phase 2 (if approved) | phase-2 VMs | twist Lean proof | ECC T1 |
| 11-17 → | report update (M5) | S5-C staged → M6 | 3a Lean | Lean | ECC T1 compiles |

Slack: formalrv-45's estimates (S4 5–7, S1 6–8, S3 6–8, phase 2 7–10, S5 staged 8–11 d) add up to 32–44 d on one
pen, so its realistic finish is **early-to-mid December** and not late November. Two ways to shorten it:
- formalrv-45 delegates S3's prover facts and Lean mirrors (F1–F3, `ProverFacts.lean`) to a helper session under
  its review;
- formalrv-45 delegates the S5-C Lean work to the R1/chain lane.

## 6. Risks across the plan

- **Hidden refusals** behind each lifted refusal (S1: L2 census, C5, C6 spans; S5: guarded ladders in the VM).
  Mitigate with unit-by-unit compiles (`cPrepMasked`, `unaryQROMSegCoh`, `qclaPLevel`) before each full run.
- **Byte-identity of GE2021/Gidney2025.** Every new R2 option is off by default; md5 checks in every test plan.
- **Proof-red windows** (S2): install as one unit.
- **Model drift.** S4's figure depends on P6 not serialising cq against cw (fixed by the workspace-rooted tree).
  S5 and phase 2 figures are weak. Every rung is replaced by its compiled value at its milestone.
- **Verification-level honesty.** `fuse-fanout` (VQEC^R) and twist/batch (unproved) are checker-only or less. The
  report must say so per rung.
- **Shared machine.** One heavy run and one lake build at a time; Lean builds for S2, S3 F1–F3 and phase 2's
  parser compete for the cache.
