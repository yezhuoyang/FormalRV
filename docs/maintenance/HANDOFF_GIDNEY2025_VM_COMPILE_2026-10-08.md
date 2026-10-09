# Handoff: Gidney2025 audit, resource VM, staged-compiler speed (2026-10-08)

Session formalrv-70, the owner of the Gidney2025 resource lane and of the resource VM
(`ftq_vm/ocaml/resource_vm.ml`). Everything listed here is committed on
`refactor/vanilla-shor-program-layer`. Scratch folders under `compiler/_scratch/` are not in git;
whatever a clone needs from them has been copied into `docs/`.

## 1. Gidney2025: the final result

- **Folder:** `FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q2M/`, commit `3251e370`. Its README
  has the files, md5s and the full reproduction recipe.
- **Program:** the cold-storage, fused Gidney2025 program.
  - `.qppm` → `.qec`: the verified chain with `--opt fuse-fanout`, compiler `d1b6545a`; the guarded fan-out
    is proved in Lean (`b1601828`, `3907f365`).
  - `.qec` → `.sysprog`: the staged compiler with the full option list.
- **VM verdict.** Paper machine with `qubits` 2,000,000, every service limit the paper's: RESOURCE_VALIDATED,
  57.17 d (4,939,112,097,804,232 ns), VM peak-qubit bound 1,602,223, 716 decoders, 2 factories, routing at its
  limit.
  - On the paper's 1,000,000-qubit machine it is refused on qubits.
- **Reports:** `Resource/Reports/RUNTIME_ATTRIBUTION.md` (latest section 2026-10-08) and
  `Resource/Reports/FAITHFULNESS_LEDGER.md` (sections 2026-10-07 and the headline table).
  `Resource/Inputs/Paper/README.md` holds the paper-machine citations and the known differences.
- **Superseded:** `Counterfactual_q1500k` (provisional; marked superseded). `Counterfactual_q3M_cdb` (the
  63.1 d point, by formalrv-d9) also holds the shared inputs: layout, yoked code, specialisation args,
  system spec and execution inputs.

**Open items for Gidney2025:**
1. **Peak-qubit bound.** It rose from 1,324,152 (fan7, unguarded) to 1,602,223 (fan8, guarded), with an
   identical schedule. Not attributed yet: VM over-approximation on the guarded blocks, or a staged-compiler
   change between `c0eb276e` and `432e1c2d`.
2. **Toffoli count.** The VM counts 806,994,122 CCZ requests; the paper states 6.5 billion (l.1191). Not
   attributed.
3. **S-CCX switch.** formalrv-53 switched `Gidney2025.qppm` to S-CCX, committed as `1c8b66b3`: the bodies of
   gidneyInterior, gidneyLast and powerProduct, with spec lines 7 T → 1 CCZ, names unchanged.
   - Its targeted Lean build of the 32 Gidney2025 Semantic/Compilation modules plus
     `FormalRV.Targets.Gidney2025` was stopped after about 4 h with no error. Rerun it:
     `lake build FormalRV.Targets.Gidney2025`.
   - Next:
   - regenerate the `.qec` (recipe in the `Counterfactual_q2M` README; `prepare_qec` takes about 10 min);
   - recompile the `.sysprog` (now about 1.5 h, see §3);
   - rerun the VM (about 13 min);
   - install a new point folder;
   - the paper-root `Gidney2025.qec`/`.sysprog` stages are stale against the new `.qppm` and are regenerated
     the same way.
4. **Runtime attribution:** item-by-item breakdown of the 57.17 d (gLoop1 dominates), not written yet.

## 2. Resource VM: installed state

The installed `resource_vm.ml` is commit `e19f4c95`, source sha1 `9a460e9e`. Fixes in it this week, each
gated (corpus 591 × 4 configurations, suite 1,294 passed, paper listings), with design notes in
`docs/design/VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md` (addenda) and the files named there:

| Fix | What it does | Commit |
|---|---|---|
| F, G | non-affine call arguments; allocation strides | `9351f04a` |
| H | peak staircase | `14fe0459` |
| I | reuse by translation | `14fe0459` |
| R | record readiness R1/R2 | `a10cb1c0` |
| per-instance footprints | under `--exact-footprints` | `ec88ecad` |
| B | `case` arm times | `067ead42` |
| factory hold | per-kind latency, both VMs | `51879ba0`; tests `b6113bcc` |
| A3 | covered record reads, closes A and R3; bounded `case` | `c53f7de1` |
| speedup | formalrv-92's per-node indices, results identical | `e19f4c95` |

**Open:**
- **A3 cost.** Before the speedup, A3 slowed GE2021's multiplication loops 2–4×. The speedup brought the
  slices below their pre-A3 time. A full GE2021 measured walk on `e19f4c95` is queued with formalrv-92;
  its time is not known yet.
- **IQFT.** The VM walks it per rotation site (symbolic engine step L), and the full-size IQFT needs more than
  4 GB.
- **Route-coverage rule v3.** `compiler/_scratch/ge2021-gaps-20261002/vm_routes/v3`, reviewed ACCEPT, not
  installed. It needs rebasing on `e19f4c95` and the standard gate. The header word `routing
  all-gates|local-rounds` is approved; the Python VM half is formalrv-92's.
- **Differential campaign.** Stage 0 is done (harness in `ftq_vm/differential/`); stages 1–3 are planned in
  `docs/design/VM_DIFFERENTIAL_CAMPAIGN.md`.

## 3. Staged-compiler speed (owner goal: under 1 hour)

The fan8 compile took 15.2 h at `432e1c2d`. Installed so far:
- `ea234d39` (formalrv-89): the option `keep-routes=surfaceRound__Surface` removes the discarded first
  compile.
- `8dc620b2` (reviewed by formalrv-89): fast P6.
  - powerProduct: a shared substitution memo and an all-pairs conflict matrix.
  - Yoked round: an index for the late scan; the live-profile update touches only [t, t').
  - Notes: `docs/design/STAGED_COMPILE_SPEED.md`.

With both, the fan8 compile takes **6,018 s (1 h 40 min)**. `bce858f5` (formalrv-92) confirms GE2021 is
byte-identical under the fast P6.

**Not yet confirmed:** that fan8's listing is byte-identical. The run with keep-routes differs from md5
`c10687d4` only by 4 fresh binders offset by 27 and 2 reordered lines, which is expected because the
discarded first compile no longer advances the global name counter. A run WITHOUT keep-routes should give
`c10687d4` exactly; it was not completed.

**Next costs (from the 1 h 40 min profile):**

| Cost | Time |
|---|---|
| C2/C4 on the yoked `__inner`/`__outer` phase helpers in P3 and reserve-maintenance | about 2,400 s |
| L2 demand | 1,441 s |
| C4 | 616 s |
| L2b powerProductRelease | 414 s |

Rules: byte-identical listings, iterate on cuts and replays (`SYSC_DUMP_LISTING`, `SYSC_P6_ONLY`) rather than
full runs, and the staged compiler (`compiler/lib/qec_to_sys/sysc*`) is formalrv-89's to review and install.

## 4. Fan-out pass, verified

- Lean design: `docs/design/FUSE_FANOUT_LEAN_LINK.md`.
- Stage 1, `b1601828`: the `MergedBlock.fan` field, `ExtractSite.efan`, the relaxed extraction, the PROD
  reader; FanGuard, Locality, ExtractBlocks, FuseFan, LayoutSoundFanM.
- Stage 2, `3907f365`: the Lays rules fanArm/fan, LayoutMainM, FanObligation (`FanOK`, discharged by
  `fanOK_of_noFan` for fan-free programs).
- OCaml: `d1b6545a` and `d2cd166d`, plus the test `5eadd3f6`.

The verified chain's fan block uses `finput = false`, `fsrc = None` and `erange = None`; host-input masks
(R1's `mask=input`) are not proved.

## 5. How to reproduce the main runs from a clone

Commands are in the `Counterfactual_q2M` README.
- Build the VM: `cd ftq_vm/ocaml && dune build`, with the OCaml environment from `compiler/ocamlenv.sh`.
- Build the compilers: `dune build --root compiler bin/prepare_qec.exe bin/qec_sys_staged.exe`.
- The staged compiler needs a 4 GiB stack: `scripts/regenerate_paper_listings.py` `big_stack_copy`.
- Memory: about 5 GB per VM run and about 3 GB per compile. Run paper-scale jobs one at a time.
