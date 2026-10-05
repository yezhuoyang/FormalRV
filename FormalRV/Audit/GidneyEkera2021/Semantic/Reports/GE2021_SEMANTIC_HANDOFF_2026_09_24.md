# GE2021 semantic handoff, 2026-09-24

For the Gidney2025 task, which coordinates integration, and for the CainXu2026 and
resource tasks. The row-by-row status is in
[GE2021_ASSERTION_INVENTORY_2026_09_24.md](GE2021_ASSERTION_INVENTORY_2026_09_24.md).
The source defect and repair are in
[GE2021_RECORD_ORIGIN_2026_09_24.md](GE2021_RECORD_ORIGIN_2026_09_24.md).

**Status (September 25, evening).** Installed and switched: the authored `GE2021.prog` and
`GE2021.shared.prog` are the full-state specs, all 36 GE2021 rows are proved against them in
the production build (`top_semantic` included), and `GE2021.qppm` is regenerated from them.
See §3c (install), §3d (switch, validation, regeneration) and §3e (legacy code removed,
September 26: 36 modules deleted, 914 unused declarations stripped). The sections before §3c record the
earlier scratch work: those checks were raw `lean.exe` 4.29.1 runs with two threads against the
archived September 21 cache, without mutating it. Since September 25 the full-state checks are split in two stages
(`split_check.py`): settled parts are compiled once into scratch modules with `-o` into
`compiler/_scratch/ge2021-fullstate-20260924/olean/`, and later parts are checked against
those modules. Nothing is written to the archived cache or to the project's `.lake`. Input and log hashes are pinned in each run's
`validation.json`, written by `compiler/_scratch/ge2021-record-origin-20260924/record_validation.py`.

## 1. Staged, ready to install

`compiler/_scratch/ge2021-staged-20260924/staged-plan.json` lists eight existing GE
modules, with preimage, staged and fragment hashes. The changes are additive
declarations, plus added imports where listed. No new modules, no changed proof bodies.
Each staged whole module passed a check. The preimages were re-hashed today and all
eight still match production.

| Module | Adds | Check |
|---|---|---|
| `Arithmetic/Swap/HoareSharedSwapRow` | `accYSwapG` at arbitrary strides | `swaprow2` |
| `ModExp/HoareLoadedModExpBlock` | authored `gSep`/`pieceLen` arguments | `modexpblock1` |
| `ModExp/HoareLoadedMulRow` | same | `mulrow1` |
| `ModExp/HoareLoadedPassRow` | same | `passrow1` |
| `Arithmetic/Contracts/SmallRows` | universal `holdCtrl` | `smallrows1` |
| `Readout/Fourier/HoareIQFTFamily` | universal `gIdealIQFT` | `iqftfamily2` |
| `Preparation/CopyWindow` | universal `copyWindowTo` | `copywindow1` |
| `ModExp/HoareLoadedCellSource` | universal `gLaRwAtLoaded` | `cellsource1` |

Install with `compiler/_scratch/ge2021-staged-20260924/stage.py`, or copy the files
from `staged/`, after re-checking the preimages. Then run the aggregate build and
the fresh census.

## 2. Checked, placement needed

`gIdealIQFTRead` physical-input `SemanticAt`
(`compiler/_scratch/ge2021-iqft-read-20260924/IQFTReadGE.lean`, `iqftread1`,
10 clean gates). It needs these declarations, each placed once:

- `BasisSemantic` (`prepared_basis_semantic` and three normalization lemmas) is generic.
  Proposed home: a shared core module next to `QParamSpec/Hoare/PreparedFrame.lean`.
  It is a shared-core edit, so it needs coordination. CainXu2026's `cxIQFTRead` uses the
  same lemma.
- `IqrLadder` (`iqr_avoids`, `iqr_comOK`, `ascCom_*`) is about GE's `iqrCom`. Proposed home:
  GE `Readout/Fourier/IdealIQFTRead.lean`, which CainXu2026 already imports.
- The GE row section (`row.part`) goes in the same GE module.

The scratch file carries verbatim copies of the CainXu2026 owner's checked scratch
(`iqfts3`). Production must not duplicate them.

`gLaRunwayAt` universal `Block` at every admitted piece count
(`compiler/_scratch/ge2021-laruns-20260924/LaBlock.lean`, `lablock3`, 22 clean gates).
Its theorem is `GELaGeneral.parsed_block`; the inventory describes the statement.
Placement constraints:

- The proof imports CainXu2026 `HoareLookupContract`, `HoareLookupGeneralValue` and
  `RelocUmaRow`. Their closure already contains GE `HoareLookupAddCoh` and
  `HoareLookupAddWriters` (through `HoareRunwayReplacement` and the general writers), so
  the proof cannot go into either of those modules. It does not contain
  `HoareLookupAddSource`. There are three options.
  (a) Append it to `HoareLookupAddSource`. This creates no cycle, but it pulls CainXu2026
  modules into the closure of `Audit/Semantic/Shared/Composition/Hoare.lean`, the only
  importer.
  (b) Add a GE module under `Semantic/Lookup/` that is imported only by the GE aggregate.
  (c) Move the CainXu2026-owned lemmas about GE objects into GE and point CainXu2026 at
  them. Those lemmas are `loaded`, `encoded_piece_bit`, `target_bounds`,
  `target_injective`, `packed_digits_bit`, `packedValue`, `rwCount`/`rwW`,
  `mem_stride_interval`, `qrom_avoids`, `leaf_avoids`, `unlookup_avoids`, `mWin`,
  `majGate_gIn` and `umaGate_gIn`. This removes the GE → CainXu2026 dependency but edits
  CainXu2026 modules. The choice is the coordinator's.
- One lemma must be generalized, not duplicated. The scratch `sourceWriter_at` is GE's
  private single-piece `HoareLookupAddWriters.sourceWriter_at` with an arbitrary runway
  end. Production should generalize the private lemma once and have
  `sourceWriter_normal_form` call it.
- `Values`, `Layout`, `stateBits` and `Owned` follow CainXu2026's general-writer module but
  state GE's layout (`ctrl`, no scratch band). They are different statements, not copied
  proofs. A shared generic writer lemma could merge both later.

## 3. Source repair and proofs against it

`RECORD_ORIGIN_SOURCE.patch` (`8d12aaf6…`) changes only
`GE2021.shared.prog` (`9fd396af…` → `1fc01d31…`). It keeps every gadget body,
parameter and `define`, except that the two unlookup declarations change from `q: dim`
to `q: cb`. `proposed1` parses the result.

Proofs against the proposed text:

| Row | Check | Result |
|---|---|---|
| `gExpAllMeasure` | `repairedem2` | `SemanticAt` at every admitted instance, record base = declared width |
| `readout` | `readoutfix1` | parsed contract with `SemanticAt`, record base = declared width |
| `powerProductRelease` | `pprfix1` | parsed call, universal `Block` |
| `ge2021UnlookPhaseup` | `upprow2` | parsed call, `SemanticAt` incl. exact `1/2` outcome, record base `cb` |
| `ge2021Unlookup` | `unlrow2` | parsed call, `SemanticAt` incl. exact `1/2` outcome, record base `cb` |

`env1` checks by `rfl` that the proposed file's `prog_env` and `qparmspec_defs` equal the
canonical ones, so the canonical lowering lemmas used above are statements about the
proposed file. The unlookup proofs
(`compiler/_scratch/ge2021-unlookup-20260924/UnlookupFull3.lean`) introduce reusable
pieces, each to be placed once:
- `cell_step`, `cell_record_half`, `prob_avoid` and the `mpf_*` lemmas, with
  `triple_frame`/`triple_cells` as shared-core candidates next to `PairSupport` and `Cells`;
- the loop and stage lemmas, in GE `Lookup/UnlookPhaseup.lean` and `Lookup/ChainUnlookup.lean`.

The CainXu2026 owner will reuse them for `cxUnlookup` and `cxPhaseFixup` rather than
rebuilding them. `pw_value` generalizes the existing `posWire_value` to any index
variable; the old lemma should become a wrapper.

Coordination points before applying the patch:

- Resource task (formalrv-93): it owns generated stages and has agreed to byte-compare
  its regenerated stages. Its physical candidate uses its own shared source
  (`0ea3ab2a…`).
- CainXu2026 owner (formalrv-54): it agreed to mirror the `gExpAllMeasure` text
  byte-for-byte in `cxExpMeasure`.
- After applying the patch: `scripts/build/build_hoare.py --source-directory
  FormalRV/Audit/GidneyEkera2021`. Then change `HoareExpMeasureRow.RowCtx.rbase` and
  `HoareReadoutDischarge.RowCtx.record_base` to the declared width and update their
  context builders. Then install the three repaired proofs, binding them to the
  canonical parse instead of `newEM`/`newRO`/`newPPR`.

## 3a. Production edits the source patch forces (agreed with CainXu2026)

The patch changes five parsed blocks: `gExpAllMeasure` (`requires`, `outcomes`), `readout`
(`requires`, `ensures`, `outcomes`), `powerProductRelease` (`requires`, `assumes`),
`ge2021UnlookPhaseup` (`q:` width, `requires`, `assumes`, `outcomes`) and `ge2021Unlookup`
(`q:` width, `assumes`, `outcomes`). Validation needs a rebuild of their whole downstream
closure; a partial private build would load oleans compiled against the old specs. The
closure is 490 modules for `Resource/Logical/Gadgets/Bindings.lean`: 122 GE, 84 CainXu2026,
272 Gidney2025 and 12 shared. It is 427 for `PowerProductRelease`, 389 for `Readout`, 374
for `UnlookPhaseup` and 366 for `ChainUnlookup`. So validation comes from the post-patch
canonical build. No private compile was started; formalrv-54 is holding its own as well.

Declarations that use a changed field (scan of the whole tree):
- GE `Readout/Outcomes`: `HoareExpMeasureRow`, `HoareExpMeasureDischarge`, `HoareReadoutRow`,
  `HoareReadoutDischarge`, `HoareReadoutAdmission`, `ReadoutOutcomes` and `Readout`.
- GE `Contracts/HoareContractChainMeasured`.
- GE `Arithmetic/PhaseProducts/PowerProductRelease`.
- GE `Lookup/UnlookPhaseup` and `Lookup/ChainUnlookup`.
- CainXu2026 `HoareExpMeasureTransport` and `HoareUnlookupRows`. Their owner stages these.
- Shared `Audit/Semantic/Shared/Readout/Outcomes/ExpMeasureOutcomes.lean` (`geEMReq.outcomes`),
  which is the coordinator's.

The Resource branch (`Bindings`, `Leaves`, `Composites`, `Chain`) reads only `.resource`
through `specCostOK`. It needs a rebuild but no edit. Gidney2025's `releaseReq` binds its own
`.prog`.

Interface agreed with formalrv-54 (names kept, signatures as below):
- `HoareExpMeasureRow`:
  - Unchanged statements: `RowCtx` (its `rbase` field stays `0` and serves only the
    variable lookups), `measCtx`, `rowCtx_measCtx`, `binders_pin`, `assumes_pin`,
    `ensures_pin`, `extent` and `expMeasCom`.
  - `requires_pin` gains `recBase + numMults*wExp ≤ cb` as its last conjunct.
  - `cbBand` keeps its name and becomes the relative band
    `c[cb - (recBase + numMults*wExp), cb + numMults*wExp - (recBase + numMults*wExp))`.
  - `hrow_of_parsed` keeps its conclusion. Its `hrow` family moves to
    `{ cm with rbase := v "recBase" + v "numMults" * v "wExp" }`.
  - `terminal_event_at_measCtx` and `terminal_cleanup_at_measCtx`: `hmeas` moves to
    `{ measCtx c v with rbase := … }`.
- `HoareExpMeasureDischarge`: `row_support`, `block`, `geometry_of_row` and `Gadget.*` keep
  their statements. `row_semantic` and `semantic_rows` take
  `hcm : RowCtx v { cm with rbase := 0 } slot` and
  `hrb : cm.recBase = v "recBase" + v "numMults" * v "wExp"`; the checked form is `repairedem2`.
- `HoareContractChainMeasured`: `hmeas` and `hreadout` move to the declared-width contexts.
  `canonical_program_semantic_row_from_proved_contracts` keeps its statement.
- Unlookup rows: `UnlookupFull3` moves to namespace
  `FormalRV.Audit.GidneyEkera2021.UnlookupSemantic`. Sections 1–5 go into `UnlookPhaseup.lean`
  and sections 6–7 into `ChainUnlookup.lean`. `newUPP`/`newUNL` become the existing
  `geUppReq`/`geUnlookupReq`, `newPre`/`newUnlPre` become the existing `uppPre`/`unlPre` (now
  with the record band), and `newReq` becomes `uppReq`. `unl_*`/`upp_*` pins keep their names;
  `*_qWidth` becomes `cb`.
- `ge2021Unlookup_from_chain` is planned for removal. `unl_semantic_rows` subsumes it, and
  CainXu2026's `HoareUnlookupRows` (its only outside user) is switching. Flag it if
  FullChainValidation names it.

## 3c. Production install of the full-state proofs (September 25, plan A)

**Installed and built.** The 36 full-state rows are now production modules:
`FormalRV/Audit/GidneyEkera2021/Semantic/FullState/{Core,Arithmetic,Preparation,Lookup,ModExp,Readout,Top}/`,
78 modules with a `README.md` in each folder. They form one import chain in the checked order
(`compiler/_scratch/ge2021-fullstate-20260924/stage_production.py`; per-module sha256 in
`staged/manifest.json`). Namespaces are unchanged (`GEWordContract`, `GEFullStatePilot`, and
CainXu2026's `CxIQFT` for the ideal inverse QFT parts placed here). The last module is
`…FullState.Top.Final` (`top_semantic`).
- Build: `scripts/build/build_hoare.py --source-directory
  FormalRV/Audit/GidneyEkera2021/Semantic/Inputs/FullState --target
  FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.Final`, run while no other build was
  running: "Build completed successfully (4183 jobs)", exit 0. The build log
  (`prodbuild1.log`, sha `befcfea9…`) shows 300 verifier accepts over the new modules and
  `GenvCongr`, 0 errors, and axioms at most `propext`, `Quot.sound`, `Classical.choice`. It also
  refreshed the existing `ChainIdealIQFT` binding (the script's conservative choice: its
  docstring cites an unresolvable source path), with its sources unchanged.
- The modules read the proposed source from a byte-identical copy,
  `Semantic/Inputs/FullState/GE2021.prog` and `GE2021.shared.prog` (sha `07b53637…`,
  `eb4c22af…`). The authored root `GE2021.prog` is **not** changed yet: 34 production modules
  read it, 23 of them inside the new modules' import closure, with about 600 downstream modules
  (342 Gidney2025, 156 GE2021, 87 CainXu2026, 17 shared). Switching the root source is the next,
  separately coordinated step. At that step the old-spec readers are retired, the new modules
  read the root source, and the copy under `Inputs/FullState` is deleted.
- Shared core placed by its owner, CainXu2026: `FormalRV/QParamSpec/GenvCongr.lean` (sha
  `52628c75…`).
- Port to the current tree: the parts had been checked against the archived September 21 cache.
  Against the current `.lake`, the only change needed was `GExpr.eval` → `nexpr_eval` in six
  `simp` lists (`GExpr.eval` is now a term macro). A read-only pre-check (`check_staged.py`,
  logs `head-h4`, `head-h5`) passed all 78 modules before the install.
- `check_audit_layout.py` fails only on the known missing `Shor_LP2.qppm` binding.

**Rows under the new rules: 36 of 36 authored specs (100%)**, the two uncalled ones included:
`holdCtrl` (`Arithmetic/HoldCtrl`, its own `X` gate) and `mulInPlaceConst`
(`Arithmetic/MulInPlace`, from its three callees' rows through `mul_inplace_tail`, shared with
`mulFromLowConst`). Both specs moved to the full-state form (`edit_small_specs.py`); `requires`,
`outcomes` and `resource` are unchanged.

**Remaining.** Done in §3d: the authored source is switched and the old-spec readers are
retired.

## 3d. Step B: the authored source switched to the full-state specs (September 25)

**Status.** Applied and validated in the production build. `GE2021.prog` and
`GE2021.shared.prog` are the full-state source; every GE2021 row is proved against it
(36 of 36, 100%), and `top_semantic` is accepted in the production build (targeted build
`build-t5.log`: `FullState.Top.Final`, 4183 jobs, exit 0).

**What changed** (all staged in `compiler/_scratch/ge2021-stepB-20260925/`, applied by
`apply.py` guarded by each original's sha256, originals kept in `applied-backup*/`):
- Set 1 (16:13; 117 files replaced, 3 deleted):
  - `GE2021.prog` and `GE2021.shared.prog` are the checked full-state proposal (`.prog`
    keeps its LF endings). The copy under `Semantic/Inputs/FullState/` is deleted; the 34
    `FullState` bindings, the folder READMEs and the inputs index point at the root source.
  - `FullState/Lookup/MaskedPhase`: `mpfPhaseBody_value` takes any define table with this
    `bit`; `mpf_blockOf`/`mpf_rowActionOf` give the masked grid's row and action for any
    full-state phase row whose phase evaluates to the grid's sign. `mpf_block`/`mpf_rowAction`
    are their instances, statements unchanged.
  - Gidney2025 (the user chose to move it to full state; its worker was paused at the user's
    request while this was prepared): `spec maskedPhaseFlips` in `Gidney2025.prog` is
    full-state with the phase written inline; `requires`, `outcomes` and the gadget are
    unchanged. The inline phase keeps the row at fuel `F + 1`, which its callers use.
    `HoareMaskedPhaseConsume` proves `source_row`, `row_on_superposition` and `parsed_block`
    (moved from the shared contract, namespace kept) from that parsed row through
    `mpf_blockOf`/`mpf_rowActionOf`, statements unchanged, so no Gidney2025 caller changed.
    `TransplantedLeafSpecs` loses the GE2021 spec bindings and the three lemmas comparing them.
  - The shared masked-phase contract is deleted (Gidney2025 part moved; CainXu2026 part deleted
    by agreement with formalrv-54); its two importers import Gidney2025's
    `HoareMaskedPhaseConsume`. The CainXu2026 part of the shared power-product contract is
    deleted. `QParamSpec/Hoare/README.md` index rows updated.
  - Old-spec declarations the switch breaks, removed by a read-only plan (`strip-plan.json`,
    312 declarations in 67 modules): the source readers' failures from a dry run against the
    new source, and every declaration using one, found in the compiled environment with
    Gidney2025's three re-proved adapters counted as healed.
- Sets 3 to 11 (17:38 to 21:34): the build found two things a reader dry run cannot see.
  - Value pins in non-reader modules: `rfl`/`decide` facts about a reader's parsed spec. They
    were removed round by round with `strip.py`, each module checked by elaboration against the
    compiled tree, refusing to remove anything the `FullState` dependency trace uses: 153
    declarations in 29 GE2021 modules plus the shared `ExpMeasureOutcomes`, all old-spec
    machinery (writer extraction from the old lookup-add/mod-exp columns, readout and
    exp-measure pins, coset/Hadamard coherent rows, the old contract chain's handoffs).
  - A mapping defect in the plan: an error on a `#verify_clean` line had been attributed to the
    declaration above it, which stripped 7 correct declarations and their dependents. Set 3
    restored 50 GE2021 declarations from the originals; the builds decided which hold.
  - One missed caller of the generalized `mpfPhaseBody_value` (`FullState/Lookup/UnlookPhaseupRow`,
    one line).
  In total about 415 old-spec declarations are removed; 136 files are touched (119 GE2021,
  4 Gidney2025, 8 CainXu2026 legacy modules, 5 shared/other). No `FullState` declaration and no
  Gidney2025 declaration other than the transplant lemmas was removed.

**Checks** (logs `build-b1.log` to `build-b6.log`, `build-t1.log` to `build-t5.log`;
classification `build-b6.classified.json` by `classify.py`):
- 299 `FullState` gates accepted, `top_semantic`, `em_semantic`, `ro_semantic` and the new
  `mpf_blockOf`/`mpf_rowActionOf` among them; axioms at most `propext`, `Quot.sound`,
  `Classical.choice`. The only rejection is the verifier's own negative self-test.
- Gidney2025's `HoareMaskedPhaseConsume` (5 gates) and the loop modules consuming it
  (875 gates, `vent_fold`, `products_vents_releases_family` among them) accepted.
- Final full build `b6` (46 targets, exit 1): no GE2021 module fails except `QppmBindings`.
  The 28 failures are:
  - 17 independent of step B (their import closure has no step-B change and no GE2021/Gidney2025
    source reader): other tasks' in-progress `QParamSpecPPM`/`Compile` work and the examples
    built on it, and CainXu2026's stage-1 legacy breakage;
  - 4 CainXu2026 legacy modules and `HoarePreparationContracts`/`HoareIQFTContract`, removed by
    formalrv-54's stage 2+3 install;
  - 5 reached by step B's closure but not caused by it, each checked by hand: `QppmBindings`
    (its `.qppm` reader, other work, rejects the unchanged stored `GE2021.qppm`),
    Gidney2025 `ResourceWitness`/`ResourceWitnessApproxSum` (pure cost arithmetic; step B changed
    no cost, define or resource clause), Gidney2025 `HoareLoop4ConditionalGraphRows` (two
    theorems removed at 12:55 by the Gidney2025 worker, their `#verify_clean` lines left), and
    `Examples/SourcePasses/Audit` (missing `.qppm` inputs).

**Generated stage.** `GE2021.qppm` is regenerated at the user's request, by
`compiler/_scratch/ge2021-stepB-20260925/regen_qppm.py` (`progc --write --force GE2021`, which
round-trips the text through the compiler's `.qppm` reader; result in `regen.json`):
- Before the switch both the committed compiler build and a fresh working-tree build
  (`compiler/_build_stepB_ge2021`) reproduced the stored file byte for byte.
- The regenerated file (sha `a3a29377…`, was `2597bc8c…`) equals the reviewed preview byte for
  byte and changes only `spec` and `define` text: 35 of 36 specs, 23 new defines, 0 of 35 gadgets.
  The `.qec` compiled from it is byte-identical to the one from the stored file.
- `scripts/check_paper_generation.py` (`paper-generation-after.json`): GE2021 `OK`, CainXu2026
  `OK`, fresh generation `PASS`. Gidney2025 `DIFFERS` and the GE2021 `.qec` comparison `DIFFERS`
  exactly as before step B (`paper-generation-before.json`): Gidney2025's from its own
  `powerProductRelease` edit, left to Gidney2025.
- Its seven Lean readers were re-elaborated (traces removed as `build_hoare.py` does, which does
  not list `production_unit`): `ConstPrepData` and `PowerProductData` build against it. The
  three failures (`QppmBindings`, `QParamSpecPPM.ResourceExpressions`, `GeneratedConstPrepCorpus`)
  are the same as before the regeneration and belong to other in-progress work: every spec of
  both the old and the new file has a `resource` clause.

## 3e. Step C: GE2021 legacy code removed (September 26)

**Rule.** A GE2021 declaration outside `Semantic/FullState` and `Resource` is kept only if
something uses it. The roots are GE2021's `FullState` and `Resource` and every declaration of every
module that imports GE2021. Uses are followed through types and values in the compiled environment
(`stepC/reach_body.lean`, 612 modules loaded; private declarations under their user names), plus
three textual safeguards: names mentioned by a GE2021 importer that could not be loaded (24
modules); names in an explicit `open Ns (…)` list of another paper's file; names in the text that
survives a strip (tactic scripts can name a declaration that never reaches the proof term). A module
with nothing kept is deleted; importers of a deleted module get its surviving imports instead, and
dead `open`s are pruned.

**Applied** (`apply.py --set C`, then `--set D`; originals in `applied-backupC/`):
- 36 GE2021 modules deleted (275 declarations) and 914 unused declarations stripped from 73 more:
  the old-spec proof system superseded by `FullState` (old contract chain, readout/exp-measure
  discharges, old lookup-add and mod-exp writers, validation regressions).
- Outside GE2021 only import lines and dead `open`s changed: 4 CainXu2026 files (agreed with
  formalrv-54) and 4 shared files. No Gidney2025 file was touched.
- README index entries of deleted modules removed.

**Checks.** Builds `build-c3.log` and `build-c4.log` over the 33 leaves downstream of the change:
`top_semantic` and CainXu2026's `cx_top_semantic` accepted. The only failures are the four present
before step C (`QppmBindings`, `CompositionRuleHasTeeth`, `UniformOutcomes`, Gidney2025's
`HoareLoop4ConditionalGraphRows`). A check against the originals confirms that no kept declaration
lost or gained a `set_option`/`omit`/`include … in` modifier. `check_audit_layout.py`: only the
known `Shor_LP2.qppm` binding.

**How it was reached.** Two earlier applies were undone byte for byte (`--undo`) after their
builds showed over-stripping: first private declarations and other papers' `open` lists were not
counted, then names used only in tactic text. The compiled tree was rebuilt from the restored
sources before the analysis was rerun. A stray modifier line (`omit … in`) left by a strip broke one
module (`HoareSegCohRow`), repaired by set D.

## 3f. Step D: oblivious carry runways switched on at the top level (September 26, in scratch)

The canonical program runs its modular arithmetic on one runway piece (`gSep = pieceLen = bits`).
Step D switches the source to the paper's multi-piece oblivious carry runways. The staged source
and every proof live in `compiler/_scratch/ge2021-runway-20260926` (`GE2021.shared.prog`,
`lean/GERunway/*.lean`, built with `lean/mk.py`). Approximate QFT and the classical post-processing
are out of scope, as agreed with the user.

**New gadgets, all with parsed rows proved from their callees' specs:** `geSubRunway`,
`geShiftUp`, `geInsertRunway`, `geInsertRunways`, `gePrepareRunways` (coset preparation, then
runway insertion), `geFoldOne`, `geUnfoldOne`, `geFoldRunways`, `geUnfoldRunways`,
`geCopyFoldedWindow`.

**Changed rows, proved in scratch from the parsed bodies:**
- `gLaRwAtLoaded`: the multiplicand window is `vwWindow` of the folded source (`LoadedCall2Rw`).
- `gMultiplyAddRwLoaded`: fold, the window loop, unfold (`MulAddRwCall2`). The unfold's spec admits
  the folded images, so the chain uses the new `PairAction.afterImg` (`PairAfter`). Its output is
  the source define `rwPassSum` of the virtual word `vwWord`.
- `gMultiplicationRwLoaded` (`MulRwCall`) and `gModExpIdealLoaded` (`ModExpRwCall`), with the
  source defines `rwMulP`, `rwMulW`, `rwModStep` and `rwModState`.

**Mathematics proved:** the runway encoding is a bijection (`RwDecode`); one multiplication maps
good cosets to cosets (`RwPass.mult_coset`); the bad-index count (`RwCount.count_bad`); support
discrepancy under injective steps (`RwSupport`); the virtual word decodes the register
(`RwVirtual.vw_decode`); a window of the folded register is the source's `vwWord` window
(`RwWindow.vwWindow_fold`).

**Top row, proved in scratch (September 26).** `TopRwFinal.rw_top_semantic` proves the staged
`ge2021Ideal` row: `SemanticAt` for its parsed `requires`/`assumes`/`ensures`/`outcomes`, at the
lowering of the parsed staged program. Its outcome is Pr ≥ 1/16. Axioms are `propext`,
`Classical.choice` and `Quot.sound` only. The modules:
- `RwError`, `RwVector`: the support-difference bound and the vector error
  `‖act − ideal‖² ≤ 2·(2·nM·(P·nW + 2))/2^cm`, with both families normalised.
- `TopRwVec`: the ideal family is `rwIdealKet` (`rw_ideal_eq`, through the production
  `logicalResidue_packed`), and the vector-level 1/16 bound (`rw_pure_selected_ge_sixteenth`).
- `TopBind`: the unchanged callees (`hadamards`, `gIdealIQFT`, `gExpAllMeasure`, `readout`) are
  transported to the staged tables.
- `TopRwPrefix`, `TopRwChain`: the two runway preparations, the Hadamards and `X(ctrl)`, then the
  mod-exp, inverse-QFT and measuring rows, each through its row's action only.
- `TopRwTable`, `TopRwReq`: the staged `geTableValue` evaluated, and every conjunct of the staged
  top `requires` decoded.
- `TopRwProg`: the parsed staged program, the widened `ensures` as cells, and the outcome event.
- `TopRwBound`, `TopRwFinal`: the bound from the decoded `requires`, and the packaged row.

**Resource columns, proved in scratch (September 26).** The `PENDING.md` corrections are applied
to the staged `resource` lines of `gLaRwAtLoaded`, `gMultiplyAddRwLoaded` and
`gMultiplicationRwLoaded`. After the edit, all 54 semantic scratch modules rebuilt cleanly. The
resource files are `ResRw1`–`ResRw9`, and each column is a `SpecCost`: the elaborated staged call
prices to a cost, and the parsed `resource` line evaluates to that cost. The columns:
- the ten new gadgets;
- the four changed chain gadgets (`gLaRwAtLoaded`, `gMultiplyAddRwLoaded`,
  `gMultiplicationRwLoaded`, `gModExpIdealLoaded`);
- the top program `ge2021Ideal` (`rw_top_R_count_parsed_holds`). Its circuit half is proved at
  every parameter point, through the symbolic program lowering (`stProg_elab`); production proves
  that half at one point only.

The staged `min(wMul, vwWidth − k·wMul)` subtracts without truncation, so the window columns carry
`k·wMul ≤ vwWidth`. In the chain columns this is `(numWinMul − 1)·wMul ≤ vwWidth`, which the
`numWinMul = ceilDiv(vwWidth, wMul)` requirement implies.

**Open:**
- the switch of the canonical source to the staged one, with legacy one-piece proofs deleted;
- regeneration, validation, and wrapping the scratch lines that are over 100 characters.

## 3g. Step E: the runway source installed (September 27)

The canonical GE2021 source is now the multi-piece runway source of §3f, and the legacy one-piece
proofs are removed. This closes the two open items of §3f. Staging, the dead-code pass and the
full check ran in `compiler/_scratch/ge2021-runway-20260926/switch` (`stage.py`, `reach.py`,
`verify.py`, `apply.py`). The apply (04:50) keeps byte-exact originals in `applied-backup/`;
`apply.py --undo` restores them.

**Source and artifact.** `GE2021.shared.prog` is the staged runway source; `GE2021.prog` is
unchanged. `GE2021.qppm` was regenerated by `progc` from it and has 45 gadgets. At 06:17
formalrv-a5 regenerated its four spec-suffix lines with the current emitter
(`within ||Tr_anc(.)||_1 <= E`, `Pr[…] ≥ 1/16 - E`); no gadget or program line changed.

**Proofs installed (64 modules).**
- `Semantic/FullState/Runway/*`, `Lookup/*Rw*`, `ModExp/*Rw*`, `Top/TopRw*`: the ten new gadgets and
  the four changed chain rows, proved from their callees' specs, and the top row
  `GERunway.rw_top_semantic` (Pr ≥ 1/16).
- `Top/TopRwReqExact`: `rw_requires_of_req`, the converse of `rw_req_of_requires`. The decoding
  drops only `0 < gInv`, `gInv < N` and `N < 2^W`; with those three it is exact.
- `Resource/Logical/Runway/*`: the resource columns of §3f.
- `Semantic/Validation/MultiPieceRegression`: a two-piece point (`bits = 52`, `gSep = 26`,
  `cm = 24`, `N = 53654387 · 61972717`, `g = 2`) at which the parsed top `requires` holds
  (`requires_holds`). The order of 2 modulo `N`, `17139732091404`, is certified from its prime
  factors (`order_two`). So the top row is not vacuous where the runways are actually inserted.
  `TableContractRegression` is the one-piece point of the same source.

**Legacy removed.** 18 GE2021 modules deleted (92 declarations) and 411 declarations stripped from
58 more, by the rule of §3e. Two safeguards were corrected:
- A selective `open Ns (a b)` makes only `a` and `b` resolvable. It had been read as opening all
  of `Ns`, which kept 65 dead names.
- Blank lines are normalised only in a file something was removed from.

**Outside GE2021.**
- CainXu2026 `FullState/ModExp/{MultiplyAdd, Multiplication, ModExp}` (agreed with formalrv-87):
  - Each row is now proved at CainXu's own define table `cxNewDefs`.
  - The one-piece `geModStep`/`geModState`/multiplication value lemmas they had read from GE2021
    are evaluated there.
  - The rows' statements, names and namespaces are unchanged.
- Five more CainXu2026 files, plus `HoareSuccessTables`, changed only in imports and dead `open`s.
  `Semantic/Shared/Composition/Hoare.lean` changed only in import lines. Originals are backed up in
  `compiler/_scratch/ge-runway-cx-backup` with `SHA256SUMS`.
- GE2021 `Semantic/Compilation` (formalrv-a5's files, agreed):
  - `artifact_gadget_count = 45`, and the two pins re-checked on the new artifact.
  - `artifact_meets_spec` now composes `rw_top_semantic` (fuel `+50`), plus the matching README
    lines.
  - a5's `Admission/*`, `EndToEnd` and `ArtifactMeetsSpecCT` were written against the 35-gadget
    artifact; a5 ports them.

**Checks.**
- Scratch compile of the whole staged tree (`verify.py v9`, 324 modules): 317 ok. The seven that
  are not:
  - `QppmBindings` and its 2 dependents, failing before the switch;
  - a5's `Admission.ModExp`, with `Admission.Top` and `EndToEnd` blocked behind it;
  - `Semantic/Shared/Composition/Hoare`, whose Gidney2025 import `HoareLoop4ProductGraphRows` has
    no olean in the shared cache (formalrv-db's aggregate rebuild).
- The layout check then found one stale import the shadow had hidden: `MulAddRwRow` imported the
  deleted `MultiplyAddReq` through its mirrored production olean. It now imports `MultiplyAddCall`
  and compiles without the deleted module. `verify.py` now drops deleted modules' oleans, and
  `stage.py` refuses a promoted file that imports a deleted module.
- Production build (`scripts/build/build_hoare.py --source-directory FormalRV/Audit/GidneyEkera2021`,
  29 leaf targets, 57 source bindings refreshed): `Build completed successfully (4857 jobs)`, with
  5212 verifier acceptances, no rejection and no `sorry`. Accepted there, each with `propext`,
  `Quot.sound` and `Classical.choice` only:
  - `rw_top_semantic`, `rw_requires_of_req`, `MultiPieceRegression.requires_holds`;
  - both `artifact_meets_spec` (GE2021 and CainXu2026);
  - `cx_top_semantic`, `emx_semantic`.
- `progc --check GE2021` is `OK`, before and after a5's suffix update.
- `check_paper_generation.py --compiler compiler/_build/default/bin/main.exe`: GidneyEkera2021
  and CainXu2026 `OK`, Gidney2025 `DIFFERS` (its own source changed), fresh generation `PASS`.
  The script's default compiler (`_build_resource_audit_fast`, September 19) refuses both the old
  and the new artifact at `hadamards` (`m[6*i]` may alias). The stored
  `Resource/PaperInputs/GE2021/program.qec` differs from a fresh preparation; it differed before
  the switch as well.
- `check_audit_layout.py`: only the known `Shor_LP2.qppm` binding.
- `Semantic/Shared/Composition/Hoare` (import lines changed here) compiled in formalrv-db's
  Gidney aggregate build at 06:47 (4897 jobs, exit 0), with no GE2021 import error.
- One reader was outside both scopes, which followed imports only:
  `Semantic/Shared/Composition/TableLayout` reads `Semantic/Inputs/GE2021.readout_resource.prog`,
  which `use`s the shared source. Its cached `geTop` was still the pre-switch spec. formalrv-db
  checked it against the current sources and refreshed it (`build_hoare.py --target TableLayout`).
  A later scope must also include every module that reads a GE2021 source file.

**Follow-ups.**
- formalrv-f7's three layout requests (resource audit on the paper board). None is in this switch:
  - one lookup-output area shared by both targets;
  - `acc`/`add` scoped inside the preparation instead of permanent wires;
  - classical records for the measured exponent bits.
- Done by formalrv-a5 on September 27 (reported: accepted with the standard axioms, compiled with
  `lake env lean -o`, not yet by a lake build): `Compilation/Admission/*` for the multi-piece
  layout and the ten runway gadgets (new `Runways.lean`), `main_admitted` from
  `GERunway.RwTopReq`, `EndToEnd` through `rw_req_of_requires` and `rw_top_semantic`, and a new
  `PrintedSpec.lean` (`artifact_meets_printed_spec`) for the `.qppm`'s own `spec program:` row.
- `Resource/PaperInputs/GE2021/program.qec` regenerated from the new artifact by its pipeline.

## 3h. Step F: one lookup-output area, measure-and-reset (September 27)

formalrv-f7's three layout requests from the resource audit (§3g follow-ups), switched together
(user decision, 2026-09-27). Work, staging and checks in
`compiler/_scratch/ge2021-layout-20260927/switch`.

**Source (`GE2021.shared.prog`).**
- One lookup-output area `outBase` of `outWidth(bits, gSep, pieceLen) = pieceCount·(pieceLen + 1)`,
  shared by every lookup-add. Registers shrink to `regWidth = pieceCount·(pieceLen + 1)`: `P·L`
  data wires and `P` carry slots. The fold carry of boundary `p` is at `R + P·L + p`; the fold
  scratch sits in the output area. `gRunwayAdd`, `gLaRunwayAt`, `gLaRwAtLoaded`,
  `gMultiplyAddRwLoaded`, `gMultiplicationRwLoaded`, `gModExpIdealLoaded`, `geFoldRunways`,
  `geUnfoldRunways` take `outBase`; `vwPos` and `geCopyFoldedWindow` read the carry slots.
- The preparations use `acc = outBase`; `addBase` is any band in `[outBase + bits + cm, ctrl)`.
- No `recBase`. `gExpAllMeasure(wExp, expWire, numMults, cb)` measures each exponent wire into
  `c[cb + g]` and resets it (`X` when the record is set). Its `ensures` clears the band and writes
  the records; its `outcomes` reads `c[cb − (expWire + n), cb + n − (expWire + n)) = getReg(z,
  expWire, n)` with probability 1. Resource: `clifford numMults·wExp` (was `2·`).
- Top: `ge2021Layout(…, outBase, addBase, addrZone, expWire, ctrl, …)`; `ensures` clears the
  exponent band, the zones and the output area; resource `clifford` ends in `numMults·wExp`,
  `qubits 2·regWidth + outWidth + numWinMul·zoneStride + numMults·wExp + 1`.
- `GE2021.qppm` regenerated by `progc` (45 gadgets) with the compiler built at 12:52, which
  also prints the `noise` block and the `(1 + pL)^(N_L)·(1 + pT)^(N_T) − 1` term of the top
  `within`/`outcomes` lines; the production artifact already had both (regenerated at 11:41).

**Proofs (every changed row re-proved against its callees' specs).**
- Generic word lemmas take the output base `ob`; CainXu's one-piece instances use
  `ob = target + P·L`. The five word families' value lemmas (`la`, `lw`, `ma`, `mul`, `me`) are
  stated over any define table agreeing with GE2021's on their defines (`laBuild`, `lwBuild`,
  `meBuild`); the GE2021 names are those lemmas at `newDefs`.
- Runway, lookup, mod-exp (`*Rw*`) and readout rows; the measure-and-reset row `newEM`
  (`ExpMeasureRow`, `ExpMeasureSemantic.er_semantic`); the top chain `rw_top_chain` (records by
  `rw_meas`, no copy band), `RwTopReq`/`rw_requires_of_req`, `rw_ensures_iff_cells` and
  `rw_top_semantic` (statement unchanged).
- Fold frame lemmas now take `n ≤ P − 1` (the loop's range): with `P` carry slots the
  `n = P` case would write past the register.
- `HoareContractChain.BandGeometry` (used only by CainXu) moved to CainXu.
- Unused after the switch, removed: `rwSumS_succ`, `rwSumS_lt` (`WordContract`),
  `getRegN_zero_of_sub` (`FoldRunways`), `laClrEc_value` and its one user `laClrE_value`
  (`LookupAddRow`); the `*_value` wrappers of the generalised lemmas that nothing called
  (`rla_value`, `lwQEc_value`, `maClrEc_value`, `maPreEc_value`, `mulPreEc_value`,
  `mePreEc_value`, `meHI_valueC`). `ROGeomS` lost its unused `numMults` argument and `erQN_bit`
  its unused hypothesis.

**Resource.** The Runway columns take the new argument lists; `TopColumn` evaluates the new
`resource` line (`readout` width `P·(L+1)`). `Gadgets/Program.lean`'s closed form: clifford
`nm·weV` (was `2·nm·weV`); the historical point moves to the new layout (clifford 1933, meas 162).

**Fixtures.** `MultiPieceRegression` (two pieces) and `TableContractRegression` (one piece) move
to layouts meeting the new clause; `recSlots` and `dim` recomputed from the parsed defines.

**CainXu2026 (formalrv-87, option A and E1).** Every CainXu row that read GE2021's table is
proved at CainXu's own `cxNewDefs`; row statements, names, namespaces, imports and program text
are unchanged (local aliases keep the old word meanings). `cxExpMeasure`'s row (records copied
to `recBase`) is restated in CainXu's `Readout/ExpMeasure.lean`. The transport helpers the port
left unused are removed (`CxME.toCxE`, `mexDefs`, `mex_agree`, `mex_closed`, `CxLA.lax_agree`,
`lax_closed`).

**GE2021 `Semantic/Compilation` (formalrv-a5).** a5 ported `Admission/*`, `EndToEnd` and
`PrintedSpec` (with pins for the artifact's noise block) against the staged switch; they are
staged and checked with it.

The `gExpAllMeasure` row of the §3b table describes the `recBase` version and is superseded here.

**Checks.**
- Scratch compile of the whole staged tree (`verify.py v1`, 338 modules: every GE2021 module, its
  47 importers, the 11 modules outside GE2021 that read a GE2021 source file — `TableLayout`,
  `SemanticEnforcement`, `SourceSpecs`, `IndexedBandChecks`, `TransplantedLeafSpecs` and six in
  `CompilationApproximation_2026_09_05` — and the 54 CainXu2026 modules above a changed one):
  333 ok. The five that are not failed before the switch as well:
  - `QppmBindings` (unknown `all_body_bindings`, `selected_body_declared`) and its 2 dependents;
  - `ShorLegacyResources` (`GeneratedConstPrepCorpus` has no olean in the cache) and
    `EkeraHierarchyRows` behind it.
- 1036 verifier acceptances; the 3 rejections are all in `QppmBindings`; no `sorry`. Accepted
  with `propext`, `Quot.sound` and `Classical.choice` only: `rw_top_semantic`,
  `rw_requires_of_req`, `er_semantic`, both `requires_holds` (`MultiPieceRegression`,
  `TableContractRegression`), both `artifact_meets_spec` and both `artifact_meets_printed_spec`
  (GE2021 and CainXu2026), `cx_top_semantic`, `emx_semantic`.
- `#print axioms` for `CxEM.emx_semantic` and `CxTop.cx_top_semantic`: identical before and after
  (`[propext, Classical.choice, Quot.sound]`).
- No new warning on a changed line, except `ROGeom`'s unused `numMults`, kept so CainXu2026's
  statements stay unchanged.
- `progc --check GE2021`: `OK` (2751 lines), compiler built at 12:52.
- Applied at 16:10 (89 files; byte-exact originals in the switch's `applied-backup/`,
  `apply.py --undo`). `check_paper_generation.py --compiler compiler/_build/default/bin/main.exe`:
  GidneyEkera2021 and CainXu2026 `OK`, fresh generation `PASS` (Gidney2025 and the stored
  `program.qec` differ as before). `check_audit_layout.py`: only the known `Shor_LP2.qppm`
  binding.
- Production build (`scripts/build/build_hoare.py --source-directory FormalRV/Audit/GidneyEkera2021`,
  38 leaf targets including `TableLayout`, `SemanticEnforcement`, `IndexedBandChecks`,
  `SourceSpecs`; 58 source bindings refreshed; 16:12–19:22): 4950 of 4952 jobs, no verifier
  rejection. The two failures, GE2021 and CainXu2026 `Compilation/PrintedSpec`, come from a
  change made during the build: between 18:34 and 18:38 `progc.ml` stopped printing the per-gadget
  `verify …` clauses, every `.qppm` was regenerated, and `CompilationChecks`, `CheckedCompilation`
  and both `PrintedSpec` were edited; the build had compiled `CompilationChecks` from its earlier
  text. The regenerated `GE2021.qppm` equals the applied one without those clause lines.

## 3i. Step G: Gidney's RSA-2048 point, straddling and partial windows (September 27)

The user asked for Gidney's own parameters ("use the same parameter he use") and chose to extend
the program rather than record the gap (user decision, 2026-09-27). Work, staging and checks in
`compiler/_scratch/ge2021-paperpoint-20260927`.

**The point.** From `Library/1905.09749/source/anc/estimate_costs.py` (`eh_rsa`, the optimizer at
n = 2048, gate error 1e-3): δ = 20, m = 1023, ℓ = 1003, n_e = m + 2ℓ = 3029, exp_window =
mul_window = 5, runway_sep = 1024, padding 38. In program parameters: `bits = 2048`,
`gSep = 1024`, `cm = 38`, `wExp = wMul = 5`, `ehM = 1023`, `ehL = 1003`, `nA = ehL + ehM = 2026`,
`numMults = ceilDiv(nA + ehL, wExp) = 606`. The runway top rejected it: `nA % wExp = 0` fails
(2026 = 5·405 + 1) and so does `numMults·wExp − nA = ehL` (3029 = 5·605 + 4). Gidney counts
n_e/w_e windows fractionally; the grouping of the exponent into windows is his free choice.

**Source (`GE2021.shared.prog`, `GE2021.prog`).**
- The window factor is per bit, so a window may straddle the e₁/e₂ split and the last one may be
  partial: `geE1Word(wExp, nA, m, e) = Σ i < wExp . [p < nA] bit(e, i)·2^(nA − 1 − p)` and
  `geE2Word(wExp, nA, nE, m, e) = Σ i < wExp . [nA ≤ p < nE] bit(e, i)·2^(nE − 1 − p)` with
  `p = m·wExp + i`; `geFactor(N, g, gInv, wExp, nA, nE, m, e) = (g^E1·gInv^((N + 1)·E2)) % N`.
  `geExpWord` is gone; `geTableValue` takes `nE` where it took `numMults`. On an aligned window
  the factor is the old one.
- `gIdealIQFT[q: expWire + nE](expWire, nE, nA)`: one `gIdealIQFTRead(1, expWire, p, nA)` per
  exponent bit `p < nE`; its spec is the two-register inverse QFT over widths `nA` and `nE − nA`.
  `gIdealIQFTRead` is unchanged.
- Top: the exponent band stays `numMults·wExp` wires (the lookups read whole windows); only its
  first `nE = nA + ehL` wires are Hadamarded, inverse-transformed and measured
  (`gExpAllMeasure(1, expWire, nA + ehL, cb)`), the rest stay |0⟩. `requires` drops
  `nA % wExp = 0` and replaces `numMults·wExp − nA = ehL` by `numMults = ceilDiv(nA + ehL, wExp)`;
  the table clause reads `geTableValue(…, nA, nA + ehL, …)`; `recSlots` and the readout's record
  base count `nA + ehL` exponent records; the outcome's second word is
  `c[mlc + nA, mlc + nA + ehL)`; the resource line sums the reads over `p < nA + ehL`. `ensures`
  is unchanged (the whole band is |0⟩).
- `GE2021.qppm` regenerated by `progc` (current compiler, 21:24): 2383 lines, 52 differ.

**Proofs.**
- `HoareStraddledExponent` (new): `straddled_register_product_signed` — for any window count `M`
  with `nA + nb ≤ M·w`, the product of the per-bit window factors over the word
  `rev(a) + 2^nA·rev(b)` is the Ekerå–Håstad label `g^a·y^(−b)`; no alignment. The value lemmas
  of `geE1Word`, `geE2Word`, `geFactor` (`StraddleDefs`), `factorS_lt`, `factorS_inverse`.
- `IdealIQFTBitSpec` (new): the per-bit `gIdealIQFT` row from its `gIdealIQFTRead` rows at
  `wExp = 1` (`iqfs_block`, `iqfs_rowAct`); `IdealIQFTRow`, `ChainIdealIQFT.giqft_lower` and the
  resource `gIdealIQFT_elab_cost`/`gIdealIQFT_R_count_parsed` follow the new body.
- The table: `HoareTableRequires.modularTableClauseNE`/`tableArgsNE`, `TopRwTable.tableRw_value`
  (no alignment premise), `RwTable`/`RwVector`/`RwError` over `nA, nE`.
- Top: `RwTopReq` has `nMc` in place of `align`/`width`; `TopRwVec.rw_pure_selected_ge_sixteenth`
  takes `(ℓ + m) + ℓ ≤ nM·wE`; `rw_top_chain` carries the `nE` measured wires and the band's idle
  rest as scratch cells (`RwTopGeom` charges `nE` record slots); `TopRwBound.rw_top_bound`,
  `TopRwFinal.rw_top_semantic` (statement unchanged) with `zeroBandCells_split` giving the
  unchanged `ensures`. The outcome is `HoareReadoutEvent.eventNE`.
- `HoareModularTableValue`'s aligned-factor lemmas hold in any define table carrying their
  bodies (`OldFactorDefs de`); GE2021 no longer uses them, CainXu2026 does.

**Resource.** `TopColumn` prices statements 2, 5, 6, 7 over `nA + ehL` wires and evaluates the new
`resource` line (`rwTopCost` takes `nA`, `nL`).

**Fixtures.** `MultiPieceRegression`: its point already meets the new clause (29 =
ceilDiv(28 + 1, 1)); table and `nMc`. `TableContractRegression`: clause indices shift by one.

**CainXu2026 (formalrv-67 approved, conditions below).** CainXu no longer parses a GE2021 gadget:
`CxIQFT.cxIQFT_lower` (its own `cxIQFT` lowers to `giqftCom`) gives the top's `giqftCom` pair
action from its own row; `HoareSuccessTables` evaluates its aligned factor defines through
`OldFactorDefs cxDefs` (`rfl`) in place of the GE2021-agreement transport (`factorNames`,
`factor_agree`, `factor_closed` removed). Exported statements unchanged.

**GE2021 `Semantic/Compilation` (formalrv-25).** `Admission/{Contracts,ModExp,Top}` and
`PrintedSpec` ported; the readout's synthesis requests are one per exponent bit
(`Descent/Passes/BitReadoutBudget`, new: `windowCount/windowWeight (nA + ehL) 1 nA`, printed E
`bitBound (ehL + nA)`).

**The Ekerå–Håstad reduction at this point (found by formalrv-25, user decision 2026-09-28).**
The source follows the paper's simplified text (`y = g^(N+1)`, `d = p + q`, requires
`4·N ≤ ehD² ∧ ehD < 2^ehM`), which forces `N < 2^(2·ehM − 2)`: at `ehM = 1023` no 2048-bit modulus
meets the top `requires`, so this switch's theorem is not yet about RSA-2048 at Gidney's point.
The paper's text needs `p + q < 2^m`, i.e. `m ≥ 1025`; its cost script's `m = ⌈n/2⌉ − 1 = 1023`
is right only for Ekerå's actual RSA reduction (ePrint 2017/1122 App. A.2, which main.tex l.498
defers to): `x = g^f(N)`, `f(N) = (N − 1)/2 − 2^(l−1)`, `d = p̃ + q̃ − 2^(l−1) < 2^(l−1)`. The
user chose that reduction; formalrv-25 implements it (with the recoverable-outcome bound) as the
next switch on top of this one, keeping `m = 1023`, `ℓ = 1003` and these windows.

**Checks.**
- Scratch compile of the whole staged tree (`verify.py v1`, 341 modules: 253 GE2021, 47
  importers, 11 outside readers, 54 CainXu2026 above a changed module): 335 ok. The six that are
  not failed before the switch as well or are outside it:
  - `QppmBindings` (unknown `all_body_bindings`, `selected_body_declared`; the identical 58
    errors) and its 2 dependents;
  - `ShorLegacyResources` (`GeneratedConstPrepCorpus` has no olean) and `EkeraHierarchyRows`;
  - `Semantic/Shared/Composition/Hoare` (the aggregate formalrv-03's Gidney2025 install extends
    with four new imports whose oleans its build was producing at mirror time).
- 1066 verifier acceptances; the 3 rejections are all in `QppmBindings`; no `sorry`, `admit`,
  `native_decide` or new axiom in a staged file. Accepted with `propext`, `Quot.sound` and
  `Classical.choice` only: `rw_top_semantic`, `rw_top_chain`, `rw_top_bound`,
  `rw_pure_selected_ge_sixteenth`, `rw_ideal_eq`, `straddled_register_product_signed`,
  `iqfs_rowAct`, both `requires_holds`, `artifact_meets_printed_spec`, `cx_top_semantic`.
- `#print axioms` of `CxTop.cx_top_semantic`, `HoareSuccessTables.table_entries_of_top`,
  `HoareSuccessBound.fourier_success_of_top`, `CxIQFT.cxIQFT_parsedCall`: identical before and
  after (`[propext, Classical.choice, Quot.sound]`), formalrv-67's condition.
- No new warning on a changed line (two lint findings in the verify run, `simp … <;> omega` in
  `PrintedSpec` and an unused simp argument in `MultiPieceRegression`, were fixed and both leaf
  modules rechecked: 0 errors, 0 warnings).
- `progc` (compiler built 21:24): the staged `.qppm` is its output for the staged source, 2383
  lines; the production artifact was `OK` against the production source before the switch.
- Applied at 09:01 on 2026-09-28 (34 replaced, 3 added; byte-exact originals in the switch's
  `applied-backup/`, `apply.py --undo`). After the apply: `progc --check GE2021` line-identical;
  `check_audit_layout.py` only the known `Shor_LP2.qppm` binding;
  `check_paper_generation.py --compiler compiler/_build/default/bin/main.exe`: GidneyEkera2021
  and CainXu2026 `OK`, fresh generation `PASS` (Gidney2025 differs after formalrv-03's source
  edit; the stored `program.qec` differs as before and is regenerated by its owner).
- Production build (`scripts/build/build_hoare.py --source-directory FormalRV/Audit/GidneyEkera2021`,
  the 38 leaf targets of the verified set, run after every other session confirmed no build;
  58 source bindings refreshed; 09:03–11:52): "Build completed successfully (4955 jobs)", exit 0.
  5531 verifier acceptances, 0 rejections, 0 errors; every axiom list in the log is within
  `propext`, `Quot.sound`, `Classical.choice` (no `sorryAx`). Accepted there: `rw_top_semantic`,
  `rw_top_chain`, `rw_pure_selected_ge_sixteenth`, `straddled_register_product_signed`,
  `iqfs_rowAct`, both `requires_holds`, `cxIQFT_lower`, `cx_top_semantic`, and GE2021's and
  CainXu2026's `artifact_meets_printed_spec`. Log `compiler/_scratch/ge2021-paperpoint-20260927/
  prodbuild1.log` (sha256 `1f51f507…`).
- `.qec` (user request, 2026-09-28, 12:49): the current `GE2021.qppm`, which already includes
  formalrv-25's A.2 switch (applied 11:58), lowered at distance 27
  (`prepare_qec.exe <qppm> --code surface --distance 27`): 45 gadgets, 1,047,187 bytes, sha256
  `dd0aeb35…`, comment-free, parsed back by `test/qec_canonical_text --paper`. It is placed at
  the paper root as `GE2021.qec` for review and replaces the stale 2026-09-19
  `Resource/PaperInputs/GE2021/program.qec` (byte-identical; old file snapshotted in the switch
  folder); `check_paper_generation.py` now reports `ge2021_qec_check: PASS`.
- Next on this point: formalrv-25's switch (Ekerå A.2 offset reduction and the recoverable
  outcome), applied on top of this one at 11:58, after which the top `requires` admits RSA-2048
  moduli at `m = 1023`; its checks and build are recorded by formalrv-25.

## 3j. Step H: one address zone (applied October 1, with step I)

formalrv-d5 found (2026-09-29) that `gMultiplyAddRwLoaded` gave each of its `numWinMul` windows
its own address zone at `addrZone + k·zoneStride(wExp, wMul)`. `gLaRwAtLoaded`'s spec assumes its
zone is |0⟩ and ensures it is |0⟩ again, so every window can use the same zone, as the paper
does. Work, staging and checks in `compiler/_scratch/ge2021-onezone-20260929`.

**Source (`GE2021.shared.prog`; script `edits/prog_onezone.py`, every substitution counted).**
- The eight zone addresses in `gMultiplyAddRwLoaded`'s body and the five `zoneBase(…)` uses are
  `addrZone`; `define zoneBase` is gone.
- The zone band is `zoneStride(wExp, wMul)` wires (was `numWinMul·zoneStride`): the nine
  `setReg` bands, the four layout bounds, the top `ensures` and the `resource` qubit line.
- `ge2021Layout` drops its `numWinMul` parameter (definition and call).
- `GE2021.qppm` regenerated by `progc` (2387 lines).

**Effect at Gidney's point** (`wExp = wMul = 5`, `numWinMul = 418`, `zoneStride = 84`): `ctrl`
goes from 44,520 to 9,492, so the logical data qubits go from 44,521 to 9,493 and, at distance 27
(729 physical qubits each), from 32,455,809 to 6,920,397.

**Proofs.**
- `LoadedRow`: the zone words take the zone expression (`lwClrZc`, `lwPreZc`, `lwQZc`, argument
  `Zb`) and their value lemmas its value. GE2021's own words (`lwClrE`, `lwPreE`) read the zone at
  `addrZone`. The per-window instances `lwPreEc`/`lwQEc` stay for CainXu2026 and are evaluated in
  any define table carrying `zoneBase` (`ZoneBaseDefs de`). `lwBuild` no longer lists `zoneBase`.
- `LoadedRowRw`, `LoadedCallRw`, `LoadedCall2Rw`: the rwLA row at zone `az`.
- The ten ModExp `Rw` modules: `az + k·lwS` becomes `az`, `nW·lwS` becomes `lwS`, the band's value
  is `zs_value`; the per-window facts `(k + 1)·lwS ≤ nW·lwS` go.
- Top: `RwTopReq.zx` reads `addrZone + zoneStride ≤ expWire`; the `ensures` writer, cells,
  `topNZ` and `TopColumn`'s parse follow. `rw_top_bound` states `addrZone ≤ expWire` once
  (`Nat.le_add_right`): `omega` has no non-negativity for the `2^…` terms of the new bound.
- `HoareSourceLayoutValue.zone_definitions` pins `zoneStride` only.
- Admission (`Compilation/Admission`): `preLaRwAt`, `Geo` and `preModExp` describe one zone;
  `Geo` and `preLaRwAt` lose their now unused window-count and window-index arguments.
- Resource: `LoadedAddColumn` reads the zone at `addrZone`; the inline zone expression
  (`Chain.ldZone`, `LoadedAddColumn.laZ`) is deleted.
- Removed as unused after the switch: `LoadedRow.lwClrEc`, `lwClrEc_valueD`, and the newDefs
  forms `zb_value`, `lwZb_value(C)`, `lwClrEc_value`, `lwPreEc_value`, `new_zoneBase_lookup`.

**CainXu2026 (option B, agreed with formalrv-67).** CainXu keeps its per-window zones in its own
source; its resource counts already reuse one zone through the compiler's general `fold` pass.
`LookupAddLoaded` gets `cx_zoneBase : ZoneBaseDefs cxNewDefs := rfl`, evaluates its zone words
through it, and its GE2021-agreement list `lwxDefs` no longer lists `zoneBase`. Exported
statements are unchanged.

**Checks.** On its own: `verify.py onezone1` (fresh mirror, 354 modules) 349 ok, the 5 not ok
the pre-existing failures listed in §3k; 1,134 accepts. It landed together with step I in one
apply (§3k), whose checks cover both.

**Measurement.** formalrv-d5 measured the combined one-zone + parity listing on the paper
machine (canonical OCaml resource VM): RESOURCE_VALIDATED, initial data 6,920,397 = 9,493 × 729,
peak 19,427,969 against 22,325,184, runtime 17.54 d (provisional; the streamed-decode reaction
time is being replaced). The one-zone-only listing was not measured separately; one zone changes
space only.

**Next.** Step I (§3k), applied in the same install.

## 3k. Step I: the record-parity unlookup (applied October 1)

formalrv-d5 proposed (2026-09-26; user-approved) folding the unlookup's per-bit phase fixups into one
pass: the `CZ`s of `maskedPhaseFlips` are diagonal, commute and square to the identity, so the grid
applies `CZ(ppLow + mL, ppHigh + mH)` once, exactly when `⊕_i (c_i ∧ t_i(mL, mH))` is `1`. That is at
most `2^kL·2^kH` `CZ`s, a factor of up to `W` fewer. The language construct is d5's record-parity
guard `when ⊕ i < n . (c[e(i)] ∧ P(i)): body` (Lean `Circ.cifPar`, compiler and VM support), and
d5's elaboration fix keeps an admitted parity as one node so its body is charged once
(`elab_cifPar_keep`, `costN?_cifPar`; the gap was found during this switch). Work, staging and
checks in `compiler/_scratch/ge2021-parity-20261001`; the proofs were first built in
`compiler/_scratch/ge2021-onezone-20260929/parity/`.

**Source.** `ge2021UnlookPhaseup` measures each position wire in the `X` basis into its record and
flips it back on `1`, then calls `maskedPhaseParity(W, kL, kH, ppLow, ppHigh, tOff, cb)` once; its
`clifford` line is `2*W + 3*2^kL*2^kH`. `maskedPhaseParity`'s spec: for every record band `r`,
`Σ z α(z)|setReg(z, cb, W, r)⟩ ↦ Σ z α(z)(-1)^parityPhase(…, r, z)|setReg(z, cb, W, r)⟩`, with
`parityPhase = Σ i < W . bit(r, i)·maskedPhase(…, tOff·(W·2^kL) + i·2^kL, z)`. `maskedPhaseFlips`,
its spec and `define czMasked` are gone; `czUnlookup = 2^halfLo(w)·2^halfHi(w)`. Dead-code pass:
the unused defines `segWord`, `segExtent`, `ehGoodPair` are removed.

**Proofs.**
- `ParityRelease` (new, generic): a phase-free `X`-basis release loop leaves each record's branch
  with the sign of its measured bit (`pmix`, `relLoop0_pair`); a diagonal command read only on word
  pairs whose records agree turns that signed mixture into the plain fair mixture when its phase
  moves by the record's sign (`pmix_phase`). Together, `relLoopPar_pair`: the loop followed by the
  parity command has exactly `relLoop_pair`'s output.
- `maskedPhaseParity`'s row on its parsed body: each parity cell is a measured `CZ`
  (`cif_pair_channel`), each `CZ` a sign (`f_to_vec_cz`); on a pair with equal records the grid's
  sign count is `parityPhase` (`mppCount_word`); `mpp_block`, `mpp_rowAction`; the lowering through
  the kept node (`mpp_lower`: `elab_cifPar_keep`, `toBaseCom_cifPar_foldl`, `parTable_read`,
  `parSel_read`); `mpp_parsedCall`.
- `ge2021UnlookPhaseup`'s row from `maskedPhaseParity`'s row alone (`upp_pair`, the parity
  command's phase `uppOmega` moving by the sign of trip `j`'s bit when record `j` flips); the
  `Block`, `SemanticAt` with the fair-record outcomes, and `upp_parsedCall` keep their statements,
  so `ge2021Unlookup` and everything above are unchanged.

**Resource.** §13 is the `maskedPhaseParity` column (`3·2^kL·2^kH` for every table and record
band). §19: the phaseup is the release loop (`2·W` Clifford, `W` measurements) and one parity
call; `czUnlookup`'s value needs no table. The table `Tbar` leaves the fifteen cost functions it
only reached through the per-bit count; the program's array environments and the spec contexts
keep both tables. The "table-blind cost is refuted" control goes: the count is table-independent
by design.

The elaboration-cost lemmas from `gLaRunwayAt` up to `rw_top` lose their `Tbar` binders. The
historical point in `Program` moves from Clifford 1933 to 2029 (1517 → 1901 at `T ≡ 0`): the parity
grid always charges its `2^kL·2^kH` `CZ`s, where the per-bit fixups skipped table zeros.

**Admission.** `preParity` (the two pp bands below `Q`, the records `cb … cb + W` below `D`) and
`ok_parity` over the `condPar` item: the selected records are below `D`, the body is one `CZ` leaf
(`parLeaf`) on two distinct in-range wires that are not records and do not mention the parity binder.
`ok_phaseup` is the release loop plus one call discharged by `maskedPhaseParity`'s contract.

**Compiler (`.qppm → .qec`).** R1 already lowered a record parity over the caller's records
(`SelSrc`, kept source register). The verified pass `Lower_alloc` did not; formalrv-a4 added the
same arm (2026-10-01). Open, a4's lane: the Lean layout rules (`Compile/Passes`) have no
record-parity rule, so the pass-chain validator cannot yet validate the regenerated `.qec`'s
parity statement.

**Other papers.** GE2021 no longer has a `maskedPhaseFlips` gadget, so its lemmas take the gadget
table (`MpfDefines`), the define table and the spec block: CainXu2026 proves its own row at its
own parse (`Shared/Transport`, no transport from GE2021; `maskedPhaseFlips` leaves the shared
list) and `PhaseFixup` reads it with `mpf_rowActionOf`; Gidney2025's two lowerings pass their own
table. Exported statements unchanged.

**Checks.**
- Edit scripts `edits/p0`–`p15` regenerate every override and the new module byte-identically
  from the step-H overrides.
- `verify.py parity1` (fresh mirror of production plus the staged switch, 355 modules): 350 ok;
  the 5 not ok are pre-existing and unchanged by both steps (`Semantic/Bindings/QppmBindings`
  and its two importers `HoareQppmStageContracts`, `HoareCopyWindowContract`;
  `CompilationApproximation_2026_09_05.ShorLegacyResources` and `EkeraHierarchyRows`).
  1,141 accepts; the only 3 rejects are `QppmBindings`'. `artifact_meets_printed_spec` (GE2021
  and CainXu2026), `rw_top_semantic`, `upp_parsedCall`, `mpp_parsedCall`, `mpp_lower`,
  `relLoopPar_pair`, CainXu's `mpf_parsedCall` and `pf_parsedCall`: `propext`, `Quot.sound`,
  `Classical.choice` only.
- No new warning on a changed line; `tools/orphans.py` 0 after deleting `WordContract`'s
  opaque-phase release loop (`relLoop`, `relLoop_pair`, `relCell_xcov`, `xcov_of_phase`,
  `xConj_def`), which nothing reads after the switch.
- Applied 2026-10-01 18:26 (`apply.py`, sha-guarded: 51 files replaced, 1 added; `--undo` in the
  workspace restores them).
- `progc --check`: `GE2021` OK (2,386 lines); `Gidney2025`, `CainXu2026` OK.
- `GE2021.qec` and `Resource/PaperInputs/GE2021/program.qec` regenerated by
  `compiler/_build_a4/default/bin/prepare_qec.exe <qppm> --code surface --distance 27`
  (deterministic): 45 gadgets, 1,042,200 bytes, sha256 `b83d02a3…`, one record-parity
  statement, no `maskedPhaseFlips`; `test/qec_canonical_text --paper` parses it back.
  `check_paper_generation.py`: PASS (`ge2021_qec_check` PASS, fresh generation PASS).
  `compiler/_build`, rebuilt by formalrv-a4 at 18:40 with the fix (commit `2c30de34`),
  reproduces the file byte-identically.
- `check_audit_layout.py`: its one error (`StructuralNparHCorpus` binds the missing
  `Examples/Shor/Shor_LP2.qppm`) predates and is outside this switch.
- Shared lake build. formalrv-19's coordinated build after its program-folder conversion and
  name-prefix removal (2026-10-01 19:05 to 10-02 05:01, `compiler/_scratch/program-folders/
  lake_window.log`) had 92 failures, none in GE2021, CainXu2026 or Gidney2025, and no verifier
  reject there. Its targets do not reach the Compilation, Admission, Top and Runway-column
  modules, so a targeted build of the 356 audit modules followed (10-02 05:08 to 05:26,
  `+Module` targets; the traces of the 46 modules older than their sources or than the program
  folders were dropped; log `switch/lake_targets.log` in the workspace). Its 3 failures are
  outside this switch: `QppmBindings` (pre-existing), `QParamSpecPPM.ResourceExpressions` (no
  `NExpr.tableMax` case) and `GeneratedConstPrepCorpus.shor_artifact` (the Shor example's renamed
  program files). `PrintedSpec` 11 accepts each paper, `PaperPointRequires` 2 (GE2021) and 3
  (CainXu2026), `ArtifactMeetsSpec(CT)` 1 each, `TopRwFinal` 1, no rejects. Every module in
  scope has an olean newer than its source except the 5 pre-existing failures.

**Measurement.** formalrv-d5, combined one-zone + parity listing on the paper machine:
RESOURCE_VALIDATED, peak 19,427,969 ≤ 22,325,184, 17.54 d (provisional).

## 3b. Encapsulation rules set by the user (September 24) and the pilot

The user set two rules for GE2021:
1. **Never inline a gadget.** A parent's proof may use a callee only through the callee's
   parsed pre/post, at the call's shifted context. Legacy code that inlines is to be
   replaced, then deleted.
2. **Full-state specs.** Every spec names the whole machine word, so its pre/post carries the
   frame. The template is `Σ z < 2^dim . α(z) * |pre(z)⟩_q[0, dim)` ↦
   `Σ z < 2^dim . α(z) * |post(z)⟩_q[0, dim)`, with the register-level meaning in named
   defines (`getReg`, `setReg`, `majWord`, …).

This reverses the earlier "no recursive caller-use accounting" rule for GE2021.

The rebuild is in `compiler/_scratch/ge2021-fullstate-20260924/`. It uses a proposed source,
`proposed/GE2021.shared.prog`, stacked on the record-origin proposal.

**Latest check (September 25).** Three stages, each read-only against Lean 4.29.1 and the
archived September 21 cache:
- `p1` (module `GEB_p1`, input sha `2d055cfd43a2…`): exit 0, 94 clean gates, 0 rejections. It
  holds `WordContract.lean` and the parts `maj` … `pos` (`parts_base.txt` up to `pos`), plus
  `half.part` (fair records, superposition traces, `MargAction.bornWeight`).
- `m2` (module `GEB_m2` importing `GEB_p1`, input sha `daf5c518bf94…`): exit 0, 163 clean gates,
  0 rejections. It holds `binder`, `upp`, `upp_row`, `upp_sem`, `unl_words`, `unl_chain`,
  `unl`, `unl_row`, `unl_sem`, `uq_*`, `la_*`, `lw_*`, `mloop`, `ma_*`, `mul_*`, `me_*` and
  CainXu2026's frozen `GenvCongr`, `IqftRead`, `GeIqftRead`, `IqftFold`, `IqftSpec.bd16cd8e03b9`
  and `GeIqft.3b8d48b117ff`.
- `t3` (imports `GEB_m2`, `FromProg` and `HoareContractChainMeasured`, input sha `d2557228d76b…`):
  exit 0, 36 clean gates, 0 rejections. It holds `basis_row`, `em_row`, `ro_row`,
  `em_sem`, `ro_sem` and the top-level parts `top_gen` … `top_final`.
No input contains `sorry`. Every accepted gate uses at most `propext`, `Quot.sound` and
`Classical.choice`. The earlier single-file check `b3` (234 gates) with `t2` (36 gates) passed on
the parts before the outcome restoration.
- Checked `WordContract.lean` versions are frozen in `wc-checked/`.
- `WordContract.lean` (namespace `GEWordContract`) is shared with CainXu2026, which now builds
  on it. CainXu asked for it to become a GE production module. Proposed path:
  `Semantic/Shared/Composition/WordContract.lean`.

**Framework (`WordContract.lean`).**
- `PairAction C inp out` is the command's action on pairs of admitted machine words.
- Rules:
  - `seq`, `then`, `pre`/`precomp`, `congr`/`congr_inp`;
  - `range`, `rangeOn` (a loop over cells that admit only words with a clear work band) and
    `foldList`;
  - `seqSum`: after a superposition-producing command, the next row acts branch by branch,
    by linearity of the channel.
- Bridges between a parsed row and its action:
  - `pairAction_of_blockK` and `block_of_pairActionK` work for any output column
    `Σ z < 2^dim . body`;
  - the single-sum forms `pairAction_of_block` and `block_of_pairAction` are instances of them.
- `gate_pairAction` gives a leaf's own gate action.
- Register words and their laws: `getRegN`/`setRegN` (commute, overwrite, identity, `mod`
  congruence), `xorRegN`, `addConstN`, `addN`. Strided words: `maskN`, `getRegSN`, `xorRegSN`,
  `setRegSN`.
- Values of the `setReg`, `getReg`, `xorReg`, `addWord`, `addConstWord`, `getRegS`, `xorRegS`
  and `setRegS` defines, generic over the define table.

**The interface pattern.** Every gadget exports two theorems:
- `X_parsedCall`: its lowering is some opaque `C`, and `C` meets the parsed row;
- `X_rowAction`: the parsed row alone gives `C`'s word action.

A parent obtains each callee's `C` from the first and the action from the second. It never
unfolds a callee's command or names a callee's gates. `assemble.py` checks every parent part
for gate-level names.

**Rows proved under the new rules.** 34 of 34 reachable specs (100%) and 38 of 38 distinct call
edges (37 between different gadgets, plus `unaryQROMSegCoh`'s recursive self-call). Rows with an
`outcomes` clause are proved as `SemanticAt` (valid inputs, trace one, `ensures` and `outcomes`);
the others as the universal `Block`:

| Gadget | Kind | From | Full-state row |
|---|---|---|---|
| `cuccaroMAJ`, `cuccaroUMA` | leaf | own gates | `majWord`, `umaWord` |
| `relocMajChain` | parent | MAJ row | `majChainWord(…, setReg(z, addBase+n, 1, 0))` |
| `relocUmaChainRev` | parent | UMA row | `majChainWord(…)` ↦ `addWord(…)` |
| `relocAdder` | parent | the two chain rows | `setReg(z, addBase+n, 1, 0)` ↦ `addWord(…)` |
| `cPrepConst`, `cPrepMasked` | leaf | own gates | `xorReg(z, addBase, n, cst)`, `…bit(z, ctrlIdx)*cst` |
| `addConstInto`, `ctrlAddConst` | parent | prep rows and `relocAdder` | `addConstWord(…)` on a clear work band |
| `mulAccConst`, `mulAccConstLow` | parent | `ctrlAddConst` row (`rangeOn`) | `addConstWord(bits, cst*getReg(z, src, ·), …)` |
| `cxCascade` | leaf, any stride | own gates | `xorRegS(z, t…, getRegS(z, c…))` |
| `accYSwapG` | parent | three cascade rows | `swapRegS(…)` |
| `mulFromLowConst` | parent | `mulAccConstLow`, `accYSwapG`, `mulAccConst` | `mulPrepWord` ↦ `setReg(…, cst*getReg(z, reg, low))` |
| `hadamards` | leaf | own band matrix | uniform superposition over the band |
| `cosetPrepFromZero` | parent | `hadamards`, `mulFromLowConst`, `addConstInto` (`seqSum`) | `prepZeroWord` ↦ `Σ j …|k + j·N⟩` |
| `copyWindowTo` | leaf | own gates | `copyWindow(w, z, …)` |
| `gRunwayAdd` | parent | `relocAdder` rows (`rangeOn`) | `runwayClearWord` ↦ `runwaySumWord` |
| `maskedPhaseFlips` | leaf | own `CZ` grid | `z` ↦ `(-1)^maskedPhase(…, z) · z` (phase column) |
| `powerProduct` | leaf | own gates | band clear ↦ `ppWord(k, getReg(z, addrBase, k))` |
| `powerProductRelease` | leaf, measuring | own cells (exact release channel) | band holds `ppWord(…)`, records clear ↦ band clear, records forgotten |
| `ge2021UnlookPhaseup` | parent, measuring | `maskedPhaseFlips` row per trip (`relLoop`) | position bits = masked-phase parities (`phaseBits`) ↦ position wires clear, records forgotten; `SemanticAt` with `Pr[c[i] = 1] = 1/2` for every `i < W` |
| `ge2021Unlookup` | parent, measuring | two `powerProduct`, the phase-up (row and `SemanticAt`), two `powerProductRelease` rows (`MargAction.afterS`) | entry `T[tOff + getReg(z, addrBase, w)]` on the position wires, bands and records clear ↦ position wires and bands clear, records forgotten; `SemanticAt` with `Pr[c[i] = 1] = 1/2` for every `i < W` |
| `gIdealIQFTRead` | leaf | CainXu2026's generic read row (`CxIQFT`) | `z` ↦ `Σ y` phase-weighted `setReg(…)` |
| `gIdealIQFT` | parent | the `gIdealIQFTRead` rows (CainXu2026's generic fold, `iqft_parsedCall`) | `z` ↦ `Σ v` two-block phase · `setReg(z, expWire, Mw, v)` |
| `unaryQROMSegCoh` | recursive parent, measuring | its own row at depth `d` for both halves (induction on `d`); own `CCX`/`CX` gates and CZ release cell | ancillas and records clear ↦ `posXor(W, …, bit(z, ctrl)·T[tOff + base + getReg(z, addrBase, d)])`, records forgotten |
| `gLaRunwayAt` | parent, measuring | `unaryQROMSegCoh`, `gRunwayAdd`, `ge2021Unlookup` rows (`MargAction.afterS`) | window clear, control `1`, records clear ↦ runway pieces `runwayLookupAdd(…, T[tOff + getReg(z, addrBase, w)])`, records forgotten |
| `gLaRwAtLoaded` | parent, measuring | `copyWindowTo` (four calls) and `gLaRunwayAt` rows (`MargAction.afterS`) | target carries, zone and records clear, control `1` ↦ target pieces `runwayLookupAdd(…, T[tOff + getReg(z, eBase + eWin·wExp, wExp) + 2^wExp·getReg(z, srcBase + k·wMul, wMul)])`, zone clear again, records forgotten |
| `gMultiplyAddRwLoaded` | parent, measuring, loop | `gLaRwAtLoaded` row per window (`margLoop`) | both carry bands, all zones and records clear, control `1` ↦ the pass's target register `(target + gePassSum(wExp, wMul, source, e, m, pass, numWinMul, tSize)) % 2^bits`, records forgotten |
| `gMultiplicationRwLoaded` | parent, measuring | two `gMultiplyAddRwLoaded` rows (passes `0`, `1`; `MargAction.afterS`) | carry bands, zones, both passes' records clear, control `1` ↦ `pBase := geMulP(…)`, `wBase := geMulW(…)` of the words read from `z`, records forgotten |
| `gModExpIdealLoaded` | parent, measuring, loop | `gMultiplicationRwLoaded` row per exponent window (`margLoop`) | carry bands, zones, all records clear, control `1` ↦ `pBase`, `wBase` := the two halves of `geModState(numMults, …)` of the words read from `z`, records forgotten |
| `gExpAllMeasure` | leaf, measuring | own measure cells (basis row per word) | `setReg(setReg(z, recBase, n, 0), cb, n, 0)` ↦ exponent cleared, `recBase` and `cb` bands hold `getReg(z, expWire, n)`; `SemanticAt` with the record read at probability `1` |
| `readout` | leaf, measuring | own measure cells (basis row per word) | `setReg(z, cb, RW, 0)` ↦ `cb` band holds `getReg(z, act, RW)`, record equation in `ensures`; `SemanticAt` with probability `1` |
| `ge2021Ideal` | top level | both `cosetPrepFromZero`, `hadamards`, its own `X(ctrl)`, `gModExpIdealLoaded`, `gIdealIQFT`, `gExpAllMeasure` and `readout` rows | `SemanticAt` from `|0⟩`: the authored `ensures` and `Pr[ehGoodPair(…)] ≥ 1/16`, through the production bound `iqft_pure_bound_of_requires` on the rows' own composed state |

**Source-text notes.** These must be reviewed when the patch is applied:
- `cPrepMasked`'s `requires` uses `(ctrlIdx < addBase ∨ addBase+n ≤ ctrlIdx)` in place of the
  equivalent bounded `∀ i < n . ctrlIdx ≠ addBase+i`.
- `mulFromLowConst` changes its binder from `∀ x < 2^low` to the full-state `∀α`. Its input
  sets the register to its own low `low` bits, so the high part is cleared.
- Every `resource` clause is unchanged.

**`ge2021Unlookup` (check `unl1`, exit 0, 64 clean gates, 0 errors).**
- Lowering: the parsed five-call body, with each call bridged from its expression arguments to
  literal ones (`call_lit_bridge`, one lemma for every gadget).
- Composition: the two products are pure rows. The phase-up's admission follows from
  `packed_grid_parity`: each position bit equals the parity of that trip's masked phase. The
  releases are admitted through `SetFrame` over the phase-up's records (`pprPre_frame`). The final
  word is `unl_final`, and the record order is fixed by `gapRest_split3`.
- `requires` decoding: the `Tbar` law is read by the existing
  `HoarePhaseTableSource.word_eq_of_source_equality`, moved to the source table by `DefCongr` on
  `halfLo`, `halfHi`, `gePhaseWord`, `gePhaseCoeff`, `bit` and `ppSpec`.
- Interface cleanups made on the way:
  - `mpf_block`/`mpf_parsedCall` decode band separation from their own `requires` (`mpf_geom`)
    and no longer take it as a hypothesis;
  - `upp_parsedCall` likewise;
  - `upp_req` gives the phase-up's `requires` from its geometry;
  - the `maskedPhaseFlips`-specific bridge is replaced by the generic `call_lit_bridge`.
- Frozen copies: `frozen/unl*.part`, `frozen/upp*.part`, `frozen/mpf*.part` (hash in the name).

**`unaryQROMSegCoh` (check `uqr2`, exit 0, 64 clean gates, 0 errors).**
- Recursion: `uq_parsedCall` is proved by induction on `d` at every fuel `f + 6d + 8`. Level `d + 1`
  elaborates (existing `geSegB_succ_elab`, `segElabStep_toBaseCom`) to `CCX`, the upper half, `CX`,
  the lower half, `CX` and the measure-uncompute cell. Both halves are the parsed call at depth `d`,
  used only through its row. Depth `0` elaborates to the table leaf (`geSegB_zero_elab`), whose
  conditional `CX` fan is proved from its own gates at any table (`uqLeaf_lower`, `leaf_pairAction`).
- The cell `H; measure; when c: H; CX; H; X` is the release cell with the phase of `CZ`
  (`blockComg_eval`, `hcxh_outer` from `MeasuredANDUncompute.f_to_vec_CZ`, `cell_margAction`).
- Sequencing a level: `uq_step`, by `MargAction.afterS`. The halves' records are forgotten later,
  so every later map is shown to neither read nor write them (`BandFrame`, `uq_frame.part`).
- `requires` is decoded (`uq_geom`) and re-established for each half (`uq_req`, `UQGeom.child`).

**`gLaRunwayAt` (check `lar3`, exit 0, 130 clean gates, 0 errors).**
- The lookup writes entry bit `i` to addend segment `i / gSep`, offset `i % gSep`
  (`la_pos_seg`, `la_pos_at`, `la_posInj`). The lookup's output is `posXor(pre, T[…], W)`
  (`la_x1_eq`). The runway add's sum equals the source's `runwayLookupAdd` (`la_sum_eq`, using
  `T[tOff + a] < 2^W` and `W ≤ gSep·pieceCount` from `requires`). The unlookup admits the result
  (`la_A3`), and the final word is `la_final`.
- The runway add and the unlookup run while the lookup's records wait: `la_fSum`, `la_fPreU` and
  `la_fOutU` show their maps neither read nor write those records.
- New shared lemmas: `rwa_rowAction` (the runway add's row as a pair action), `unl_req` (the
  unlookup's `requires` from its geometry), `tbar_decode`/`tbar_encode` (the packed-table
  conjunct, both ways; `unl_geom` and `unl_req` now use them), and `measLookupAdd_new`
  (through `DefCongr` to the existing resource value lemma).

**`gLaRwAtLoaded` (check `lwc3`, exit 0, 143 clean gates, 0 errors).**
- Lowering: the five parsed calls (`lw_lower`), each bridged to literal arguments; the zone base
  is the body's inline `addrZone + k·zoneStride` and equals the `zoneBase` define's value.
- Composition (`lw_chain`): the two copies are pure rows; the lookup-add admits the loaded word
  (`lw_A3`) and reads the index `e + 2^wExp·y_k` from the zone (`lw_addr`); the two uncopies run
  while the lookup-add's records wait, so they are shown to neither read nor write them
  (`bandFrame_cw`); the final word is `lw_final`.
- `requires`: decoded (`lw_geom`) and re-established (`lw_req`, for the multiply-add parent).
  The lookup-add is now a callee, so its own `requires` is re-established from its geometry
  (`la_req`).
- Shared lemmas generalised instead of copied: `halfLo`/`halfHi` (`halfLo_newA`, `halfHi_newA`),
  `measLookupAdd_newA` and the packed-table law (`tbarLaw A`, `WidthAt`, `tbar_decode`/`encode`)
  take any define-free width expression; the `.var "w"` forms are one-line instances.
- Frozen: `frozen/lw_*.part`, `frozen/unl_row.08501602ad7c.part`, `frozen/la_row.77d988f3b08e.part`,
  `frozen/la_call.03313e45fb8e.part`, `frozen/la_support.426811f11431.part`.

**`gMultiplyAddRwLoaded` (check `mad3`, exit 0, 155 clean gates, 0 errors).**
- New generic rule `margLoop` (`mloop.part`): a loop of measuring rows, row `k` recording into
  `[cb + k·M, cb + k·M + M)` and neither reading nor writing the earlier bands, sequenced by
  `MargAction.afterS`; all records are forgotten at the end. It is the rule the mod-exp loop
  will reuse.
- Lowering (`ma_lower`): the parsed `for 0 ≤ k < numWinMul` body is the fold of the parsed
  `gLaRwAtLoaded` calls; the body's inline record stride equals `measLookupAdd` (`maStr_eq`).
- Each window's row comes from `lw_rowAction`, its `requires` from `lw_req` over the pass's
  geometry (`ma_lwGeom`). With `gSep = pieceLen = bits` the runway is one piece, and the
  window's `runwayLookupAdd` is `(target + entry) % 2^bits` (`rlaN_one`, `maAcc_succ`).
- `ma_step` (row `k` maps the word before window `k` to the word before window `k + 1`),
  `ma_adm`, `ma_fI`/`ma_fO` (frames over earlier records), `ma_st0`, `ma_final`, `ma_chain`.
- New shared rule `bandFrame_setRegN_on` (a register written after a framed map, value read
  outside the band); `bandFrame_setRegN_dep` is now its instance.
- The packed-table law is now generic in the offset expression too (`tbarLaw A O`, `ReadsAt`):
  the pass reads it at `((2*m + pass)*numWinMul + k)*tSize` (`maO_reads`).

**`gMultiplicationRwLoaded` (check `mulc4`, exit 0, 165 clean gates, 0 rejections).**
- Lowering (`mul_lower`): the two parsed passes; pass `1`'s record base is the body's
  `cb + numWinMul·stride`, the stride equal to `measLookupAdd` (`maStr_eq`).
- Composition (`mul_chain`): pass `0` on the prepared word, pass `1` after it while pass `0`'s
  records wait (`mul_fI1`, `mul_fO1`); pass `1` reads the register pass `0` wrote
  (`mul_x1_get`), and the two results are the source's `geMulP`/`geMulW` by the parity of `m`
  (`mul_final`).
- The pass rows' `requires` are re-established from the multiplication's (`mul_maGeom`,
  `ma_req`).
- **Reuse of the production values.** The loaded-state arithmetic is the existing
  `HoareLoadedStateValue` module (`passSumN`, `mulPN`/`mulWN`, `pass_sum_value`,
  `multiplication_value`, and for the next row `stateN`/`state_value`). The pilot no longer
  keeps its own copies: a canonical-table define is called with its argument values
  (`app_lits`) and moved to the proposed table by `DefCongr` (`ge_call`, names `lsvNames`, bodies
  pinned by `rfl` because the module keeps them private). The loop invariant's partial sum
  `maPS` is `passSumN` at the full count by `rfl` (`maPS_full`).
- `maW_value`/`maNZ_value` take the lookups they read; `Binds.mono`/`Binds.push` narrow and
  extend binding lists.

**`gModExpIdealLoaded` (check `mec4`, exit 0, 175 clean gates, 0 rejections).**
- Lowering (`me_lower`): the parsed `for 0 ≤ m < numMults` body is the fold of the parsed
  multiplications, each at `eBase = expWire`, `eWin = m`, record base `cb + m·2·numWinMul·stride`.
- Composition (`me_chain`, by `margLoop`): before multiplication `r` the registers hold the two
  halves of the production `stateN … r` (`meStN`); multiplication `m` reads exponent window `m`
  (`me_get`) and moves the state one step (`me_step`, from the production `step_words`).
- `geModState` and `measLaChain` are evaluated by the production `state_value` and the resource
  `measLaChain_value` through `ge_call`; the row's evaluation budget grows with `numMults`
  (`Block` at `F + 2·numMults + 8`), as `state_value` requires.
- Each multiplication's `requires` comes from the mod-exp's (`me_mulGeom`, `mul_req`).
- The table-offset lemmas read only the offset's four names (`offBinds`, `maO_value`,
  `maO_reads`), so contexts without `eBase`/`eWin` use them.

**Interfaces for CainXu2026 (September 25).** `unl_release_tail` (the two release rows from the
retained state after the phase-up; `unl_chain` ends with it) and `la_chainG` (the runway row's
input map as a parameter with frame and fixed-point hypotheses; `la_chain` is its `rwClearN`
instance). Both are in `all9`. Pending on request: `uq` rows generic over the control's name.

**`gIdealIQFT` source text (approved September 25).** CainXu2026 proposed a full-state `∀α` row:
`Σ z α(z)|z⟩` ↦ `Σ z Σ v<2^Mw` of the two-block phase times `|setReg(z, expWire, Mw, v)⟩`, with
requires and resource unchanged. On each basis word it gives the same linear map as the old
`(z, e)`-indexed row, so it is no weaker. It is now in `proposed/GE2021.prog` (sha `07b53637…`),
beside `gIdealIQFTRead`; the shared file no longer carries it (sha `8d5c49e0…`). The parse was
checked in `unl1`. CainXu2026 is proving the generic fold.

**Remaining.** No reachable row. What is left is integration: installing the
parts into production modules, applying the source patch through `scripts/build/build_hoare.py`, the
aggregate build, the census, and deleting the legacy inlining proofs together with CainXu2026's
matching deletions.

**Phase rows.** `phaseKet S E` is the parsed column `Σ z . α(z) * (S * |E⟩_q[0, dim))`; the
existing pair bridges take it with `out z = s(z) • word(e z)`.

**Measuring rows.** The assertion language states only kets and record equations, so a measuring
row's `ensures` names every wire except its record band `[cb, cb+m)`:
`Σ z . α(z) * (|post(z)⟩_q[0, cb) ⊗ |post(z) >> (cb+m)⟩_q[cb+m, dim))` (`gapKet`). Its contract
is `MargAction C inp R out`: the command's pair action once the record wires are forgotten.
- `margAction_of_gapBlock` reads it from the parsed row; `block_of_margAction` and
  `block_of_gapState` produce a row from it.
- A parent sequences rows on positive states. `MargAction.afterS` is the step. Forgetting earlier
  records commutes with the next row because the state is supported on the next row's admitted
  words (`setSupport_of_forgetRest`, a diagonal projector argument). This holds when the admitted
  set ignores the forgotten wires (`SetFrame`).
- No callee footprint is used: only the callee's parsed row, and facts true of every command
  (`c_eval` is a Kraus sum, hence positive).

**Outcome clauses of `ge2021UnlookPhaseup` and `ge2021Unlookup` (user decision, September 25:
"everything must be explicitly defined and expressed in spec").** The authored
`Pr[ c[i] = 1 ] = 1/2` stays in both specs. The coherent rewrite had set both to `outcomes none`;
`edit_unl_outcome.py` restores the clause. The record index is now a leading bounded binder,
`∀ i < W . ∀α .` (the old rows had `∀ i < W` among their binders). `requires`, `assumes`,
`ensures` and `resource` are unchanged; `probe_out.part` checks by `rfl` that the three columns
equal the previous parse.
- Meaning. `outcomes` is read by `SemanticAt` on valid inputs (trace one), so the claim is exact.
  The earlier objection applied to the unnormalised `specOutcomesOf` reading, which no proof here
  uses. The `Block` (no outcomes) is the α-row at each `i` (`block_idx`).
- `ge2021UnlookPhaseup` (`upp_semantic`). The loop's exact output on every admitted pair is
  `(1/2)^W · mix` of the uncomputed pair over its record wires (`upp_pair`, from the exact
  release channel `relLoop_pair` and `maskedPhaseFlips`' row). A record wire of a `mix` reads
  each value with half its trace (`bandReadsProb_mix_mem`). The pre and post word maps have the
  same fibres (`upp_fibres`), so the output has trace one (`trace_wordKet_congr`).
- `ge2021Unlookup` (`unl_semantic`). The state after the two products meets the phase-up's
  `assumes` with its amplitudes summed per word (`wordKet_reindex`), and has trace one
  (`unl_pre_of_U2`). The phase-up's own `SemanticAt`, taken from its parsed call, gives record `i`
  probability `1/2`. Each release is injective on its admitted words and keeps the phase-up's
  records (`ppr_out_inj`), so it keeps that probability (`MargAction.bornWeight`, on the support
  given by `setSupport_of_forgetRest`). The output has trace one (`unl_pre_of_out`,
  `unl_out_of_pre`). The products and releases enter only through their rows; the phase-up
  through its row and its `SemanticAt`.
- Source: `proposed/GE2021.shared.prog` is now sha `9ee088b7…` (backup
  `.pre-unlout`). Frozen parts: `binder.82a077bc70fe`, `half.581f3df19d20`, `upp.bc1111bcec60`,
  `upp_row.ce96831fb268`, `upp_sem.2f6e51a49cd5`, `unl_chain.4084a7ae4261`,
  `unl_row.e0a45b882d61`, `unl_sem.7eec4fe8dfad`, `la_call.8ac1ec814be6`.
- Interface change. `upp_parsedCall` and `unl_parsedCall` also return `SemanticAt` on the
  declared record base; `upp_rowAction` and `unl_rowAction` take the callee's `requires` at
  `c.withVar "i" 0`. `la_call` is updated. CainXu2026 was told.

**Other scope notes for the user.**
- `ge2021UnlookPhaseup`'s coherent row admits only inputs whose position bits already equal the
  masked-phase parities. That is the only case the paper uses: `ge2021Unlookup` establishes it.
  The old per-wire claim on inconsistent basis inputs is not carried.
- `ge2021Unlookup` states the packed table law for `Tbar` in its `requires`. This is part of the
  approved coherent rewrite, and the law is decoded from the source text, not assumed in Lean.
- `maskedPhaseFlips` no longer requires `0 < kL ∧ 0 < kH`. This strengthens the row.
- `unaryQROMSegCoh` (applied, `edit_uq.py`):
  - `0 < d` is dropped from `requires`, so the row also covers the `d = 0` leaf its own recursion
    reaches.
  - The `segExtent` interval conditions are replaced by per-wire ones: position wires distinct,
    and not on the address, ancilla or control wires, and below `cb`.
  - `T[tOff + base + k] < 2^W` is dropped: the post XORs only `W` bits, as `xorLow` did.
  - The `∀ y ∀ u` binders become `∀α` over the whole word.
  Each change strengthens the row.
- `gLaRunwayAt` (applied, `edit_la.py`): `∀α` over the whole word replaces the `(a, x)`-indexed
  sum. The input clears the addend region, the ancillas, both bands and the records, and sets the
  control to `1` (as the old row assumed). The output writes `runwayLookupAdd(…)` into the runway
  pieces with the same clears. `requires` and `resource` are unchanged.
- `gLaRwAtLoaded` (applied, `edit_lw.py`): `∀α` over the whole word replaces the
  `(z, e, x, y)`-indexed sum. The input clears the target's carry band, the zone and the records,
  and sets the control to `1`; the output writes `runwayLookupAdd(…)` into the target pieces,
  addressed by the exponent window and multiplicand window `k` read from the word. `requires`
  and `resource` are unchanged. `gSep = bits ∧ pieceLen = bits` stays in `requires` although the
  full-state proof does not use it (the old row needed it to index `x, y < 2^bits`).
- `gMultiplyAddRwLoaded` (applied, `edit_ma.py`): `∀α` over the whole word replaces the
  `(z, e, x, y)`-indexed sum. The input clears both registers' carry bands (the old row held
  `x, y < 2^bits` in `regWidth`-wide registers), every zone and every record band, and sets the
  control; the output writes `(getReg(z, target, bits) + gePassSum(…, getReg(z, source, bits),
  getReg(z, eBase + eWin·wExp, wExp), …)) % 2^bits` into the pass's target. Source and target
  are the body's own `pBase + ((m + pass)%2)·(wBase − pBase)` and `pBase + ((m + pass + 1)%2)·…`,
  which the old `if` split named case by case. `requires` and `resource` unchanged.
- `gMultiplicationRwLoaded` (applied, `edit_mul.py`, proved): same clears with both
  passes' record bands; the output writes the source's `geMulP` and `geMulW` of the words
  read from `z` into the two registers.
- `gModExpIdealLoaded` (applied, `edit_mod.py`, proved): same clears with every multiplication's
  record band (`measLaChain`); the two registers receive `geModState(numMults, …) % 2^bits` and
  `// 2^bits` of `getReg(z, pBase, bits)`, `getReg(z, wBase, bits)` and the exponent
  `getReg(z, expWire, numMults·wExp)`. `requires` and `resource` unchanged.

Legacy inlining proofs are deleted only after the canonical build, together with CainXu2026's
matching deletions.

## 4. Census effect (for the coordinator)

- Reopened: `gExpAllMeasure` (checked counterexample `expmeasure2`). The GE2021 reviewed
  minimum should fall from 13 to 12 when validated. CainXu2026 has the byte-identical
  `cxExpMeasure`; its owner reports the corresponding change.
- Rows that could be counted after integration and review: the nine existing universal
  blocks, the eight staged rows and `gIdealIQFTRead`. After the source patch, also
  `gExpAllMeasure`, `readout`, `powerProductRelease`, `ge2021UnlookPhaseup` and
  `ge2021Unlookup`. After placement, also `gLaRunwayAt` (`lablock3`).
- No GE row is left without a checked proof. `gLaRunwayAt`'s multi-piece scope and
  locality gap is closed in scratch.
- Top level: the full-state `top_semantic` proves `ge2021Ideal`'s `SemanticAt` for every context
  meeting the top `requires`, with the record base read from the declared `q:` width. It no
  longer needs the old `hcb` premise. It holds for the proposed source text, so it counts after
  the patch is applied.

## 5. Known unrelated failure

`python scripts/check_audit_layout.py` fails only on the missing
`FormalRV/Examples/Shor/Shor_LP2.qppm` binding. It was not bypassed or changed.
