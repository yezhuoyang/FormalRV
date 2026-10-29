# Soundness audit, 2026-10-10

[Documentation guide](../README.md) · the reproducers of 2026-10-10 (folder `docs/maintenance/soundness-2026-10-10/`) ran against code that has since been repaired; they were removed on 2026-10-11 and are in the history at `85b9d021`

Job 1 of the owner's brief of 2026-10-10: places where the project claims more than it proves, or
where the VM admits what it should refuse. Branch `refactor/vanilla-shor-program-layer`, examined at
`47b7ac81`/`a2a11a24`. Each finding gives what is claimed, what holds, a reproducer, a severity and
its status. Session `formalrv-3d`; the Gidney2025 and Cain–Xu items were agreed with their lane
owners (formalrv-e1, formalrv-17).

| # | Severity | Finding | Status |
|---|---|---|---|
| S1 | critical | The paper-point end-to-end theorems held only vacuously (`dim = recTop`) | layout repaired at all three points; footprint still not evaluated |
| S2 | critical | Gidney2025 `Assumption2Gap` appears false at both points; the program computes the wrong value at the paper point; the paper's own ε/S step is not rigorous (S2b) | program, instance, primes and witness repaired and landed (`47f17067`, 2026-10-11); of the derivation, T1–T4 are proved and landed (`57ec32d7`: the accumulator word is within 168,516 of the ideal word at the paper point, for every exponent and mask); T5 and T6 are proved and landed (`ff830e94`: √progMass ≥ √(mass of the ideal word under the program's readout) − √(2·168,516/2^28), a loss of at most 0.0355, with no hypothesis left at the point); T7, T8 and T9 are proved and landed (2026-10-12: `7082908c` the readout gap, `1168bcd8` the unmasked case, `ad1d4678` and `44804d6f` the top theorems; `FormalRV.Targets.All` 12,084 jobs, no error): the top theorems take the paper's Assumption 2 on the ideal masked state (`Assumption2 u`) and the instance's numeric margin (proved at the paper point), and nothing else beyond the parsed `requires`; the readout gap (T7) is a theorem from the `requires`; at the paper point `13/100 ≤ progMass` under `Assumption2 uP` alone; with no mask and no truncation the ideal masked mass is `idealMass` (T8); `Assumption2Gap` is deleted |
| S3 | high | VM admitted a `case` arm that transfers storage (defect C) | fixed, `8edab0b2` |
| S4 | high | Lean CI has not run a Lean build since 2026-06-06 | the text guards no longer gate the build (owner decision 2026-10-11: a job of their own); the three that were red on stale lists are deleted (owner decision 2026-10-12), so the job is green on the four that remain; the Lean job runs by hand and on pull requests, and whether it finishes on a hosted runner is not known yet |
| S5 | high | 1,360 of 5,150 Lean modules are outside every build target | 111 of 3,948 since 2026-10-12: the 1,179 that nothing but a document named are deleted with the tools that built them (owner decision: stale code is deleted); the 111 that stay are each named by a compiler test, a CI step, a Lean script or a paper document, and still no build checks them |
| S6 | medium | Headline figures not reproducible from the inputs committed today | open (lane owners) |
| S7 | low | The compiler emits `decode_batch_rounds` the VM always refuses | fixed 2026-10-11: the compile is refused at the start |
| S8 | high | Incremental Lean builds replay proofs elaborated against an older program text | checker added; Lake-level fix open |
| S9 | high | Protocol rules enforced only by the Python VM are not checked by the evaluator of record | per-rule investigation, then port (owner decision 2026-10-11) |
| S10 | medium | Paper figures and audit verdicts that rest on Python evaluators | to be re-derived from the OCaml VM (owner decision 2026-10-11) |
| S11 | low | Encoded blocks allocated in a copied loop body are printed without `patch`, so the VM does not count them as encoded blocks | fix written by the compiler lane (`a9b55640`, landing after the reference round); on the current Gidney2025 point only the block-time totals move, by 0.0012% |
| S12 | medium | The Gidney2025 program's `requires` never say that the primes of the residue system are distinct: a table that lists one prime twice satisfies every clause, and the reconstruction then fails | found by the proof of T4 (2026-10-11); true at the paper point (`paper_point_crtUnits`); owner decision (2026-10-11): the program states it, a 65th conjunct of `main.spec.prog`; installed in the program text and in Lean the same day (`crtUnits_of_top`; T4–T6 have forms with no hypothesis on the tables) |
| S13 | medium | Example listings whose READMEs presented them as admitted are refused by the evaluator of record; several documented controls rested only on Python records | found when the Python drivers and their records were deleted (`2e3b9a32`, 2026-10-11); the documented controls of twelve example folders are 242 cases since `a3107030`, and the README sentences the VM contradicted are corrected; the refused listings themselves are open |
| S14 | critical | The Gidney2025 program's `outcomes` event tests the Ekerå–Håstad pair at the bit reversals of the two readout words (`wordRev`), but the readout's record word is already the frequency, so the event is not the success event; on toys its mass falls to the density of good pairs | found while scoping T7 (2026-10-11), confirmed by the program's lane from the program text; owner decision the same day: drop `wordRev`; installed in the program text and in Lean (`goodM` and `t_source_outcome_iff` state the event at the record words); the bound for the banded readout (T7) and T8–T9 are still to do |
| S15 | low | In the Gidney2025 and GE2021 listings a guarded body started before the read of its selector ended (93 of 106 and 139 of 140 guards); the VM does not check it | found by the comparison of the Python tests with the OCaml VM (S9, section 8 of the rule report); fixed in the compiler (`7a7f335c`) and the current Gidney2025 point re-recorded (`16d038ce`, 2026-10-11); the other recorded listings still carry early guards until recompiled; the VM's report-only count to follow |
| S16 | high | Cain–Xu's program is the decoded-lookup rewrite since 2026-10-11; for one commit its end-to-end theorems took the row of `cxLaRunwayAt` as a hypothesis (`CxLA.LaRunwayRow`); it has no resource verdict yet | the row is proved and the hypothesis gone from every theorem; the listing compiles since 2026-10-12 (one address zone since the owner's decision of that day); the VM's first verdict at the paper point is a refusal by the program's own contract: `cxModExp`'s runtime is 9.955·10^19 ns (3,155 years) against the 4·10^18 ns every contract carries (`GADGET_BUDGET`, 2,748 cpu-s, on the VM of this branch); what the contracts should say, or how the program is made faster, is the owner's question |

## S1. The paper-point theorems were vacuous

**Claimed.** `PaperPointEndToEnd.lean` (Gidney2025) instantiated `artifact_meets_spec_e2e` and
`artifact_meets_printed_spec` at the RSA-2048 point "so that neither is vacuous there".

**What held.** Both take the layout premises `recTop ≤ D ≤ ab`, `ab + Bmax ≤ mb`, `mb + Rmax ≤ ma`,
`ma < dim`, which force `recTop < dim`; the point had `dim = recTop = 1053613451` (`uP_recTop`,
`uP_dim`, both `rfl`). Reproducer: `PaperPointVacuity.lean.txt` (at `85b9d021`)
derived `False` from the premises by `omega` (axioms `propext`, `Quot.sound`). GE2021's and
Cain–Xu's points had the same shape (`dim = ctrl(Wire) + 1 + recSlots` against
`ctrl(Wire) + 1 + recSlots ≤ D`), and their end-to-end modules are not built (S5).

**Repair.** Each point's `dim` is now its data region's end plus `2·2^64 + 1`, room for a pool of
`2^64` sites and `2^64` record slots; the parsed `requires` only bound `dim` from below, and the
resource inputs do not read it. New lemmas show the layout premises are jointly satisfiable:
`PaperPointEndToEnd.paper_point_layout_satisfiable`, `CainXu2026.PaperPointRequires.layout_satisfiable`,
`GidneyEkera2021.PaperPointRequires.layout_satisfiable` (each `#verify_clean`).

**Still open.** The conclusion is conditional on the artifact's computed footprint fitting the pool
(`sites ≤ Bmax`, `r ≤ Rmax`), which is not evaluated at any paper point. GE2021's and Cain–Xu's
end-to-end theorems are not instantiated at their points.

## S2. `Assumption2Gap` appears false where it is used

**Claimed.** Gidney2025's success bound `1/8 ≤ progMass` holds "under the paper's Assumption 2",
carried as `Assumption2Gap T u δ := (1 − δ)·idealMass u ≤ progMass T u`
(`Composition/Top/TopRow3.lean:56`), and `TopNonvacuous` said `top_outcomes_of_gap` applies to an
actual context.

**What holds.**
- The hypothesis is stated on the program's own outcome mass. It assumes more than the paper's
  Assumption 2: it also absorbs the approximation error ε/S that the paper derives, the instance
  relation `h = g^d` and the correctness of the residue arithmetic. The `1/8` is `nlinarith` on it
  (`TopRow4.lean:133-140`). No context is shown to satisfy it.
- The program's `requires` `2^maskBits + P·W4·(Mtrunc − 1) ≤ trunc ≤ 2^f`
  (`gApproxModexp.spec.prog:8`) forbids the accumulator wraparound modulo `N ≫ t` that the paper
  relies on, so the accumulator word is `eA = s + pre(y)` unreduced (`TopStart.lean:113`). After the
  accumulator is measured, a branch's label depends on `y` only through `eA`
  (`TopChain.lean:61-76`), so the exponent register's coherence is the overlap of shifted masks and
  `P[first readout = 0] ≥ 1 − E|pre(y) − pre(y')| / 2^maskBits`.
- At the `TopNonvacuous` witness, the words `pre(y)` were kernel-checked (`decide +kernel`); the
  overlap matrix evaluated numerically gave `progMass ≈ 0.19–0.20` against the `0.35` the
  hypothesis needed (`idealMass = 0.462`).
- At the paper point, an estimate with the repo's 21,640 primes, its `N` and window tables, and
  the residues modelled as uniform gave `progMass ≲ 0.055` against `0.125`.

These are estimates (the paper point's residues are modelled), not Lean proofs.

**Done.** `Semantic/README.md` and `TopNonvacuous.lean` now say what the hypothesis assumes and
that it is not known to hold; `PaperPointEndToEnd`'s docstring lists it as undischarged.

**Open (owner decision).** A paper-faithful repair needs (i) a modular accumulator in the `.prog`
(reduced window tables, `L ≥ N^{W1}`, a check of `Δ_N(L)`), which changes the audited program and
every Gidney2025 resource point (formalrv-e1 reruns them, about 1 h each); (ii) the infidelity bound
ε/S; (iii) a Born-probability transfer lemma; (iv) the unmasked ideal distribution equal to `ehProb`.
The assumption would then be stated on the ideal masked state, as in the paper.

### S2b. A gap in the paper's own argument (owner: "fix it, but point out the gap")

The paper bounds the approximation's infidelity by ε/S (ml.496-506) and then treats that number as
the chance that a shot fails ("as contributing a chance of the algorithm failing", ml.508), so
P_deviant ≤ S + ε/S (ml.797-803). That step is not sound as stated: for two pure states whose
squared distance is η, the probability of an event can move by order √η, not η. The rigorous bound
is P_actual ≥ (√((1−S)·P_ideal) − √(2δ/W))² with δ the accumulated truncation error (in units of
N≫t) and W = 2^maskBits; the paper's ε/S corresponds to δ/W. (The design also finds the paper's
infidelity estimate itself about 2× low, since 1 − (1 − x)² ≈ 2x.)

At the paper's own mask (maskBits 26, δ ≈ 168,532 at the RSA-2048 point): the paper's accounting
gives a deviation of δ/W ≈ 0.25%, while the rigorous loss term is √(2δ/W) ≈ 0.071 in amplitude, which
takes the proved ideal success mass 1/6 down to 0.112 per shot, so the 1/8 target is not
established at the paper's parameters. The repair keeps the paper's construction and states the
rigorous bound; it reaches 1/8 with maskBits 28 (S ≈ 5.6% of the output space against the paper's
≈ 0.6%), the owner's choice of 2026-10-10. Design and numbers: [GIDNEY2025_S2_REPAIR.md](../design/GIDNEY2025_S2_REPAIR.md) §4c.

The repair also found that the audited program computes the wrong value at the paper point: its
residues are those of the unreduced per-bit product, about 1.29 M bits against a residue system
`L` of about 437 k bits, so the encoded value is off from `g^x h^y mod N` by 0.18-0.24 of `N`; and
the point's instance broke the paper's own conditions (Δ_N(L) = 0.497 against the required
< 2^-33; L ≈ N^213.34 against N^214). Both were repaired and landed on 2026-10-11 (`47f17067`): loop-1 tables are window tables of
discrete logs; the accumulator is modular; the instance has 21,696 primes with Δ_N(L) = 2^-35.7 and
L ≥ N^214.006, `t = 2015`, `trunc = N≫t`, maskBits 28 and `h = g^-d`
(`Resource/Inputs/Instance/rsa2048.inputs`, the single source for the VM's inputs and the Lean
paper point). `FormalRV.Targets.All` built green on the branch (12,055 jobs, 18,453 verifier
acceptances, 0 rejections) after the stale-read invalidation.

**The hypothesis is swapped and the readout gap is proved (2026-10-11, theorems T7, T8 and T9 of the design).** `Assumption2Gap` is
deleted. The success theorem (`TopRow4.top_outcomes_of_assumption2`, and `TopSemantic`, `ArtifactMeetsSpec`, `ArtifactMeetsSpecCT`,
`EndToEnd`, `PrintedSpec`, `PaperPointEndToEnd` above it) names two hypotheses besides the parsed `requires`:
- `Assumption2 u : (1 − S)·idealMass u ≤ maskedIdealMass u`, the paper's Assumption 2 on the instance's ideal masked state read by
  the exact Fourier transform (`Composition/Success/TopAssumption2`, the design's §4b; no program object). Not proved, by the paper or here.
- `SuccessMargin u`, a numeric inequality on the instance, proved at the RSA-2048 point (`paper_point_margin`).

Theorem T7 is no hypothesis any more: `Composition/Success/TopReadoutGap.readoutGap_of_top` proves
`ReadoutGap u : √(maskedIdealMass u) − 2π(mx+my)/2^gradBits ≤ √(wordMass u (eI u))` from the parsed `requires` (the layout and width
conjuncts of `TopNum`, and the mask conjuncts `2^maskBits ≤ trunc ≤ 2^f`, `trunc = Mtrunc(modN, shT) ≥ 1`; no numeric side
condition). Its parts: adaptive readouts are isometries and Lipschitz in their stage phases (`QParamSpec/Basis/AdaptiveReadout`:
`kern_iso`, `kern_dist`, `two_register`); the parsed phase is such a kernel for every `g ≥ 1` and within `w·2π/2^g` of the exact
Fourier kernel (`Readout/Fourier/QftReadPhaseBanded`: `ω_P_eq_kern`, `stageC_gap`, `readout_fourier_distLe`); the top's two readouts
are within `readoutEta u` of the two exact transforms on every joint input (`top_readout_dist`); a branch of a word is a sum over the
accumulator words of squared class sums through the two kernels (`wordVec_normSq_classes`, from the labels: `xw_Q1_mz`, `xw_Q2_mz`,
`labK_congr`, `labK_rec`); both masses are sums of the same class inputs (`wordMassOn_eq_class`, `maskedIdealMassOn_eq_class`), and
`AdaptiveReadout.sqrt_classMass_sub_le` turns the operator distance into the distance of the roots.

With T1–T7: `√progMass ≥ √((1 − S)/6) − readoutEta − √(2·accDelta/2^maskBits)` (`sqrt_progMass_ge_of_assumption2` with
`readoutGap_of_top`). At the paper point, under `Assumption2 uP` alone: `13/100 ≤ progMass TR uP` (`paper_point_success_mass`;
readout gap at most 3·10⁻⁶, masked-state distance at most 71/2000, `S = 2^28/4753864465`).

Theorem T8 (faithfulness of the definition the assumption is stated with): `Composition/Success/TopAssumption2Faithful.maskedIdealMass_unmasked`,
with `maskBits = 0` and `shT = 0`, a base coprime to the modulus, `h·g^d ≡ 1 (mod N)`, `d < 2^(mx−my)`, `my ≤ mx`, `mx + my = m` and
the order guard of `ModularFourier.modular_fourier_sum_eq_ehProb`: `maskedIdealMass u = idealMass u`. The bound does not use it.

## S3. The VM admitted a `case` arm that transfers storage (defect C) — fixed

A bounded `case` with one reachable arm (`c53f7de1`) and a skip-arm `case` (`9dabe3ba`) walked the
arm in place, as taken, without the `CASE_RETURNS_STORAGE` check. An arm releasing the parent's
ancilla was validated at the machine's capacity although the path that skips it leaks the ancilla
and needs one more qubit; the same listing with the table exact at 0 is refused `ANCILLA_LEAK`.
Fixed in `8edab0b2`; history and gate in
[VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md](../design/VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md) (defect C);
regression: the seven cases `test_optional_case_arm_storage_transfer_is_not_admitted` of
`ftq_vm/ocaml/test/cases/bounded_table_inputs.cases` (dune test of the VM). No paper figure changes.

Probed and not a defect: a decode that happens only inside a branch (the written-out form without
the decode is itself admitted), and records written only in an arm (a never-written record is not an
error in this VM).

## S4. No Lean build in CI since 2026-06-06

Every Lean Action CI run since 2026-06-06 fails within about 25 s at a check step, so
`lake build FormalRV.Targets.All`, the semantics guard and every `#verify_clean` gate run only in
local builds. The failing step (`check_sysprog_specs.py`) is the owner's; the point here is that the
Lean build depends on it.

**Owner decision (2026-10-11): the check does not gate the build.** The seven text guards that were
the first steps of the job `build` are the job `text-guards` now; each step runs whatever the ones
before it did, and `build` starts with the Lean build. `build` runs on a pull request and when it is
started by hand, not on a push: the repository is private and takes a push every few minutes, and a
run of this job may last a hosted runner's six hours. Narrowing the coverage check to the paper
listings was the other option and does not work: all 26 listings under `FormalRV/Audit` are
"incomplete" by its standard, as are 373 of the 572 under `FormalRV/Examples`.

Run at the head of that day, three of the seven guards exited 1, each on a list that the tree had
moved away from; none of the three showed a defect of a program or a proof. **Owner decision
(2026-10-12): stale code is deleted.** The three scripts, the test of the first and their CI steps
are gone; what each had been failing on, and what no longer has a guard:

- *Specification coverage* (`scripts/artifact_checks/check_sysprog_specs.py`). It calls unknown the
  fields that today's listings carry and the resource VM reads: `qubits_min` and `runtime_min` of
  `spec program`, the maintenance contract (`block_qubits`, `measure_qubits`, `round`, `blocks`,
  `decode_batch_rounds`, `syndrome_bits`), the factory contracts `factory_ccz` and
  `factory_autoccz` (`output_qubits`, `workspace_qubits`, `latency`), and it wants a gadget for each
  of those contracts and a `.machine` file beside a listing that declares its machine itself. The
  evaluator of record's own statement of the same question is `--require-specs`, reported in every
  verdict as `would_refuse_require_specs`.
- *Closure purity* (`scripts/checks/check_closure.py`). Seven of its module names no longer exist
  (`Shor.Specification.Algorithm`, `Arithmetic.ControlledModAdd.Cuccaro.{Cost,Functional}`,
  `Audit.Gidney2025.Recovery.Gidney25FaithfulPipeline`, `Shor.ProgramAdapters.GE2021.Runway.{Layout,Cost}`,
  `Shor.ProgramAdapters.GE2021.QROM.Layout`), and one rule finds an import: `Shor.Program.AuditManifest`
  imports `QParam.GateLang`, outside "the frozen vanilla chain imports only itself and `Core`".
- *Record slot against data band* (`scripts/checks/check_record_slot_disjoint.py`). It refuses seven
  gadgets and calls its `q: dim` baseline stale. `unaryQROMSegCoh` was baselined in `GE2021.prog`
  and now lives in `GE2021.shared.prog`, with a copy in `CainXu2026.prog`; both still carry the
  conjunct that placed the record base (`ctrl < cb`). `gLoop1` and `gLoop3Step` of `Gidney2025.prog`
  place the base above the highest data wire they use (`ppBase + 2^w1 ≤ cb`,
  `ppBase + 2^(2*w3) ≤ cb`) and not against the header's `q:` symbol, which is the one shape the
  script recognises; the rows of both are proved in Lean from the parsed text
  (`Semantic/Loops/Loop1`, `Semantic/Loops/Loop3`). The other three are the same gadgets and
  `gQftStage` in `Examples/GidneyReadoutHistory/before_graph.prog`, an older copy of the program.

Two rules have no automatic guard since the deletion, and a port to OCaml is the way back for
either: that a measuring gadget's `requires` places its record base clear of its own data wires
(the Lean parser does not check it; for the paper programs the rows are proved from the parsed
text, which a colliding gadget would fail), and the import rules of the closure check (the
layering check, which stays, covers upward imports between the Contract levels). The coverage
question is answered by the resource VM in every verdict (`would_refuse_require_specs`).

The other four pass (layering, system ledger, `.prog` as sole source, the Gidney2025 witness probe).

**Open.** (1) What becomes of the three red guards: each is a Python check, so under the rule of
2026-10-11 it is ported to OCaml with a current list or retired, and a baseline line added to make
one pass is the owner's decision. (2) Whether the Lean job finishes: it builds the default target and
then `FormalRV.Targets.All` (about 12,000 jobs) at two workers on a hosted runner, which stops a job
after six hours; the first run without a cache may not get through. No run has been started yet.
(3) When it runs: by hand and on pull requests today; a nightly run is one `schedule:` line and
costs up to six runner-hours a night.

## S5. Modules outside every build target

1,359 of 5,149 tracked modules (about 191,000 lines) are not reachable from
`FormalRV.Targets.All`; 855 of them are named by some README, script, CI file or emitter. A build of
all 263 out-of-target roots at `47b7ac81`: **1,036 build, 29 fail, 294 are blocked** behind a failing
import. Every paper module among them builds, including GE2021's and Cain–Xu's
`Compilation/{EndToEnd,PrintedSpec,SpecText,ArtifactMeetsSpecCT}`, which their Compilation READMEs
list as "Checked guarantees"; those, both papers' `Validation/PaperPointRequires` and Gidney2025's
`Compilation/SpecText` are now imported by their paper targets. The 29 failures are all under
`FormalRV/Examples`, `Compile/System` and `QParamSpec{PPM,Sys}` (for example
`Examples/AutomaticRenaming/Proofs`, where `decide` proves the stated claim false, and
`Compile/System/Physical/SystemArenaPrimitive`, which names namespaces that no longer exist); each
is to be repaired or deleted (job 3).

**Owner decision (2026-10-12): stale code is deleted.** The rule applied to the 1,290 modules then outside the targets: a
module stays when a tracked file that is not a document names it (its dotted name, its path, or its file name together
with its folder), or when a module that stays imports it. 1,179 modules had no such namer and are deleted (162,703 lines):
669 in 95 folders of `FormalRV/Examples` (GE2021Readout 103, GE2021PreparationShared 90, GE2021Round 38, GE2021Preparation
and ScalableResourceBounds 28 each, GuardedInstrument 25, CompactGuardedFrames 22, ...), 392 of `QParamSpecSys`, 107 of
`Compile` (`System` 94, `Extraction` 8, `Admission` 4, `Lowering` 1), 7 of `QParamSpecPPM`, 2 of `QParamPPM`, and
`QParamSpec/Hoare/KrausCommutation` and `Verifier/ProofSharing`. The Gidney2025 lane checked both lists against its
work before the deletion and the Cain–Xu lane the first; neither objected. With them went what had built them and nothing else used: the nine PowerShell drivers of
`scripts/drivers` (which still named files by prefixes that no longer exist), the build cache `scripts/system_resource_*.py`
with its 36 manifests, two scripts that only a driver called, seven profile files that only deleted modules read, and the 26
listings of `ftq_vm/listings` in a dialect that nothing reads.

Most of the deleted modules built when they were last built (the run above: 1,036 of 1,359). What made them stale is that
no target reached them and nothing living named them, so a statement in one of them was not a checked guarantee, and the
READMEs beside them presented those statements as proved. Of the 29 modules that failed in that run, 28 are among the
deleted; the one that stays is `QParamSpecPPM/Resources/ResourceExpressions`, which `scripts/emitters/EmitQppmExamples.lean`
imports (if it still fails, that emitter cannot run).

What stays outside the targets, 111 modules, none checked by `lake build`:
- 97 that a compiler test, a CI step or a Lean script under `scripts/` names, with their imports (for example the sources
  that `compiler/test/{declaration_loops,contracted_extraction,system_surgery,...}.ml` write, and
  `QParamSpecSys/Tests/{MachineUnitsTests,NamedResourceSpecTests}`, which CI builds by name). `docs/codemap/outside_targets.txt`
  lists them.
- 11 modules of the GE2021 audit that the paper's documents cite: `Resource/Logical/Runway/{CopyFoldedColumn,FoldColumns,
  LoadedAddColumn,ModExpColumn,MultiplicationColumn,MultiplyAddColumn,PrepareColumns,StepColumns,TopColumn}` and
  `Semantic/Arithmetic/PhaseProducts/{HoareMaskedPhaseConsume,HoareMaskedPhaseFamily}`. Open for that lane: import them
  from the paper's target, or delete them and the sentences that cite them.
- `QParamPPM/QuarterRotPin` (the docstring of `QuarterRotEncapsulation`, which is built, says that the evaluated pins live
  there), `QParamSpec/Hoare/RecordCollection` (cited by two audit reports) and `Examples/FanOut/ReaderProd` (added
  2026-10-07). Each should be imported from a target or go.

The documents followed: the Markdown of the example folders and of `Compile`, `QParamSpecSys` and `ftq_vm` no longer names
a deleted module or claims a Lean proof for a folder that has no Lean file, and the root README's resource example names
the resource VM only. Seven Lean scripts under `scripts/` whose imports no longer resolved went too (four emitters, two
probes, and `validate_ppm_numeric.py` with the emitter it needed); `compiler/test/generate_parsed_artifacts.lean` imports
`FormalRV.Compile.ArtifactRead`, which does not exist, and is left to the compiler lane.

## S6. Figures and their inputs

- GE2021 16.30 d / 16,096,437 qubits: the listing (`c43296e0`) predates fix A3 and today's `.qec`
  (`efbc1648`); the machine is the section-2 example board, not labelled so in the READMEs.
- GE2021 13.62 d: no committed listing; recorded md5s conflict (`8eaae05b`, `a65ecc9b`). The
  gap study's baseline `a65ecc9b` is also out of date: on identical inputs the compiler gives it up
  to `a7621607` and `50cf91f6` from `b95781ca` ("dyadic-clocks telescopes a power of two in a level
  loop", an owner-accepted change of 2026-10-09 whose message says the GE2021 listing changes)
  through `11847189`; the 37 compiler commits after it, every performance commit included, leave
  the listing byte-identical (bisect by formalrv-17). Open for the GE2021 lane: re-record the
  baseline, and a quality regression of `b95781ca`: the telescoped clock
  `276715*(2^k - 1) + 277265*k + 275` can no longer be proved apart from the block window, so 183
  logical-ancilla round-helper calls lose their route exemption (L2 round blocks 301 → 118).
- GE2021 16.30 d: re-validated on 2026-10-10 by the current VM (after fixes A3, B and C) with every
  figure unchanged (16,096,437 qubits; 2,275 cpu-s, 8.9 GB).
- Cain–Xu M6 571,649.725 d uses a 1 µs CCZ factory (the paper's is 240 ms); the paper-factory
  compile M7 (602,630.816 d) is in no README.
- No committed verdict JSON records its listing, machine and VM (`--provenance` not used).
- Stale headline pages: the root README's Gidney2025 57.17 d / 1.60 M, the Gidney2025 README's
  19.21 d point.

## S7. Compiler accepts what the VM refuses

With `derive-decoders` (or `derive-contracts` with maintenance, `sysc.ml:571`) and no
`decoder_window_rounds`, the compiler prints `decode_batch_rounds` (`sysc.ml:1363-1366`) and the VM
refuses `MAINTENANCE_DECODE` (`resource_vm.ml:3309-3310`).
`scripts/regenerate_paper_listings.py:48-53` does this for GE2021 (`paper_route100.machine`).
No wrong admission; a compile can be wasted. Proposed: the compiler refuses the option without the
field.

**Fixed (2026-10-11, reviewed by the compiler lane).** `Sysc.compile` refuses, before any pass,
`derive-decoders` (given, or implied by `derive-contracts`) under background maintenance on a
machine with no `decoder_window_rounds`. Checked with the compilers before and after: the three
corpus comparisons that pass neither option are identical (380 runs, 0 differ); under
`derive-contracts`, 206 of the 214 background runs turn into exactly this refusal (the other 8
are refused earlier for their own reasons) and the 214 runs without maintenance are identical
(none of the 114 example machines declares the field; the regression that compiles them will add
it); the Gidney2025 paper-machine point, which has the option and the field, compiles to the same
bytes (md5 `09d6efea`). Still open and nobody's: the GE2021 entry of
`scripts/regenerate_paper_listings.py` names `paper_route100.machine`, which has no window, so it
is now refused in seconds; and the committed `GE2021.sysprog` (md5 `c43296e0`) is not the listing
of today's reference compile (`ae737a0a`, `paper_title.machine`, see S6).

## S8. Incremental builds replay proofs against an older program text

Modules that read a program file while elaborating (`qparmspec_def … from "…"`, `prog_def`,
`prog_env`, `qppm_file_def`, …; 545 modules) do not list that file as a Lake input: a module's trace
is its source and its imports' artifacts. After `bdd1c8cc` changed `Gidney2025.prog`, 40 such
modules kept `.olean`s parsed from the older text, and Lake replayed them as up to date. In a build
seeded from the shared cache this surfaced as a false failure in
`Readout/Outcomes/HoareReadoutContracts` (two parses of `mxDescending` from different revisions);
the same mechanism can as well replay a proof as green after the text it was proved about has
changed. With CI not building Lean (S4), local incremental builds are the only evidence.
`scripts/checks/invalidate_stale_program_reads.py` lists the readers whose build is older than a
file they read, and with `--delete` removes their build files, so the next `lake build`
re-elaborates them (their importers follow through Lake's artifact hashes). Open: making the read
files Lake inputs, so that no manual step is needed.

Probed and not a defect: the proof gate on a proof that failed. `#verify_clean` (`Verifier/ProofGate.lean`)
accepts a declaration whose axioms are among `propext`, `Classical.choice`, `Quot.sound`; the question
was whether a theorem whose proof ran out of heartbeats could still be accepted. On Lean 4.29.1, with
the gate's text in a file of its own: a failing tactic, unsolved goals, a term of the wrong type and a
heartbeat timeout inside a tactic leave the theorem on `sorryAx` (refused); a timeout in the kernel
turns the theorem into an axiom of its own name (refused); a timeout while the statement is elaborated
leaves no constant (the gate fails on the unknown name); a theorem that uses any of these is refused.
In each case the module also fails to build. The one way to see `ACCEPTS` beside a failed proof is a
scratch file that declares again a name it imports: the gate then reads the imported theorem, and the
second declaration is an error of its own.

## S9. Rules only the Python VM enforces

The OCaml VM is the evaluator of record, but the Python text VM (`ftq_vm/sysprog.py`) enforces protocol rules the OCaml VM has no
counterpart for by name: a route before a gate, a decode before a parity read, a pending syndrome, authored lower bounds; 146 of the 169
`ftq_vm` test modules exercise only the Python VM. Whether the OCaml VM covers each rule another way or admits a violation is being
established rule by rule, with a reproducer each; the missing ones are then ported under the rules of this audit
([evaluator inventory](EVALUATOR_INVENTORY_2026-10-11.md)).

**Results (2026-10-11, [rule by rule](VM_RULES_PYTHON_ONLY_2026-10-11.md)).** Of 98 violation/control pairs, 58 Python refusals are refused by
the OCaml VM too; 29 violations in 13 rule families are validated in every configuration. High: a two-qubit gate with no route; a
parity or frame update on a never-decoded bit; a read of a never-written bit. Medium: an undecoded syndrome at program end. None
under-counts the printed schedule; the harm is a listing that omits required work and is validated at a smaller figure. For the
paper listings the staged compiler's checkers (C4, L1, L3, K6, C6) establish routes and decode inputs, so the gap is reachable only
through a compiler fault those miss or a hand edit; "a parity reads decoded bits" has no listing-level checker. Ports await the
owner's decision per rule.

**Every listing of the Python tests, on both VMs (2026-10-11, [section 8](VM_RULES_PYTHON_ONLY_2026-10-11.md)).** 2,290 cases from the
145 Python-only test modules: both VMs pass 1,170 (1,080 with the same figures; the OCaml bound is never below the Python figure),
both refuse 937, only the Python VM refuses 140, only the OCaml VM refuses 43. The 140 are the rule families above and one family
the pairs had missed, the guard rules: a guard's selector is read just before the guard, and the guarded body starts after that
read ends. On the paper listings the read is printed, but in Gidney2025 (93 of 106 guards) and GE2021 (139 of 140) the body starts
before it, in most of them entirely; Cain–Xu complies (74 of 75). The body does wait for the selector's decode, so the under-charge
is one frame-update time (40 ns) per guard. The compiler lane confirmed it as a scheduling artefact and will order the guard after
its read at the next re-recording; the VM gets a report-only count first.

## S10. Evidence that rests on Python evaluators

GE2021's gap-report "program end" figures are `fast_span.py` output and its "idle data kept alive" verdicts `admission.py`'s;
Cain–Xu's runtime at the paper point is saved `sysprog_span.py` output; the shared paper inputs' `VM_AUDIT.json` and GE2021's
`QEC_INPUT_AUDIT.json` rest on the Python VM alone; the root README quotes a Python VM result as "the VM". No paper-point folder takes
a Python result (the OCaml tool `point_folder`, `ftq_vm/ocaml/points`, accepts only the OCaml VM's JSON). Each is to be re-derived from the OCaml VM or the
compiler's report, the Python result kept as an equality check (file:line list in the evaluator inventory).

**Re-derived (2026-10-11).** The shared surface components: the OCaml VM validates the six baseline listings at the figures the
README quoted from the Python VM and refuses the twelve controls (six capacities lowered, six latencies raised); they are cases of
the VM's dune test, and the Python audit and its `VM_AUDIT.json` are deleted. The root README shows the OCaml VM's result on its
example. Open: the GE2021 gap report's program ends and idle verdicts, Cain–Xu's run time at the paper point, GE2021's
`QEC_INPUT_AUDIT.json` (its script calls compiler entry points and an opam switch that no longer exist).

## S11. Copied loop bodies lose the `patch` tag (reported by formalrv-e1, 2026-10-11)

`Sysc_alloc` prints a request as `patch` when its group is in `Sysc_expand.port_groups` under the unit's name
(`sysc_alloc.ml:312`). The passes `peel-first` and `presence-split` (`sysc_opt.ml:369, 396`) copy a loop body and rename the
copy's groups (`<g>#peelN`, `<g>#splitN`); the renamed names are not in `port_groups`, so an encoded block allocated in the copy
is printed as a plain `request_ancilla count=625`. At the current Gidney2025 point (listing `e6f8a2ca`) 10 of the 100 requests of
a 625-qubit block lack the tag, all in `gidneyCompare` (5 in a peeled first trip, 5 in the second range of a split loop); each is
used as an encoded block (25 rounds of the logical-ancilla round helper), and its twin in the other copy of the loop is tagged.

**Why it matters.** The VM charges a `patch` request the `spec maintenance` load while the block is live. The untagged blocks
are not charged, so the services the verdict counts are under-counted over their lifetimes; whether a reported peak moves is not
known yet. GE2021 and Cain–Xu use the same passes and may have it too.

**Repair (the lane's).** The tag is read from the group's origin (the name up to the first `#`), with a dune control; the point
is recompiled and the VM run on the old and the new listing, both verdicts reported. Every recipe with such a copy gets a new
listing.

**Measured (formalrv-e1, 2026-10-11).** `Counterfactual_q1055k_local`, the same VM binary (`33982b32`) and instance, listing
`e6f8a2ca` against `38bf0667` (the fix, `a9b55640`: the 10 requests in `gidneyCompare` and their releases gain `patch`; every time
is unchanged and the compile report identical). Both are `RESOURCE_VALIDATED`. Of the verdict's 121 fields other than
`cpu_seconds` and `source`, four moved: `location.block_ns` and `location.block_ns@Surface` by +6,566,183,208,000 ns (+0.0012%),
`location.block_rounds` and `location.block_rounds@Surface` by +6,108,077,403. The run time (1,329,916,489,866,629 ns), the peak
qubits (1,054,214), every service reservation, the classical-memory figures and the operation counts are equal. So on this point
the under-count was in the time the ten blocks spend as encoded blocks, which the noise budget reads, about one part in 82,000,
and no reported peak was affected. The other Gidney2025 points, GE2021 and Cain–Xu have not been compared; the severity above is
for what was measured.

**For the VM.** The charge depends on a flag the listing prints, and nothing in the evaluator of record checks the flag: a block
on which a round helper runs its rounds and that was requested without `patch` should be a finding of the VM itself (a rule for
the list of `VM_RULES_PYTHON_ONLY_2026-10-11.md`, report first). Agreed form (formalrv-e1): the first argument of a call to a
logical-ancilla round helper (`surfaceRoundLogicalAncilla__<Code>`; the data kind's first argument is a block of the data
register and has no request) is the base of a live request of that code's `n` qubits, and that request carries `patch`; counted
per request (10 on `e6f8a2ca`, 0 after the fix). The same question from the other side is counted too: a `patch` request held
longer than one round on which no round helper is ever called.

## S12. The `requires` do not make the primes a residue system (found by the proof of T4, 2026-10-11)

**Claimed.** The Gidney2025 program's `requires` (64 conjuncts of `main.spec.prog`) are the conditions under which its
approximate modular exponentiation is correct.

**What holds.** No conjunct says that the `pAt(i)` are primes that differ from each other, or pairwise coprime. The per-prime
clauses hold index by index, and the two clauses on `resProd(P)` see only the product. A table that lists one prime twice
satisfies every clause and has `contribOf(resProd(P), p) = 0` for that prime, so the sum of contributions no longer reconstructs
the value modulo the product (`not_crtUnits_of_repeated`, `HoareResidueReconstruction.lean`). On the design's toy instance the
accumulator word is then at cyclic distance 256 = T/2 from the ideal word, against a bound of 54 and a worst case of 12 with
distinct primes.

**What the proof needs.** `CrtUnits T P := ∀ i < P, crtCoefficient (resProdN T P) (T.pr i) % T.pr i = 1`: each prime's
contribution is 1 modulo that prime. It alone forces pairwise coprimality (`CrtUnits.coprime`), and distinct primes imply it
(`crtUnits_of_distinct_primes`). T4 (`eA_near_eI_of_crtUnits`) carries it as a hypothesis. At the paper point it is proved:
the 21,696 primes are strictly increasing (`RSA2048Residue/Distinct.lean`, `paper_point_crtUnits`), so
`paper_point_accumulator` has no hypothesis left.

**Decided (owner, 2026-10-11).** The program states it: a 65th conjunct `∀ i < P . contribOf(resProd(P), pAt(i)) % pAt(i) = 1`,
appended to the `requires` of `main.spec.prog` so that no existing conjunct changes its index. The alternative, a Lean
hypothesis discharged at the point, would have left a printed `requires` that an instance can satisfy while the program computes
a wrong value. To do: the line and the regenerated `.qppm` and `.qec` stages in one commit (with the compiler lane), the 65th
case of `paper_point_satisfies_parsed_requires`, `CrtUnits` derived from the parsed `requires`, and T4 without the hypothesis;
after the proof unit that is running against today's text, so that the 139 modules that read the program re-elaborate once.

**Lean side done (2026-10-11).** The text carries the conjunct (`main.spec.prog`, regenerated `main.spec.qppm`; the `.qec` does not
carry the program's `requires`). In Lean:
- the clause and its meaning: `HoareResidueReconstruction.crtClause` is the parsed text of the conjunct, and
  `holds_crtClause_iff` proves that at a context carrying the tables it holds exactly when `CrtUnits` does (each prime at least 2);
- the pin and the derivation: `TopFramed.c64 : conj 64 trow.requires = crtClause` (`rfl` against the parse) and
  `TopFramed.crtUnits_of_top`, which gives `CrtUnits T (u "P")` from the parsed `requires` (`Composition/Success/AccumulatorDeviation`);
- T4–T6 without the hypothesis: `eA_near_eI_of_top`, `eA_near_eI_on_S2_of_top`, `wordDist_eA_eI_le_of_top`,
  `sqrt_progMass_ge_of_top`, `progMass_ge_sq_of_top`. The forms with `hcrt : CrtUnits …` are kept: `eA_near_eI_of_crtUnits`,
  `eA_near_eI_on_S2`, `wordDist_eA_eI_le`, `sqrt_progMass_ge_of_crtUnits`, `progMass_ge_sq_of_crtUnits`;
- the two points: the 65th case of `ResourceWitnessAdmissible.adm_of_tables` from `adm_crtUnits` (the six fixture primes are
  distinct), and of `PaperPointRequires.paper_point_satisfies_parsed_requires` from `paper_point_crtUnits`, which moved into
  `PaperPointRequires.lean` under its name. The paper point's T4–T6 (`paper_point_accumulator`, `paper_point_masked_distance`,
  `paper_point_sqrt_progMass`) now go through the forms from the `requires`;
- the count pins read 65 (`WitnessPoint.conjunct_count`, `gidney2025_requires_conjunct_count`, `TopFramed.nconj_t`,
  `HoareArithmeticAdmission.tab_mem`). No conjunct changed its index.

## S13. Examples the evaluator of record refuses (found by the deletion of the Python drivers, 2026-10-11)

The owner's decision of 2026-10-11 deleted the Python audit drivers and the JSON records they wrote (`2e3b9a32`: 173 Python
files, 143 records; Python files 557 to 384). Every README that cited them was rewritten against the OCaml VM. What that showed:

**Committed listings the OCaml VM refuses.**
- `Examples/GE2021Const/cPrepConst.sysprog`: `GADGET_BUDGET` (reservation 2,161 against a declared 81). Of the deleted
  driver's 254 witness variants 16 validate and 238 are refused. The README's "admitted schedule" is a Lean result, not a VM one.
- `Examples/CallMemory/reverse_touching.sysprog`: `CAPACITY_NOT_ADMITTED` (4 qubits reserved on a 2-qubit machine); the README
  table gave a reserved peak of 2. This is the call-storage difference of S9 (the OCaml semantics are the rule of record).
- The four listings of `Examples/CompiledTextGuards` and the four of `Examples/FrameNativeChart`: `DUPLICATE_OPERAND`, a guard
  whose selector groups overlap. None of those subjects' controls reaches its own rule under the OCaml VM.

**A count that was an artefact.** `syndrome_never_decoded` read 2,382,107 on
`Examples/GE2021Masked/{cPrepMasked,contracted,outlined}.sysprog` under the first report-only step. Under the frame-by-frame
reading of the second step it is 0: the earlier figure was gaps of a hull, as on the Gidney2025 point.

**Claims removed because nothing reproduces them.** The numerical state-vector audit of `EncoderWords`; the 100,000-call
benchmark paragraphs; the table of small surgery regressions of `PaperInputs/GE2021`; `StreamingMaintenance`'s byte identity
and 106-instance family comparison; about fifteen groups of controls of `GE2021Readout` that existed only inside deleted
drivers; the independent stabilizer encoder audit of `GE2021Preparation`; every count of clean checks, paths, tests and seconds
that only a record held.

**Backed by VM runs made during the rewrite, not by committed cases.** The mutation controls of GE2021PreparationShared,
GE2021Preparation, GE2021Masked, SharedPreparation, GE2021Readout, GE2021Round, RoutingLadder and ScalableLifetimeSelection,
part of CompactGuardedFrames, and the large-witness runs of CompactRouting, NestedCompactRouting and StreamingMaintenance. They
need cases in `ftq_vm/ocaml/test/cases` or their sentences go.

**The controls are cases (2026-10-11, `a3107030`).** For GE2021Round, RoutingLadder, ScalableLifetimeSelection,
SharedPreparation, GE2021Preparation, GE2021Masked, GE2021Readout, GE2021PreparationShared, CompactGuardedFrames,
CompactRouting, NestedCompactRouting and StreamingMaintenance, every README sentence about the resource VM was put to the
VM: 242 cases in `ftq_vm/ocaml/test/cases` (the mutations taken from the deleted drivers), and each README names its case
file. Most claims held. The ones that did not, now corrected:
- GE2021Round. "100 more resident data qubits add exactly 100 to the peak": the VM refuses that listing (`PROGRAM_BUDGET`,
  1,458 against 1,457) and validates it with the budget raised. "A one-nanosecond overlap is refused only for routing": it is
  refused on three sums in turn (routing 24 against 12, ancilla preparation 36 against 20, then 1,987 qubits against a
  budget of 1,358). "Recomputing the input interval at 96 bits/us admits one round": only with the run-time budget
  recomputed too.
- GE2021Masked. The count 2,382,107 of `syndrome_never_decoded` stood in three places; the VM counts 0 on all three listings
  (the artefact above), and without the preparation's decode it counts 58,968, not 2,441,075.
- GE2021Readout. A table described a listing that is not committed; an instruction count of 1,481,505 where the VM prints
  1,645,782 (an upper bound that includes optional branches); "peaks of 12 gates, one decoder" where the VM, in the mode of
  record, reserves the printed contracts (96 gates, 12 decoders).
- GE2021Preparation. Its own `input.sysprog` takes 15 s per run, so no case runs it: the sentences about it are gone and the
  README points at the cases on the shared form. Run by hand it validates at 1,457 qubits and 9,813,580 ns, as the README
  had said.
`GE2021Masked/RESOURCE_HANDOFF.md` and `GE2021Readout/CONTRACT.md` hold similar sentences that were not put to cases
(what they said about Lean certificates went with the Lean modules on 2026-10-12, S5).

**Open.** Whether each refused listing is repaired (regenerated by today's compiler so that the VM admits it) or the example is
deleted; the handoff documents named above; and the Python that the sweep left because something still imports it
(`scripts/vm_audits/audit_cainxu_code_blocks.py` and `audit_resource_paper_scale.py`, 69 test modules).

## S14. The `outcomes` event reads the two frequencies bit-reversed (found while scoping T7, 2026-10-11)

**Claimed.** The top row's `outcomes` column (`main.spec.prog:56-60`) is the Ekerå–Håstad success event on the two measured
frequencies: `Pr[ehGoodPair(mx - my, my, ehLogD, wordRev(mx, c[cb, cb + mx)), wordRev(my, c[…])) ∧ wordRev(mx, c[cb, cb + mx)) ≠ 0] ≥ 1/8`.
`TopOutcome.t_source_outcome_iff` evaluates `c[cb, cb + mx)` as the record word with record `cb + j` at bit `j` (`bitWord`) and
`wordRev` as `bitReverseVal`, so the proved meaning is `1/8 ≤ Σ_M [goodM M]·topDist M` with
`goodM u M = EHGoodPair … (bitReverseVal mx (M % 2^mx)) (bitReverseVal my (M / 2^mx)) ∧ …` (`TopDist.lean:32`).

**What holds.**
- `gQftMeasure` measures data wire `base + w − 1 − u` at stage `u` into record `cb + u` (`gQftMeasure.prog`), with the parsed
  phase `qftReadPhase(w, g, r, x)`. Proved: with `w ≤ g` that phase is `exp(2πi·x·r/2^w)`, `x` the data word and `r` the record
  word, both least significant bit first (`Readout/Fourier/QftReadPhaseKernel.ω_P_kernel`, `Composition/Success/TopQftKernel.qφ_kernel`).
  So record `u` holds bit `u` of the frequency: the record word is the frequency itself. With `g < w` the rotations of the stages
  `d ≥ g` are dropped; that perturbs the phases (the gap T7 bounds) and does not reorder bits.
- The gadget's own `ensures` puts `wordRev(w, r)` on the data wires and `r` on the records. The event reads the records and
  applies `wordRev` again.
- `idealMass` and `ehProb` take the frequency (`ModularFourier.modular_fourier_sum_eq_ehProb`: amplitude
  `exp(−2πi(a·j/2^(ℓ+m) + b·k/2^ℓ))` on the label `g^(a − d·b)`). The sign differs from the program's and does not matter: the
  event and `j ≠ 0` are invariant under `(j, k) ↦ (−j, −k)`.
- Numbers (the phase formula `a`, `term`, `P`, `ω` transcribed from `HoareQftMeasureState`; state
  `Σ_{a < 2^mx, b < 2^my} |a, b⟩|g^a·h^b mod p⟩`, `h = g^(−d)`, value register measured; `m = mx − my`, `ℓ = my`):

  | p, g, d | m, ℓ | gradBits | event at the readout words | event at their reversals (the program's) | density of good pairs |
  |---|---|---|---|---|---|
  | 1009, 11, 5 | 3, 3 | ≥ 6 | 0.447 | 0.186 | 0.076 |
  | 10007, 5, 11 | 4, 4 | ≥ 8 | 0.404 | 0.038 | 0.035 |
  | 10007, 5, 11 | 4, 4 | 3 | 0.334 | 0.041 | 0.035 |
  | 1000003, 2, 23 | 5, 5 | ≥ 10 | 0.381 | 0.024 | 0.017 |

  The total mass is 1 in every row, with the truncated phases as well (`TopFamComplete.fam_complete` proves that). The program's
  event falls to the density of good pairs, about `2^(−ℓ−1)`; at the paper point `ℓ = my = 128`.

These masses are computed, not proved; the scripts are session scratch (`check_bitorder.py`, `check_bitorder2.py`,
`check_bitorder3.py` under `D:/formalrv_work/soundness-20261010/s2stage6/`) and are not in the repository. What is proved is the
readout's frequency.

**Consequence.** On this evidence `1/8 ≤ progMass` does not hold for the program as specified, after the S2 repair as before it,
and `Assumption2Gap` is false for a second reason. Of the S2 derivation, T1–T6 do not depend on the event
(`TopWordMass.sqrt_wordMassOn_sub_le` holds for every event on the readout words) and T7 can be stated the same way; the
assumption (`maskedIdealMass`, design §4b), T8 and T9 need the event at the frequencies.

**Checked by the program's lane (formalrv-e1, 2026-10-11), from the program text alone.** `qftReadPhase(w, g, r, x)/2^g ≡ x·r/2^w
(mod 1)` over all `x` and `r` for `(w, g)` = (3,3), (4,4), (4,6), (5,5), and false with `wordRev` applied to either word. The data
word is the exponent with its least significant bit at `expBase` (`gLoop1`'s window addresses, `winBitG`, `winBitH`), and stage
`u` measures the top wire first into record `cb + u`, the order in which a semiclassical transform yields the frequency's low
bit first. So the event applies to the records the correction that belongs to the data wires. The event has had `wordRev` since
the generalized program came in (`83b491e2`); no note argues for it. Nothing of that lane reads the column (no checker, pass, VM
rule, listing, resource figure or point folder). The third `wordRev`, in `≠ 0`, is harmless and goes with the other two. At the
point the gradient has fewer bits than the registers (`g < w`), so the readout is the banded transform: the record word is
still the frequency, and the 1/8 has to be argued for that transform (T7).

**Decided (owner, 2026-10-11): drop `wordRev`.** The event reads `c[cb, cb + mx)` and
`c[cb + mx + (mx-1)*(gradBits-1), … + my)` as recorded, and `c[cb, cb + mx) ≠ 0`. Prepared with the S12 conjunct on one branch
(`main.spec.prog` and the regenerated `main.spec.qppm`; the `.qec` does not carry the column and is unchanged, so no listing, no
resource figure and no point folder moves). To do: the Lean side (`TopOutcome`, `TopDist.goodM`, `TopDist2` and what imports
them), then T7 for the banded readout, T8 and T9 for the corrected event. The outcome event of Cain–Xu reads its record bands
directly; GE2021's top specification has no `outcomes` column.

**Lean side done (2026-10-11).** The text carries the event (`main.spec.prog`, regenerated `main.spec.qppm`). In Lean:
- the parsed event: `TopOutcome.tPred` is the parse (`t_outcomes`, `rfl`) with the two record bands in place of `wordRev` of them;
  `t_source_event_iff` and `t_source_outcome_iff` read it as `EHGoodPair (mx − my) my ehLogD w₁ w₂ ∧ w₁ ≠ 0` with `w₁`, `w₂` the
  two record words (`bitWord`, record `base + j` at bit `j`), and no `bitReverseVal`;
- on the record distribution: `TopDist.goodM u M = EHGoodPair (mx − my) my ehLogD (M % 2^mx) (M / 2^mx) ∧ M % 2^mx ≠ 0`, and
  `TopDist2.top_outcome_iff`, `TopRow4.top_outcomes_iff` state `1/8 ≤ Σ_M [goodM M]·topDist M` for it;
- the top theorems kept their structure through this change (`TopRow4`,
  `Compilation/{TopSemantic,ArtifactMeetsSpec,ArtifactMeetsSpecCT,EndToEnd,PrintedSpec}`, `Validation/PaperPointEndToEnd`); their
  hypothesis was swapped afterwards (S2 above);
- the copies for the resource row `gTopReq`: `OutcomesChain.source_event_iff`, `source_outcome_iff`, and the shared
  anti-vacuity results of `Audit/Semantic/Shared`: `TrivialFails.g25Pred` (the pin of the parsed event, without `g25Word1`,
  `g25Word2`), `ShorSucceedsWithBoundedProbability.g25_first_word_is_a_band_read` (was `…_is_a_wordRev_of_a_band`) and
  `zeros_record_fails_the_event` (an all-zero record fails the event because the band `c[cb, cb + mx)` reads 0), so a
  trivial circuit still fails the column (`trivial_program_fails_the_gidney2025_obligation`, statement unchanged);
- what still uses the reversal: `gQftMeasure`'s own `ensures` (`wordRev(w, r)` on the data wires; `HoareQftMeasureValues`,
  `QftFramedParse`, `OutcomesChain.readout_reverse_eq`), which is correct and unchanged, and two facts about the program's
  `wordRev` define that the event no longer uses (`ShorSucceedsWithBoundedProbability.gWordRev_lookup`, `wordRev_of_zero`).

`FormalRV.Targets.Gidney2025` and `FormalRV.Targets.AuditShared` build with both changes (5,766 jobs, no error; 1,043 modules
re-elaborated). T9, T7 and T8 followed (S2 above).

## S15. Guarded bodies started before their selector was read (numbered 2026-10-11; first reported under S9)

**What was found.** The Python analysis `guard_dependencies` requires the classical read of a guard's selector just before the
guard and every statement of the body at or after that read's end. A census of the paper listings
([rule report, section 8](VM_RULES_PYTHON_ONLY_2026-10-11.md)): Gidney2025 93 of 106 guards and GE2021 139 of 140 start their body
before the printed read ends, most of them entirely; Cain–Xu complies. The body did wait for the selector's decode, which is
what the OCaml VM checks, so the under-charge is one frame-update time per guard.

**Cause (compiler lane).** The scheduler tied a guard only to its selector's cells; the read writes no cell, so nothing ordered
the two, and a packed guard was placed by its footprint with the read after it.

**Fix (formalrv-e1, branch `g25-guard-read`, `c7c08390`, not landed at the time of writing).** A packed guard starts no earlier
than its read's end, the late placement keeps the read before its guard, and a loop's pitch counts a guard from its read; dune
control `compiler/test/guard_after_read`; the third part closes two `gQftMeasure` loops whose trips overlapped by one read
(40 ns). Measured by the lane on the current Gidney2025 point with the whole fix (listing `4d780dc3`, was `38bf0667`; same VM,
measured services): 106 of 106 guards start at or after their selector read's end (before: 5 of 106, the largest shortfall
664,088 ns); `RESOURCE_VALIDATED`, run time 1,329,924,602,133,029 ns, still 15.39 d (+8.11 s per shot, +0.00061%;
+373,760 ns per prime); the peak of 1,054,214 qubits and the six service reservations are unchanged; of the verdict's 123
fields 11 others move (the block-time and qubit-time totals by +0.0006%, the record count of the classical-memory breakdown by
−1).

**Landed (2026-10-11).** The fix is `7a7f335c` (test `compiler/test/guard_after_read`), and `Counterfactual_q1055k_local` is
re-recorded in `16d038ce` (listing `4d780dc3`; 2,504 of 361,770 lines change, start times, periods and spans only). The
Cain–Xu lane's reference round with its own build reproduced that listing byte for byte; GE2021's title compile moves
`ae737a0a` to `2fedd750` (times only, declared run time +0.00175%, the compiler's report identical).

**Still carrying early guards.** Every listing compiled before the fix until it is recompiled: GE2021's installed listing
and the other Gidney2025 point folders. And one correction to the census above: "Cain–Xu complies" holds for the listing the
census read, not for every Cain–Xu listing: in the lane's one-gadget lookup reproducer three selector reads were printed 86 ms
after their guard's first start, and with the fix they are one frame update before it.

**Open.** The VM's own report-only count (guards whose body starts before their selector read ends; guards with no read), which
should read 0 on the re-recorded listings; then the owner's decision on enforcing it.

## S16. Cain–Xu: the decoded program's row, open for one commit, and no listing (2026-10-11)

Owner decisions of 2026-10-11: there is one Cain–Xu program, the decoded-lookup rewrite (`decodedQROMSegCoh` and its five
parts in place of `unaryQROMSegCoh`), committed with its end-to-end theorems conditional on a named hypothesis that is
discharged afterwards.

- **The hypothesis, and its discharge.** In the commit that landed with S12 and S14 (`8de45095`), `CxLA.LaRunwayRow` (every
  parsed call of `cxLaRunwayAt` lowers and meets its row) was an explicit first argument of `lax_parsedCall`,
  `lwx_parsedCall`, `max_parsedCall`, `mulx_parsedCall`, `mex_parsedCall`, `CxTop.cx_top_semantic`, `artifact_meets_spec`,
  `artifact_meets_spec_ct`, `artifact_meets_spec_e2e` and `artifact_meets_printed_spec`: no `sorry`, no axiom, the gap in the
  statement where a reader sees it. The lane's second landing proves the decoded lookup's row (`CxDQ.dq_parsedCall`; eight new
  modules under `Audit/CainXu2026/Semantic/FullState/Lookup`, `QParamSpec/Basis/AscGateFrame`, GE2021's
  `FullState/Lookup/GateFrame`), and `CxLA.LaRunwayRow` and every argument that carried it are gone from the ten theorems.
  `FormalRV.Targets.All` builds with it (12,079 jobs, no error).
- **The listing and the VM (2026-10-12).** The installed stages compile with the compiler's heap budget (`FORMALRV_HEAP_BUDGET_MB=8500`: 779 s, 10.0 GB; a listing of 706 MB, md5 `0d49e288`, kept outside the tree until the VM has judged it; the Cain–Xu lane). The resource VM's first full run on it, at the paper point with the options of record and no time limit, walked 145 million nodes in 8,698 cpu-s (peak 5.9 GB) without refusing a resource rule and then stopped with `NONUNIFORM_LOOP`, "loop partition could not be localized (loop#3116%2=0 at 296)". That was a gap of the VM, not a judgement of the listing: `cxModExp`'s multiplication loop (606 trips) swaps two registers every trip and addresses the exponent window by code block, a quotient that changes at trips 296 and 592; the VM walked the loop by residue class and had no rule for a range split inside a class (the refusal of probe `a4` in `docs/design/VM_PEAK_STAIRCASE.md`, open since 2026-10-06). Fixed: an `every` loop takes the request, cuts its region at the pivot and walks each part again (`ftq_vm/ocaml/test/cases/residue_range_splits.cases`; on small listings the figures equal those of the same statements written out). Cain–Xu still has no resource verdict, and none of the figures quoted for it before 2026-10-11 describes the program of record.
- **The first verdict (2026-10-12, 12:04 to 12:52).** With that gap closed and the ladders' `case` kept (the changes of `docs/design/VM_COMPILER_PERFORMANCE.md`, section 2026-10-12), the whole one-zone listing (the compiler's output, md5 `ec4a7ec0`) at the committed paper point ended by itself after 2,748 cpu-s, 8.8 GB: `GADGET_BUDGET: cxModExp runtime: reservation 99553134567845640000 exceeds limit 4000000000000000000`, at the program's call of `cxModExp`. The VM walked the preparation and all 606 multiplications; it did not reach the inverse Fourier transform, and a refusal carries no qubit peak. The binary is the build of this branch at the check-mode fix (source digest `c3df7995`): it gives the recorded verdicts of Gidney2025 and GE2021, agrees with itself in self-check mode and with its four changes switched off on an arm-cut Cain–Xu listing, and was reviewed by a second session. 4·10^18 ns was also the largest limit a contract could state (a native integer); the VM now reads a contract's times as naturals of any size, the staged compiler's reader does not yet. The record is in `FormalRV/Audit/CainXu2026/Resource/System/README.md`.
