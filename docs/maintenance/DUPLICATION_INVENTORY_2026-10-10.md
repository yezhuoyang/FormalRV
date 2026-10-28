# Duplication inventory, 2026-10-10

[Documentation guide](../README.md) · [Soundness audit](SOUNDNESS_AUDIT_2026-10-10.md) · raw lists (a dated snapshot): [`duplication-2026-10-10/`](duplication-2026-10-10) · open items after the reorganization: [REORGANIZATION_2026-10-28.md](REORGANIZATION_2026-10-28.md)

Read-only survey of `C:\Users\yezhu\GitRepos\FormalRV` at `9da114a3` plus the uncommitted work in the shared tree. Nothing was edited or built. Paths are relative to `FormalRV/` unless they start with `scripts/`, `compiler/`, `ftq_vm/` or `docs/`.

"Users" counts Lean files that name the identifier in code, outside the defining file; for generic names (`Prog`, `Triple`) only files that import the defining module. A "tie" is a theorem whose statement names both functions; none found does not prove none exists.

## Owner decisions (2026-10-10)

- **Listing evaluators.** The OCaml VM (`ftq_vm/ocaml/resource_vm.ml`) is the evaluator of record. The Python evaluators (`sysprog.py`, `backend/`) become test-only oracles, named and placed as such. *Status 2026-10-11:* `backend/` is deleted (a retired listing dialect; reference check in `docs/codemap/findings.json`), and the guard's baseline has one `oracle` line left, `ftq_vm/sysprog.py::execute`. By the owner's later rule (no Python checkers, `docs/design/PYTHON_TO_OCAML_MIGRATION.md`) `sysprog.py` is not placed as an oracle: it is retired once its rules and tests are in the OCaml VM, and its documents say so. `System/VM.lean` stays only if tied to the interpreters the proofs use; otherwise it is documented as a model.
- **Modules outside every target.** Delete those that no doc, script, CI file or importer names (after a per-module check); repair the cited ones and add the repaired suites to a build target.
- **Per-example boilerplate.** Each repeated theorem shape becomes one lemma over the example's data; the examples call it. It is not exempt from the duplicate-lemma guard.
- **Call-memory `Triple`.** It is a different judgment: rename it. `Hoare.Triple` is the only triple; the guard refuses any new triple-shaped definition not built from it.
- Still open: whether `QECProg` and `PPMProg` are stages or rivals; `compile`/`compileK`/`compileKW` as one compiler or rails; whether `.qec` and `.sysprog` specs stay resource-only; which twin of each pair survives.

## Baseline and state of the guards

| Measure | Today |
|---|---|
| Lean files, size | 5,148, 75.4 MB |
| Files over 500 lines | 438 |
| Largest folder | `Examples/CompilerExport`, 291 Lean files |
| Modules outside every build target | 1,344 (1,021 build, 29 fail, 294 blocked) |
| Duplicate-lemma groups | 338 identical, 102 similar; 246 are real |
| Identical duplicated definitions | 478 groups (92 general, 132 audit, 254 examples) |

At the time of the survey every duplication guard failed or was unwired, so none refused a new copy (the table below). Since `9d971e2f` (2026-10-10) all of them pass as ratchets through one runner, `python scripts/check_duplication.py` (10 categories; baselines: 32 syntax sites, 47 `Circ` and 30 `QParamPPMAST` semantics, 23 triple sites, 90 cost functions, 23 evaluators with roles, 32 spec sites, 565 duplicated lemma names, 1,344 modules outside targets), and they run in CI as a job of their own.

| Check | In CI | Result today |
|---|---|---|
| `check_one_syntax_per_layer.py` | no | exit 1: 21 of 37 baseline names no longer exist; scans only `PPM`, `Descent`, `QEC`, `System`, `Codegen` |
| `check_one_grammar.py` | yes | exit 1: `Exercise/programs` no longer exists |
| `check_semantics_rails.py` | yes | exit 1: 66 hits, 39 off the list, 12 stale lines |
| `check_spec_one_home.py` | no | exit 1: its "one home" is the spec AST with 3 users |
| `check_one_semantics.py` | no | exit 0; its text on spec interpreters is out of date |
| `check_duplicate_theorems.py` | no | report only |

At the time of the survey the Lean CI job stopped at an earlier step (finding S4 of the soundness audit), so the two wired checks did not run either.

## 1. Syntax

| Language | Type | Site | Users | Role |
|---|---|---|---|---|
| `.prog` | `Circ` | `QParam/GateLang.lean:536` | 563 | current; not scanned by the ratchet |
| `.qppm` | `QParamPPMAST` | `QParamPPM/Ast.lean:220` | 377 | current; not scanned |
| | `PPMStmt`, `PPMProg` | `PPM/Syntax/Program.lean:78, 137` | 29 | older ground target; the ratchet's "ground syntax" |
| | `Rot`, `RotProg` | `PauliRotation/Syntax.lean:59, 71` | 41 | rotation IR; not scanned |
| | `PPMSym`; `RotNProg`; `StabProgram` | `Descent/Parametric.lean:40`; `Descent/AngleDepth.lean:187`; `PPM/Compiler/StabProgram.lean:54` | 1; 1; 3 | rivals |
| `.qec` | `Stmt`, `Prog` | `QParamQEC/Syntax.lean:123, 145` | 310 | current (image of `qec_ast.ml`); not scanned |
| | `QECStmt`, `QECProg` | `QEC/Kernel/Syntax.lean:234, 348` | 43 | "resource projection"; the ratchet calls it a stage |
| | `QecStmtS`, `QecProgS` | `QEC/Parametric/Syntax.lean:64, 85` | 14 | rival |
| | `QecStmt`, `QecProg` | `QEC/Parametric/Lower.lean:134, 161` | 0 (`lowerProg`: 8) | rival |
| | `PhysStmtS`, `PhysProgS`; `LSProg` | `QEC/Parametric/PhysProg.lean:56, 63`; `Surgery.lean:94` | 1; 4 | rivals |
| | `Circ := List Nat` | `QEC/FrontendAlgebraic.lean:129` | 16 | a circulant, not a program |
| `.sysprog` | `SysProg` | `System/SysProg.lean:487` | 1,117 | current |
| pass-internal | `VProg`, `RProg`; four `Prog` | `Compile/Passes/Select.lean:292`, `Resolved.lean:374`; `Compile/SysPasses/{Allocation:30, Keep:26, Spans:33, Syscall:65}` | 59, 7, local | `SysPasses` is claimed by formalrv-45 |

Ratchet count today: PPM 5, QEC 10, System 1 (declared 20, 15, 2). Readers and printers: `.prog` one of each (`QParamSpec/Parser.lean:1722`, `Show.lean:225`); `.qppm` two readers (`QParamPPM/File.lean:372`, `Compile/Artifact/ArtifactRead.lean`); `.qec` four readers into three ASTs (`QParamQEC/Parser.lean` into `QecStmtS`, `ParserProgram.lean:226` into `List QECStmt`, `File.lean:3160` into `QECProg`, `ArtifactRead.lean` into `Syntax.Prog`) and three printers; `.sysprog` one of each (`QParamSys/Parser.lean:924`, `SysProg.pretty:747`).

**Canonical home.** One type per language: `Circ`, `QParamPPMAST`, `QParamQEC.Syntax.Prog`, `SysProg`. They are the images of the OCaml ASTs, the audits use them, and they have the most users.

**Migration.** (1) S: repair the ratchet. (2) S: delete `PhysProg.lean` with `PhysProgCorrect.lean`; then `RotNProg` and `PPMSym` once their single users are re-expressed. (3) S: rename the QEC `Circ` to `Circulant` (16 files); the rails check then needs no import filter. (4) M: move `PKind` and `GateS` into `QParamPPM/Ast.lean`, which today imports `PPM/Syntax/Program.lean` and `Descent/Parametric.lean` (the home of `PPMSym`). (5) L: one `.qec` reader; `QParamQEC/File.lean` (3,537 lines) targets the kernel AST. (6) L: retire `QecStmtS` and `QecStmt` (52 modules of `QEC/Kernel` and `QEC/Parametric` are marked legacy in the code map).

**Guard.** Extend `check_one_syntax_per_layer.py` to scan `QParam`, `QParamPPM`, `QParamQEC`, `QParamSys`, `PauliRotation`, `Compile/Passes`, `Compile/SysPasses` and to mark one name per language canonical; make clause 3 of `check_one_grammar.py` count file readers and printers per language.

**Owner decisions.** Is `QECProg` a stage or a rival? Does `PPMProg` stay as a ground target? Are pass-internal IRs allowed with a baseline line each?

## 2. Semantics

**`Circ`.** Canonical path: `Circ.instantiate` (`GateLang.lean:2636`; NORM.md's line numbers are stale), then `Circ.toBaseCom` (`Shor/Program/GateLangLower.lean:69`, 380 users), then `c_eval` (`Core/DensitySem.lean:53`, 681 users). The check finds 38 definitions and 28 aliases. The 28 aliases are name collisions: rule C matches any `X.lower` against the listed `CoherentPPM::lower`, and these are `.qppm` to `.qec` lowerings. The allowlist has 39 lines (NORM.md says 42): 12 stale, 27 live.

| Family | Sites (users) | Tie to the canonical path |
|---|---|---|
| second `BaseCom` lowering | `toBaseComFF` `Shor/ProgramAdapters/Semantics/BaseCom/CircBaseComFF.lean:121` (3) | `toBaseComFF_eq_toBaseCom_of_dPhase` on a fragment; `rails_diverge_at_general_ctrl` proves disagreement |
| unitary | `circUnitary?` `QParam/Unitary.lean:295` (3); `denoteU` `Shor/ProgramAdapters/DenoteU.lean:139` (0) | `circUnitary?_eq` (rfl); `denoteU`: none |
| bit functions | `Circ.applyNat` `GateLang.lean:708`, `Circ.denote :1795`, `runAt :1735`, `runOn :1774`, `runOnC :1782`, `runOn? :1790` (0) | among themselves (`denote_eq_applyNat`, `runAt_denote_agree`); to `c_eval` only per gadget |
| measured | `dSem` `…/Measured/CircMzFragment.lean:1444` (4); `dSemR` `…/BaseCom/RecordFragment.lean:293` (0) | `dFrag_channel_dSem` on a fragment; `dSem_denote_diverge_at_cif` proves disagreement with `denote` |
| gate IR | `Circ.toGate :754` (27), `toGate? :1869` (helper of `toBaseCom`), `toEGate` `…/Gate/CircEGateBridge.lean:215` (1) | `denote_eq_eapply_eflat` |
| probability | `denoteShorProgram` `Denote.lean:171` (1), `denoteProbU` `DenoteU.lean:229` (2) | `denote_shorProgram_eq`; none |
| to ground PPM | `toPPM?`, `toPPMI?`, `toPPMH?`, `toPPMNE?`, `rots?`, `rotsI?`, `rotsH?`, `toPPMSym`, `lower`, `lowerIn`, `lowerPooled` (`Descent/{PPMCompile, CallInv, Prims, PPMNonVacuous, Parametric, CoherentPPM}.lean`) | `toPPMNE?_eq`, `rotsI?_eq_rots?`, `toPPMSym_elab`; the rest none |
| to `.qppm`, unseen by the check | `Circ.toQParamPPMAST` `Descent/CoherentPPM.lean:808` (35), `toPPMPending :696`, `compile` `Descent/Passes/AllocFunction.lean:419`, `compileK` `Passes/Kernel.lean:102`, `compileKW` `Passes/CczLeaf/Level.lean:298`, `compilePPM` `QParamSpecPPM/Surface/PPMCompileNorm.lean:29`; also `Circ.denoteP` `QParamPPM/Denote.lean:652` | `compileK_eq`, `compileKW_false_eq` |
| new, off the list (11 with `lowerIn`) | `leafCom` `Descent/Passes/GroundParity.lean:179`; `cellCom` `GroundSource.lean:309`; 8 definitions in `QParamSpecPPM/ScopedPackets/` | `cellCom` is `(c.toBaseCom …).getD Com.cskip`; the rest not checked |

**Other IRs.**

| IR | Canonical candidate | Others |
|---|---|---|
| `BaseCom` | `c_eval` | `nd_eval` `Core/NDSem.lean:49` (no tie found); `krausList` `QParamSpec/Hoare/KrausForm.lean:37` (`c_eval_eq_krausApply`); `comUnitary` `Shor/ProgramAdapters/SignedCircBridge.lean:46` (`c_eval_pure_of_comUnitary`) |
| `BaseUCom` | `uc_eval` `Core/UnitarySem/UnitarySemantics.lean:406` | a second `uc_eval` on states, `Shor/MainAlgorithm/QuantumAndContinuedFractions/QuantumPrimitives.lean:92`, defined from the first |
| `Gate` | `Gate.toUCom` `Core/GateToUComDef.lean:29` | `Gate.applyNat` `Arithmetic/Correctness.lean:190` (`uc_eval_toUCom_acts_on_basis`); `gateCom` `QParamSpec/Basis/Rail.lean:2621`; `gateRots` `PauliRotation/Compiler/GateBridge.lean:52` |
| `EGate` | `EGate.toCom` `Shor/EGateToUnitaryBridge.lean:152` | `EGate.applyNat` `Shor/MeasUncompute.lean:50` (`eGate_toCom_basis`); `lowerEGate` |
| `QParamPPMAST` | `groundDenote` `Descent/Passes/GroundEndpoint.lean:329` (25; `artifact_means_source`) | `ppmDenote` `QParamSpecPPM/Semantics/Obligation.lean:80` (14); `denote`, `denoteExact` `QParamSpecPPM/Allocator/ScopedInterpretation.lean:22, 33`; `Synthesis.denote` `QParamPPM/Synthesis.lean:61`; `toBaseComVia` `QParamPPM/ToCirc.lean:421` (0); value semantics `QParamPPMAST.denote` `QParamPPM/Denote.lean:132`. All reach `Circ.toBaseCom`; no tie between `groundDenote` and `ppmDenote` found |
| `Rot`, `PPMProg` | `RotProg.denote` `PauliRotation/Semantics/Core.lean:185`; `progDenote` `PauliRotation/Compiler/ToPPM/Lowering.lean:70` | `seqDenote`; `denoteProg` `Descent/RotN.lean:145`; `run` `PPM/Semantics/ProgramSemantics.lean:133` |
| `.qec` | `QecSemantics.run` `Compile/Passes/QecSemantics.lean:518` | kernel `exec` `QEC/Kernel/Exec.lean:49`; two `denoteTarget` in `Compile/Validation/` |

**Canonical home.** Keep NORM.md's path and add one `.qppm` semantics, `groundDenote`, because the audits' `artifact_means_source` is stated on it.

**Migration.** (1) S: delete the rails with no user outside their file (`runOn?`, `lowerPooled`, `toPPMNE?`). (2) M: delete `DenoteU.lean` and `Denote.lean` (869 lines; one importer, `VanillaRelaxed`; the allowlist already calls `denoteU` retirable). (3) M: prove `ppmDenote = groundDenote` on their common domain, or delete `ppmDenote`'s siblings. (4) M: retire `toBaseComFF`, `dSem`, `dSemR` (proved to disagree; 7 users). (5) L: the bit-function family (`applyNat`, `denote`, `toGate`; several hundred users).

**Guard.** In `check_semantics_rails.py`: compare rule C on qualified names; add `QParamPPMAST` and `PSt` to the result heads; delete the 12 stale lines and set the budget to the live count; parametrise the carrier type so the same detector runs for `QParamPPMAST` with its own allowlist.

**Owner decision.** Are `compile`, `compileK`, `compileKW` one compiler listed once, or rails? They are in `Descent/Passes`, claimed by formalrv-53/e1.

## 3. Hoare logic

| Definition | Site | Body | From `Hoare.Triple`? | Own rules | Users |
|---|---|---|---|---|---|
| `Triple` | `QParamSpec/Hoare.lean:25` | `∀ ρ, P ρ → Q (c_eval C ρ)` | canonical | skip, seq, conseq, frame, forRange and five more | 94 |
| `InvariantTriple` | `:91` | `Triple (valid ∧ P) C (valid ∧ Q)` | already is | seq | 5 |
| `HTriple` | `Shor/ProgramAdapters/Gidney2025/Program/HoareDensity.lean:60` | `∃ C, c.toBaseCom … = some C ∧ ∀ ρ, P ρ → Q (c_eval C ρ)` | yes: `∃ C, lower ∧ Triple P C Q` | skip, seq, conseq, forRange re-proved | 0; file has no importer |
| `HTripleFF` | `…/BaseCom/CircBaseComFF.lean:859` | same over `toBaseComFF` | yes | skip, seq, conseq | 0 |
| `HTripleRec` | `:961` | same, `∀ m ρ, P m ρ → Q m (…)` | yes, pointwise in `m` | seq, conseq | 0 |
| `specTriple` | `QParamSpec/QParamMeaning.lean:970` | under binders, post holds of `c_eval C ρin` | yes: `Triple (· = ρin) C post` | none; `Hoare/Parsed.lean` bridges | 96 |
| `specTripleTooStrong` | `:945` | output equals the post state | yes | none | 0 |
| `approxSpecTriple` | `QParamSpecPPM/Semantics/ApproximateSpec.lean:109` | `approxAssertionHolds post ρin (c_eval C ρin)` | yes | 4 introduction lemmas | 14 |
| `approxSpecTriple` | `QParamSpecPPM/ErrorRows/SpecErrorResolved.lean:33` | same text | duplicate | none | 2, outside targets |
| `approxFullTriple` | `QParamSpecPPM/CompilationClauses/ClassicalTransfer.lean:128` | same shape | yes | none | 1 |
| `PZ`, `PB`, `EZ`; `Circ`-level `KZ`, `KB` | `QParamSpec/Basis/AncillaFreshness.lean:73, 262, 345; 76, 265` | `∀ ρ, ZeroAt q ρ → ZeroAt q (c_eval C ρ)` and variants | yes: `Triple (ZeroAt q) C (ZeroAt q)` | skip and seq re-proved for each (`pz_cskip`, `pz_useq`, `kz_seq`, `kb_seq`) | 3, 9, 3 |
| `Triple` | `QParamSpecSys/CallMemory/CallMemoryRules.lean:11` | `∀ before, pre before → ∃ after, run … = some after ∧ post after` | no: other state and a partial run | sequence, iterate, closed_call | 9, outside targets |

Not triples (`raw/cat3_hoare.json`): relations between two commands (`LowersUpToJunkOn`, `ApproxLowersUpToJunkOn`, `PendingBound`, `PRel`), approximate satisfaction in the claimed `Descent/Passes` (`ApproxGiven`, `ApproxSemanticAt`, `TraceNormRow`), and the wrappers `specSat`, `ppmSpecSat` (`∃ C, lower … ∧ specTriple`).

**Canonical home.** `QParamSpec/Hoare.lean`; it has the rules and 94 users.

**Migration.** (1) S: delete `HoareDensity.lean`, `HTripleFF`, `HTripleRec`, `specTripleTooStrong`, and the second `approxSpecTriple`. (2) S: restate `PZ`, `PB`, `EZ` as abbreviations of `Triple` and take their skip and seq rules from it. (3) M: give `specTriple`, `approxSpecTriple`, `approxFullTriple` one unfolding lemma to `Triple` each and derive consequence and sequencing from it.

**Guard.** Add a concept to `check_one_semantics.py`: outside `QParamSpec/Hoare.lean`, a definition named `*Triple*` or of the shape `∀ ρ, … → … (c_eval …)` needs a pin theorem to the canonical triple.

**Owner decision.** The call-memory `Triple` is a different judgment (total correctness of a partial run over `CallMemory.State`): rename it, or generalise `Hoare.Triple` over the state and evaluator.

## 4. Resource evaluation

| Evaluator | Used for today |
|---|---|
| OCaml `ftq_vm/ocaml/resource_vm.ml` (6,096 lines; claimed by formalrv-3d) | the paper verdicts: named by 42 files in the three audit folders and 24 docs; `run-symbolic`; gated by `check_perf_equivalence.py` |
| Python text VM `ftq_vm/sysprog.py` (1,279 lines) | tests and small audits: 173 files in `ftq_vm/`, 29 in `scripts/vm_audits`, example folders; reference in `ftq_vm/differential` |
| Python `ftq_vm/backend/` (legacy listing VM; deleted 2026-10-11) | CI only: `difftest`, `crosscheck_*`, `roundtrip`; 4 emitters |
| Lean `System/VM.lean` (244 lines) | 10 transitive importers, 6 inside `System/`; no audit proof rests on it |
| Lean interpreters the proofs use | `run` in `QParamSpecSys/Execution/{Protocol, Lifetimes}.lean` (about 1,650 dependents each), `CallMemory.run` (840), `QEC/Kernel/ResourceKernel.lean:416` (2,110); `specOf`, `costOf` in `QParamSpecSys/Core/Spec.lean` (1,705) |

Lean cost and count functions: 293 definitions in 130 files match the brief's names; 166 take an IR.

| IR | Candidate canonical | Others |
|---|---|---|
| `Circ` | `Circ.cost?` `GateLang.lean:2442` (79) | `costN? :2376`, `cost :2450`; `costSym` `Shor/Program/CostSym.lean:157` (`costSym_sound`); `circCost?` `QParam/Unitary.lean:895` (`circCost?_eq_cost?`); `costOf` `Shor/Program/GidneyPrograms.lean:2023`; two `depth`, `QParam/Elab.lean:806` and `…/Core/CircGround.lean:128`, differing only at the leaves |
| `Gate` | `tcount`, `gcount`, `depth` `Core/Gate.lean:47, 55, 65` | identical copies `countT`, `gateCount`, `depth` in `Resource/GateCount.lean:34, 70, 78` (`countT_eq_tcount`, `gateCount_eq_gcount`) |
| `QParamPPMAST` | `countL`, `countT` `Descent/Passes/LogicalNoise.lean:84, 96` | `reqCountL/T`, `reqCount`, `countAll` (tied by `resolve_count`, `rsv_count`); `countsWith` `CoherentPPM.lean:869`; `costAt` `QParamSpecPPM/Resources/ResourceUsage.lean:75` (outside targets) |
| `PPMProg` | `Resource/PPMCount.lean` counters | `costOf` `QParamSpecPPM/Surface/Spec.lean:64` (built from them) |
| kernel `QECProg` | `QEC/Kernel/Resource.lean` columns | `stmtCost` `QParamSpecQEC/Spec.lean:76`; its docstring records a past contradiction with `stmtMerges`; no tie |
| `SysProg` | `costOf`, `specOf` `QParamSpecSys/Core/Spec.lean:321, 1292` | `Totals` in `SysProg.lean`; `opsOf` defined twice (`QParamSys/Parser.lean:955`, `System/RecordBands.lean:141`) |

632 further definitions take no IR (closed formulas and per-paper constants; 183 in `Audit`, 78 in `Framework`); all are in `raw/cat4_cost_functions.tsv`.

**Canonical home.** One cost function beside each syntax; `Resource/` holds theorems about them, not second definitions.

**Migration.** (1) S: make `Resource/GateCount.lean`'s three counters abbreviations of `Core/Gate.lean`; delete `CircGround.depth`. (2) S: one `opsOf`. (3) M: prove `stmtCost` from the kernel columns or delete it.

**Guard.** Add to `check_one_semantics.py` a concept per IR: "cost of `<IR>`", canonical site, every other `IR → Nat/Cost` definition named `*Cost|*Count|*Depth` pinned by an equality theorem.

**Owner decision.** Which evaluators are test-only oracles. Proposal: the OCaml VM is the evaluator of record; `sysprog.py` and `backend/` are oracles; `System/VM.lean` is connected to the interpreters the proofs use, or kept as documentation.

## 5. Specifications

| Folder | Language pieces |
|---|---|
| `QParamSpec` (old) | AST `SProp`, `CmpOp`, `SpecDecl` `Core/SpecAst.lean:138, 111, 284`; interpreter `SProp.holdsIn :177`; parser `Parser.lean` `parseSProp :910`, `parseSpecBlock :1654`; printer `Show.lean`. 3 user files; still reads `requires` |
| `QParamSpec` (current) | AST `SExpr`, `SProp'`, second `CmpOp` `QParamExpr.lean:175, 307, 123`; `Writer`, `Ket`, `Assertion`, `SpecBlock` `QParamAst.lean`; interpreter `SExpr.evalF :380`, `SProp'.holds :487`, `specTriple`; parser `QParamParser.lean` `parseSpecBlock :813`. 448 to 591 user files |
| `QParamSpec` (record) | `GadgetSpec` `Norm.lean:66`, the W/S/A/R/N record of SPEC_NORM.md; 50 users |
| `QParamSpecPPM` | reuses `SpecBlock` through `Surface/SpecParse.lean`; own `resource` check `specPPMCostOK` `Surface/Spec.lean:152`; own readers for error rows, noise and trace-norm rows |
| `QParamSpecQEC` | `QECCost`, `parseResource :102`, `specQECCostOK :130` in `Spec.lean`; nothing semantic |
| `QParamSpecSys` | `SysCost`, `SysSpec`, `parseBlockKV`, `parseResource :1412`, `specSysCostOK :1962` in `Core/Spec.lean`; `Core/NamedResourceSpec.lean`; machine units; 26 `sys_*` commands |

`check_spec_one_home.py` covers only `QParamSpec/` and `Examples/`, and treats `Core/SpecAst.lean` as the home and `QParamExpr.lean` as the violation, the reverse of the usage. The `resource { key: n }` parser exists four times (`QParamParser.lean:604`, `QParamSpecQEC/Spec.lean:102`, `QParamSpecSys/Core/Spec.lean:1412`, the `.qppm` lookup).

**Canonical home.** `QParamSpec/QParamExpr.lean`, `QParamAst.lean`, `QParamParser.lean`: one expression language, one `SpecBlock`, one reader.

**What each layer needs to reuse it.** `.qppm`: only the shared `resource` parser (it already parses to `SpecBlock`). `.qec` and `.sysprog`: read the spec file into a `SpecBlock` with `requires` and `resource`, and state `specQECCostOK`, `specSysCostOK` as that `resource` checked against the layer's counted cost; the keys differ per layer, the reader does not.

**Migration.** (1) S: re-point the check. (2) M: read `requires` with `QParamParser`, delete `SProp`, `CmpOp`, `holdsIn`, `parseSProp` (3 users). (3) M: one `parseResource`, imported by the three lower layers. (4) L: state `GadgetSpec`'s columns as projections of `SpecBlock`.

**Guard.** Extend `check_spec_one_home.py` to the four spec folders; one `parseResource`, one `parseSpecBlock`, one `SProp` interpreter tree-wide.

**Owner decision.** Do `.qec` and `.sysprog` specs stay resource-only?

## 6. Lemmas

440 groups today, 338 of them identical (514 and 392 on 2026-10-04; 66 of that register's 173 real groups are no longer reported). The identical groups:

| Class | Groups | Sites | Example |
|---|---|---|---|
| example or generated boilerplate, each about its own file's definitions | 121 | 675 | `machine_agrees` ×16, `specification_agrees` ×16, twelve `*_checked` ×15 |
| generated witness chunks | 1 | 11 | `chunk_ok` in `Shor/Witness/RSA2048Residue` |
| per-paper copies inside `Audit` | 124 | 267 | `two_pow_lt` in three papers' `Compilation/Admission` |
| general layers | 86 | 174 | `forgetRest_add` ×3 |
| the definitions are duplicated too | 6 | 12 | `Layout.family` |

Real duplication today: 246 groups (107 from the register, 139 new), 279 copies to remove; in 123 groups every copy is in a claimed path, 106 groups are free. The top 40 with homes are in `raw/top40_real_duplicate_groups.md`; by home:

| Home (module that defines the constants) | Lemmas |
|---|---|
| `QParamSpec/Basis/ForgetMix.lean`, `ForgetBasis.lean` | `forgetRest_add`, `_smul`, `_zero`, `mem_restWires` |
| `QParamSpec/Basis/Rail.lean` | `mem_stride1` (×5), `applyNat_downGate_seed` |
| `Shor/ProgramAdapters/Semantics/Pair/CircPairRail.lean` | `superOf_map` (×4), `superOf_congr` (×4) |
| `Core/DensitySem.lean`, `Core/UnitarySem/UnitarySemantics.lean` | `cEvalMeasPure1`, `cEvalMeasPure2`, `uc_eval_X_eq` |
| `Core/QuantumLib.lean`, `Core/PadAction/…/FToVecBridge.lean` | `f_to_vec_congr_below`, `sgn_xor`, `hh_sq`, `hh_star` |
| `Core/FoldMax.lean`, `Core/Symbolic/NExpr.lean` | `foldl_congr_mem`, `foldl_add_init`, `sumBelow_mono` |
| `Arithmetic/Adder.lean`; `Shor/GidneyInPlace/Gate/Def/GateReversible.lean` | `decodeReg_lt_two_pow`, `decodeReg_testBit`; `tcount_reverse` |
| `QParam/GateLang.lean`, `QParam/Elab.lean`, `QParam/DepthOne.lean` | `hasCall_false_of_noCall`, `depth_substE`, `foldl_modify_cases` and five more |
| `QParamSpec/QParamExpr.lean` | `evalF_iteCmp_any`, `evalF_div_any`, `twice_value`, `aff_value` |
| `QParamSpec/Basis/{CostAlgebra, FourierReadout, IQFTUniform}.lean`, `Hoare/RecordPartition.lean` | `cost_add_eq`, `bandReadsProb_of_sum_outer`, `gram_eq_fibre_normSq`, `sum_pairs`, `projector_one` |
| others | `cif_toBaseCom`, `record_eval`, `exp_neg_pi_I`, `star_sqrt2_half`, `sameE_eval`, `related_output`, six pure `Nat` lemmas shared by the three papers |

Most other groups come from whole-file twins, where the definitions are copied too (478 identical definition groups): `Compile/Passes/*M.lean` against the unsuffixed file (26 files, 0.82 MB, 12 over 500 lines; their headers say "GENERATED by `compiler/_scratch/l5-multifamily-20261003/tools/port.py` … edit those", and that folder no longer exists); `QParamSpecSys` `Identity*` against `ResourceTransport*`; `Compile/Execution/Dynamic*` against `Compile/Target/Sparse*`; Gidney2025 `Loop2/Loop4` against `Unloop2/Unloop3` and the three papers' `Compilation/Admission` (both claimed).

**Migration.** (1) S: the 30 free groups of the top 40. (2) M: `Identity*` as the identity instance of `ResourceTransport*`. (3) L: one family-table version of the `Compile/Passes` layout proofs, the single-family statements as its instance. (4) with the claimants: the per-paper copies into `Audit/Semantic/Shared` or a general layer.

**Guard.** Give `check_duplicate_theorems.py` a ratchet: a committed baseline of group names, exit 1 on a new identical or similar group and on a stale line; add the same test for `def`, `abbrev`, `structure` (`cat6_defs.py` is a prototype).

**Owner decisions.** Is per-example boilerplate acceptable as generated output, or should the repeated theorem shapes become one lemma over the example's data? Which of each twin pair survives?

## 7. Legacy and probe files

| Item | Who still names it | Deletable now? |
|---|---|---|
| `Examples/*/{Shor,MeasAdder,Grover,Lookup,DJ}Legacy.*` (30 stage files) | `QParamSpec/Programs.lean:79-87` and `ProgramsQ.lean:34-38` define `dj`, `grover`, `measAdder`, `lookup`, `shor` by parsing them (2,041 dependents); `ParserCheck.lean` (a CI step); six `scripts/lean_checks`; `compiler/lib/prog_to_qppm/progc.ml:113, 180` (claimed) | no: they are the source of the example programs. Re-point to `Shor.prog` etc., or drop "Legacy" from the name |
| `scripts/validation/legacy/` (25 scripts; deleted 2026-10-11, the Lean comments that cite them are listed in `docs/design/PYTHON_TO_OCAML_MIGRATION.md`) | 7 named by nothing; 10 only in Lean comments; 2 only in docs; 5 in one handoff report; `validate_cainxu_lp_codes.py` by `ftq_vm/backend/system_params.py` (deleted 2026-10-11) | 7 now; the rest once comments and reports stop citing them |
| `compiler/lib/legacy_r2/` (9 modules) | linked into the one library (`include_subdirs`); `rules2` is named by 111 OCaml files, `resource_schedule` by 40, both by `compiler/bin/{main, qec_sys}.ml`; checked-in artifacts are R2 output | no: needs the R2 to staged-compiler switch |
| `scripts/probes/*.lean` (38) | 2 by scripts (`BisectMeasCounters`, `LedgerEvalAtPaper`); 10 more by reports; 26 only by comments or docs | 26 after removing the comment citations |
| `Audit/CainXu2026/Resource/System/Milestones/{M4…/attempt1…, attempt2…, M5…/attempt1…, attempt2…}` (15 files) | nothing | yes, by the claimant (formalrv-17) |
| `compiler/_scratch/codemap/index.sqlite.building.*` (25 files, 718 MB, untracked) | nothing | yes: leftovers of interrupted index builds |

**Guard.** `scripts/check_audit_layout.py`: refuse a directory named `attempt*`, and a Lean file under `FormalRV/` whose code writes to `compiler/_scratch` (33 example files do so today).

## 8. Modules outside every build target

1,344 modules, 189,609 lines. Counting a module as named when it, or a module that imports it, is named: 907 by a script, CI, OCaml or the VM; 384 only by docs, READMEs or JSON reports; 53 by nothing (4,742 lines; 45 in `Examples/Grover`; `raw/cat8_outside_unreferenced_strict.txt`). Scripts build module names at run time (`ftq_vm/lean_modules.py`), so these are estimates: check each entry before deleting. The build was this morning's copy; 15 modules have joined a target since.

**2026-10-12.** The 1,179 modules outside the targets that no tracked file other than a document named were deleted (owner decision: stale code is deleted; `docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md`, S5), with the drivers and the build cache that had built them. 111 of 3,948 modules are outside the targets now, and 28 of the 29 failing modules below are gone (`QParamSpecPPM/Resources/ResourceExpressions` stays: a Lean script imports it). The counts and the raw lists of this section describe the tree before that. The duplicate-lemma register went from 552 names in 1,998 files to 434 in 1,326.

The 29 failures by cause (first error of each in `raw/cat8_failed_modules.tsv`):

| Cause | Modules | First error | Recommendation | Blocked modules released |
|---|---|---|---|---|
| A. imports lost in the folder move | `Compile/System/Physical/SystemArenaPrimitive` | ``unknown namespace `SystemCheckPhase` `` | repair, S; named by `scripts/drivers/CheckSystemResources.ps1` | 79 for A, B, C together |
| B. a shared definition changed | `QParamSpecSys/Materialize/LinearMaterialize` (209 behind it); `QParamSpecPPM/Resources/ResourceExpressions`; `Examples/ExtractionTargets/Quantum`; `Examples/ScheduledExtraction/InputPrograms`; `Examples/CompactRouting/ClockReturns`; `Examples/GadgetServices/MachineBatchFamily` | ``Unknown constant `…IdxExpr.eval` `` (now a macro); `Missing cases: NExpr.tableMax`; `ExtractSite.mk has 6 explicit field, but only 5 were provided` (two); ``Unknown identifier `GuardedBoundaryClock.fits` ``; `unexpected token ','` | repair, S each; the first two are live (cited audits, an emitter), the other four are cited by READMEs or design notes | |
| C. writes a progress file into scratch | `Examples/GE2021Round/Input` (212 behind it), `GE2021Preparation/Input`, `GE2021Const/Resource`, `ScalableLifetimeSelection/ResidentInput`, `SharedMaintenance/Resource`, `SharedPreparation/Surface` | `no such file or directory … compiler/_scratch/resource-review/…` | repair, S: remove the `progressFile` options | |
| F. resource limits | `Examples/GE2021Readout/MaintenanceSource` (161 behind it); `GE2021PreparationShared/Input` (95); `FrameTraversal/Bounds` | `(kernel) deep recursion detected`; `Lean exited with code 3221226505`; heartbeat timeout | repair, M; re-run the second on Linux first (stack exhaustion on Windows) | 264 cumulative |
| D. reads a fixture that is not checked in | `Examples/CompilerExport/{InjectionBoundary, StructuredSystem, SurgeryConsumerResource, SystemResource}Certificate` | ``no such `.prog` file: tried `compiler/examples/checked_….sysprog` `` | `CheckSystemResources.ps1` makes the fixtures in scratch; commit them as stage folders or move the four modules to the driver's tests | 275 |
| E. the artifact no longer satisfies the pinned certificate | `Examples/AutomaticRenaming/Proofs`, `Examples/DJ/SystemSpec`; `Examples/DJ/{OracleLayout, ScopedCompilation, CompiledResources}`, `Examples/Grover/{ProgramLayout, ScopedCompilation, CompiledResources, CompilationScope}` | ``decide proved … (readBudget specFields).isSome = true is false``; `decide` refutes pinned equalities; `qppm_resource_def: missing resource field` | first two: repair (named by `ftq_vm/audit_compiled_maintenance.py`, `scripts/drivers/CheckDJSystemSpec.ps1`). The other seven are in the off-root DJ/Grover compile-certificate lane (65 modules; 45 named by nothing, 19 only by docs): delete the lane or regenerate its pinned terms | 294 |

**Guard.** Extend the code map's `lint`: a module outside `Targets.All` must be in a committed list that names the script building it (`docs/codemap/known_failures.tsv`).

## Recommended order of PRs

| # | PR (one subject) | Lean files | Size | Over 500 lines | Definition sites | Duplicate groups | Outside targets |
|---|---|---|---|---|---|---|---|
| 1 | Guards true and wired in CI (scripts and workflow only) | 0 | 0 | 0 | counts become enforced: syntax baseline 37 to 16 names, rails list 39 to 27 plus 8 newly seen | 440 frozen by a baseline | 1,344 frozen by a list |
| 2 | Delete definitions with no user (`HoareDensity.lean`, `HTripleFF`, `HTripleRec`, `specTripleTooStrong`, second `approxSpecTriple`, `runOn?`, `lowerPooled`, `PPMNonVacuous.lean`, `PhysProg*.lean`) | −4 | −0.03 MB | 0 | triples 11 to 6; `Circ` rails 27 to 24; QEC syntaxes 10 to 8 | 0 | −1 |
| 3 | Repair the 13 small failures (A, B, C): not done; 12 of the 13 were deleted on 2026-10-12 with PR 4 | 0 | 0 | 0 | 0 | 0 | 0; failing 29 to 16, blocked 294 to 215 |
| 4 | Delete the 53 modules named by nothing (or the whole DJ/Grover lane, 65, if the owner agrees): done on 2026-10-12 for the 1,179 that nothing but a document named | −53 (−65) | −0.25 MB | 0 | 0 | 0 | −53; failing −4, blocked −14 |
| 5 | One home for the free lemmas of the top 40 | 0 | −0.03 MB | 0 | 0 | about −30 | 0 |
| 6 | Gate counters and `depth`, `opsOf`: one definition each | 0 | small | 0 | cost definitions −5 | −1 | 0 |
| 7 | Triples as instances of `Hoare.Triple` | 0 | small | 0 | triple-shaped definitions with their own body 8 to 2 | 0 | 0 |
| 8 | One spec AST and one `resource` parser | −1 | −0.02 MB | 0 | spec ASTs 2 to 1, interpreters 2 to 1, `resource` parsers 4 to 1 | 0 | 0 |
| 9 | Retire `DenoteU`, `Denote`, `toBaseComFF`, `dSem`, `dSemR` | −2 or more | −0.05 MB | 0 | `Circ` rails 24 to 18 | 0 | 0 |
| 10 | Twin files: `Identity*`, then `Compile/Passes/*M` | −3, then about −26 | −0.02, then about −0.8 MB | 0, then −12 | identical definitions about −40 | about −60 | −3 |
| 11 | Repair F, D and the two script-named modules of E; add the repaired suites to a target | 0 | 0 | 0 | 0 | 0 | falls by the number added; failing 12 to 3, blocked 201 to 5 (the rest of the DJ/Grover lane) |
| 12 | After the owner's decisions, one PR each: legacy stages, R2, one `.qec` reader, bit-function rails | large | large | large | syntax to one per language | — | — |

The largest folder stays `Examples/CompilerExport` (291) throughout; it shrinks only if its repeated certificate theorems become shared lemmas. PRs 5, 9, 10 and 12 touch paths claimed in `docs/codemap/owners.json` (`Audit/Gidney2025/**`, `Audit/CainXu2026/**`, `Descent/Passes/**`, `Compile/SysPasses/**`, `progc.ml`, `resource_vm.ml`); those parts wait for the claimant.

## Progress

| Date | PR | What landed | Tree |
|---|---|---|---|
| 2026-10-10 | 1 | The guards run and are in CI (`scripts/check_duplication.py`, ten ratchets) | no Lean change |
| 2026-10-11 | 4 | The 53 modules named by nothing are deleted, after a re-check at the head of that day (every importer or mention of one is another of the 53; the one allowlist line that named `ScopedPackets.ScopedCompilation::executable` went with it): 45 of `Examples/Grover`, 3 of `Examples/DJ`, `Examples/ControlScope/Before/Unbound`, `Examples/PaperExtraction/Borrowed`, `QParamSpecPPM/{Allocator/UniformAllocation, Regions/RegionLoop, ScopedPackets/ScopedCompilation}` | 5,151 to 5,098 modules, −4,689 lines; outside targets 1,344 to 1,291; duplicated lemma names 563 to 554; no module of a build target changes |
| 2026-10-11 | 2 (part) | Four files nothing imports are deleted (699 lines): `Shor/ProgramAdapters/Gidney2025/Program/HoareDensity.lean` (the triple `HTriple`), `QEC/Parametric/{PhysProg,PhysProgCorrect}.lean` (two rival QEC syntaxes and their cost function) and `Descent/PPMNonVacuous.lean` (`toPPMNE?`, outside every target). Their lines leave `FormalRV.lean`, the semantics allowlist, the one-semantics baseline, the syntax guard and the list of modules outside targets. Left for the change that rebuilds the low-level files: `HTripleFF`, `HTripleRec`, `specTripleTooStrong`, the second `approxSpecTriple`, `runOn?`, `lowerPooled` | 5,113 modules; the guards count 21 triples not defined from `Hoare.Triple`, 10 `.qec` syntaxes and 46 semantics of `Circ` |

## Files in `duplication-2026-10-10/`

`raw/` holds the six checks' outputs at the time of the survey, the `cat<N>_*` lists per category, and `top40_real_duplicate_groups.md`. They are a dated snapshot: the Python scripts that produced them were removed on 2026-10-11 under the owner's rule that Python is leaving the repository (`docs/design/PYTHON_TO_OCAML_MIGRATION.md`).
