# Examples and headline claims: design review, 2026-09-04

This is a source-level review of the current working tree, concentrating on `Examples`, the Vanilla reference proof, and the three substantial paper lanes. No Lean source, program, generated artifact, or existing report was changed. No full build was run. The review independently checked declaration statements, their definitions, imports, and small arithmetic examples; it does not certify that the current tree typechecks.

Paths below are relative to `C:/Users/yezhu/Documents/FormalRV/FormalRV`. Line numbers describe the files read during this review. Some source files already contain same-day repairs, so older audit line numbers and verdicts must not be treated as current state.

The central finding is an **interface and claim-accounting problem**. Useful, substantial proofs exist, but the tree presents conditional assembly lemmas, pointwise resource checks, parametric semantic theorems, and historical refutations through similar names and similarly emphatic prose. A reader cannot reliably infer the scope of a result from its public name or its folder. The remedy is to make the scope and missing hypotheses part of a small typed public interface, rather than adding another explanatory capstone.

## 1. [P1] The named factoring endpoint does not implement factor recovery

**Evidence.** `Audit/Gidney2025/FullSemanticCorrectness.lean:113–122` defines `factor_from_short_dlog`. Its inputs already include `p`, `q`, `N = p*q`, and `d = p+q-2`; its output identifies the supplied `p` as a divisor and proves `p*(d-p+2)=N`. The actual proof of divisibility uses `⟨q,hN⟩` directly. It does not compute a factor from `N` and `d`.

The public theorem `gidney2025_factors_N` at `:219–239` takes an arbitrary circuit `C`, an assumed `specOutcomesOf`, an arbitrary `recover : Nat → Nat`, the hypothesis that `recover` returns the already supplied `d` on good records, and the already supplied factors `p,q`. Its conclusion still contains `p`. There is no `factorFromRecord N v` whose successful output is bounded in probability. The later wrappers in `Audit/SpecSatImpliesShorFactors.lean:59–90`, `:98–125`, and `:128–155` retain this interface.

**Impact.** This is a valid conditional theorem, not a false Lean proof. It establishes a success-event bridge and an algebraic identity. However, names such as `factor_from_short_dlog`, `gidney2025_factors_N`, and the file name `FullSemanticCorrectness` encourage a stronger algorithmic reading than the statement establishes. In particular, `recover := fun _ => d` satisfies the abstract recovery assumption for any predicate. That is acceptable as an abstract hypothesis, but cannot be counted as verified executable postprocessing.

There is a second parameter-binding issue: `N` and `d` are separate theorem arguments, with no equality tying them to the `N`/`ehLogD` values read by `c`. The recovery assumption can carry that relationship implicitly, but the result type does not make it reviewable.

**Fix.** Define an executable, total `factorFromShortDlog : Nat → Nat → Option (Nat × Nat)` using the quadratic roots/discriminant, with a theorem about its returned values. Then define record decoding and recovery against a named algorithm or an explicit external recovery contract. Bind `N`, the exponent widths, and `d` through one parameter record shared with the program interpretation. State the endpoint as a lower bound on the probability that this function returns proper factors. Until that endpoint exists, rename the present theorem to something like `good_record_mass_and_known_factor_identity_of_outcomes` and classify it as a conditional bridge.

**Confidence/validation.** High. Direct inspection of all hypotheses, conclusions, and proof bodies. No external claim about the cited paper is needed for this finding.

## 2. [P1] The paper outcomes assembly still assumes the central algorithmic bound

**Evidence.** `Audit/GidneyEkera2021/Semantic/OutcomesChain.lean:477–577` defines `ge2021Ideal_outcomes_via_chain`. Besides individual gadget rows, it takes composition junctions and body obligations. At `:575–576`, `hborn` is:

```lean
runPost geDefs Fs c dim geTopReq.assumes geTopReq.ensures C →
  (1 : ℝ) / 8 ≤ (eventProb ... (rowOutputState ... C preTop) pr).re
```

After constructing the state chain, the proof ends with `exact hborn hchain` at `:626`. The file accurately lists the open obligations at `:50–55`; the prominent title at `:3` nevertheless says the outcomes column is assembled from gadget rows. `Audit/Gidney2025/FullSemanticCorrectness.lean:56–62` likewise explicitly states that the program's outcomes row is open and that an older Lean circuit is not yet linked to the artifact.

`Audit/SpecSatImpliesShorFactors.lean:65` assumes the whole `specSat`, then `:85–90` projects its outcomes component. Its `prog` and `genv` at `:60–61` are arbitrary inputs, not definitions identifying the shipped program. These are useful generic eliminators, not proofs that the shipped artifact satisfies its specification.

**Impact.** A long proof chain and dependency gate can look like end-to-end progress while the physically and algorithmically decisive property is still one hypothesis. Cleanup of work registers does not by itself derive an Ekerå–Håstad good-pair probability. The absence of `sorry` does not make an implication with this hypothesis a completed success theorem.

**Fix.** Split public results into `Obligations`, `Assembly`, and `Verified` modules. Keep the assembly theorem, but publish an explicit unresolved-obligation type and require the final registered claim to contain an inhabitant of it. Separate state-cleanup progress from algorithmic success progress. The one public artifact endpoint should mention the canonical parsed circuit as a constant and discharge every residual, or list the exact allowed external mathematical assumptions in its type.

**Confidence/validation.** High. Inspected the endpoint and its final application. This finding does not assert that the state-composition proofs are useless or wrong.

## 3. [P1] Vanilla's public source domain is wider than its compositional proof domain

**Evidence.** In `Audit/Vanilla/50_Shor.prog`, `modMulInPlace` calls `modMulConst` at `:201` and `:203`. Its requirements at `:206–208` allow powers of two as moduli. The callee requirements at `:227–229` demand

```text
∀ w < bits . 0 < (a * 2^w) % N
```

That demand fails for powers of two. Correspondingly, `Audit/Vanilla/ChainShor.lean:18–21` explicitly describes an extra no-power-of-two hypothesis, and `Audit/Vanilla/ChainOutcomes.lean:454–467` requires `hnp : ∀ j, N ≠ 2^j` at `:458`. The source's top requirements at `50_Shor.prog:150–157` contain no such restriction.

**Independent witness.** Take `N=4`, `a=ainv=3`, `r=2`, `m=5`, `bits=4`, `rec=24`, `dim=34`. Then `a` has order 2 modulo 4; `16 < 32 ≤ 32`; `2*N ≤ 2^bits`; `a*ainv % N = 1`; `m+4*bits+3 = rec`; `rec+2*m = dim`; and `a % N ≠ 1`. Thus the actual `BasicSetting` branch and all its consequent numerical requirements hold. For `modMulInPlace(bits=4,N=4,a=3,ainv=3)` and `u<4`, the declared numeric requirements also hold, but its first `modMulConst` call has `(3*2^2)%4=0` with `2<bits`, violating the child contract. At the top program's actual calls, constants are 1 or 3 modulo 4 and the same zero-residue issue occurs.

**Impact.** This is a concrete contract-composition gap, not a demonstration that the underlying Shor circuit returns a wrong result. The intended odd-semiprime factoring domain excludes this witness. The language's broader source contract does not exclude it, and a reader cannot use the stronger chained theorem as a theorem over every parameter admitted by that source.

**Fix.** Choose the intended exported domain once. If Vanilla is a general modular-arithmetic reference, handle zero residues in the child spec and prove the existing `if cst = 0`/skip case. If it is deliberately an odd-modulus factoring reference, express that in the canonical parameters and derive all child requirements. Do not keep adding unadvertised top-level hypotheses to compensate for stronger child contracts. Generate call-site precondition obligations and report any one that is not discharged.

**Confidence/validation.** High. Recomputed 14 small Boolean arithmetic checks with PowerShell; every check was true, including the zero-residue check. This was an independent arithmetic check, not a Lean-checked refutation.

## 4. [P1] Resource endpoint names do not distinguish pointwise checks from parametric results

**Evidence.** `Audit/GidneyEkera2021/Resource/Program.lean:495–501` fixes `N=15`, `bits=4`, and small window sizes. `ge2021Ideal_R_count_parsed_holds` at `:530–536` is a closed theorem at exactly this environment, not universally quantified over parameters. Its comment at `:525–527` correctly acknowledges that only the specification-side formula is general.

`Audit/CainXu2026/Resource/Program.lean:1749–1756` exports `cainxu2026_R_count_parsed_holds` at a single fixed context. The same file proves at `:1799–1803` that this point violates its own requirements. A later admissible witness exists (`:2189`, `:2258`), but the prominent earlier endpoint and naming remain.

In contrast, `Audit/Gidney2025/Resource/Program.lean:1493–1536` is genuinely quantified over widths and tables, with named side conditions. These materially different result types share the same `_R_count_parsed_holds` naming scheme.

**Impact.** One paper's parametric resource completion cannot be inferred from another paper having the same-named theorem. A successful small-instance computation establishes neither RSA-sized resource bounds nor all-parametric correctness. Keeping an inadmissible historical point under the primary theorem name particularly invites agents to cite the wrong result.

**Fix.** Reserve the public resource endpoint for a theorem quantified over a typed admissible parameter record. Use names such as `_resource_at_example`, `_formula_evaluates`, and `_resource_correct` for the three distinct scopes. Move the inadmissible CainXu point to regression tests, retaining its value as an explicit negative control. Mark whole-program parametric resource certification open where only the formula side is general.

**Confidence/validation.** High. Direct comparison of theorem binders and instantiated environments. No claim is made that the displayed pointwise equalities themselves are false.

## 5. [P2] A theorem called `column_is_satisfiable` need not prove admissibility

**Evidence.** `QParamSpec/QParamCompose.lean:69–71` defines `SpecCost` as existence of a computed cost plus `specCostOK`; it does not require `b.pre`. `Audit/Gidney2025/Resource/Program.lean:1583–1595` calls a theorem `gidney2025_column_is_satisfiable` but concludes only `SpecCost`. Its prose at `:1557–1567` cites a Python check of the precondition separately. The GE2021 theorem at `Resource/Program.lean:542–549` similarly concludes `SpecCost` and nonzero cost fields, not `geTopReq.pre`.

**Impact.** These statements establish an inhabitable cost obligation. They do not, by their type, certify that the program's admitted domain is inhabited. The wording conflates two different notions of satisfiability. The retained inadmissible CainXu cost equality in finding 4 shows why the distinction matters in this repository.

**Fix.** Introduce a single `AdmissibleExample` certificate containing parameter values, successful checked elaboration, the exact canonical `.pre`, normalized input-state validity where applicable, and the intended nondegeneracy properties. Have every nonvacuity theorem return that type, separately from cost equality. Python probes remain useful diagnostics, but should not be the untracked link connecting a Lean theorem's name to a stronger claim.

**Confidence/validation.** High. Definition and theorem types inspected. This does not claim no other admissibility proof exists; it identifies the misleading public certificate shape.

## 6. [P2] Lookup's advertised generic theorem still has an implementation width cap

**Evidence.** `Examples/Lookup/Rows.lean:4–7` advertises generic depth, word width, placement, and tables. All three main results nevertheless contain `hWf : W + 2 ≤ 64` at `:89`, `:109`, and `:130`, and conclude `specTriple ... 64`. Thus these exported results only cover `W≤62`, although the source requirements in `Examples/Lookup/40_Lookup.prog:34–44`, `:69–80`, and `:121–134` do not impose that cap.

The same facade explains at `Rows.lean:15–21` that its context must leave seventeen names unbound and satisfy whole-field equalities for arrays, amplitudes, and records. Those are artifacts of the congruence mechanism, not conditions naturally stated by the program. Its segment theorem also requires the ordered position/control bound at `:91`, which the source's segment block does not imply; the distinction is explicitly recorded at `:37–39` and proved in `SegCohInclusion.lean:534` and `:584`.

**Impact.** This is significant partial progress, but not the full public contract of an unrestricted parametric lookup gadget. Implementation fuel and context representation leak into every consumer. An agent trying to instantiate the result at a larger word width or richer environment encounters proof-system constraints instead of mathematical constraints.

**Fix.** Parameterize the semantic evaluation fuel and prove a single adequacy/independence lemma, or eliminate fuel from the well-founded spec interpretation. Export an interface over only the free variables and resources actually read. Keep auxiliary context-shape restrictions private to the proof bridge. Record the admitted-vs-proved domain difference in a machine-readable coverage certificate until it is closed.

**Confidence/validation.** High for width and context restrictions. The ordered-layout discrepancy is a verified existing limitation, not a fresh circuit counterexample. The segment-equality condition itself is in the source and should not be removed merely to simplify a proof.

## 7. [P2] The folder dependency policy is contradicted by actual reuse

**Evidence.** `Examples/README.md:16–18` states that nothing is shared between examples and that Audit is a separate lane. `Audit/README.md:3–8` forbids imports from other paper folders. Current counterexamples include:

| Importing file | Imported owner |
|---|---|
| `Examples/Grover/Proof.lean:1` | `Audit.Vanilla.Proof` |
| `Examples/MeasAdder/ShiftedLedger.lean:30` | `Audit.Gidney2025.Semantic.MeasAdderShared` |
| `Examples/Primer/Proof.lean:34` | `Examples.MeasAdder.Ancilla` |
| `Audit/Gidney2025/Semantic/LookupPPRow.lean:22` | `Audit.GidneyEkera2021.Semantic.PowerProduct` |
| `Audit/GidneyEkera2021/Semantic/ChainUnlookup.lean:3` | `Audit.Gidney2025.Semantic.LookupPPRow` |
| `Audit/GidneyEkera2021/Semantic/PowerProductRelease.lean:7–9` | Gidney2025 release lemmas and Lookup lowering |

These are folder-level mutual dependencies; this review does not claim they form a Lean module import cycle. Many examples additionally import `Examples.Grover.GadgetSpec` for shared proof infrastructure.

**Impact.** Correct reuse is happening, but under the wrong owners. The written policy tells an agent to duplicate a useful lemma to avoid a forbidden import, while the existing tree demonstrates the opposite policy. Humans also have to open a paper or example-specific module to review a supposedly general fact. Generalization often appears as another sibling file instead of replacing a private specialization.

**Fix.** Move reusable arithmetic, measurement-release, layout, and context lemmas into their real framework owners. Keep parsed-example bindings and paper constants in instance modules. Allow a paper to depend on another paper only for a deliberately named algorithm variant, not as an accidental location of a generic helper. Enforce import direction in CI and generate the documentation from that policy. Perform extraction incrementally with compatibility aliases; do not remove working reuse before its replacement exists.

**Confidence/validation.** High. Exact import lines inspected. This is an ownership problem, not a proposal to ban all code sharing.

## 8. [P2] The documented claim ledger and several advertised endpoints are absent

**Evidence.** `Audit/README.md:48–51` instructs the reviewer to start at a supposedly build-checked `Audit/HEADLINES.lean`; `Test-Path` returns false. Its promised uniform `Hardware`, `SystemZones`, `L1`–`L4`, and `Verifier` layout at `:13–19` is not the current file layout. The GE2021 headline at `:60` advertises `ge2021_from_zero_end_to_end` and `ge2021_measuredUnaryPCSC_fused_factors_at_paper_count`; a search in the current `Audit` and `Shor` Lean sources finds no declaration of either. `FullSemanticCorrectness.lean:60` cites a `Capstone/CleanEndToEndFinal` result as current background, but the searched tree contains only prose references.

**Impact.** The documentation presents a review procedure that cannot be performed and routes readers to unavailable evidence. This is especially damaging in a verification project: the review index is part of the practical trust interface. It is not safe to count a historical endpoint as a current result because a README still names it.

**Fix.** Build one small current `Claims.lean`/manifest whose entries identify source artifact, theorem constant, parameter domain, conclusion category, compiler links, permitted assumptions, and checked build target. Generate the index from it and reject unresolved theorem/module links. Put withdrawn and historical claims in a separate archive with dates, not in the current verification table.

**Confidence/validation.** High for missing files and the named search results. This review does not infer that all old results were invalid or that no related theorem exists under another name.

## 9. [P2] Several Shor programs coexist without a single public identity certificate

**Evidence.** `Examples/Shor/GadgetSpec.lean:12–16` explicitly targets the handwritten `QParamSpec.Programs.shor`, a sibling of frozen `Shor.Program.shorProgram`. Its `shorSpec` assembler at `:1298–1332` certifies that handwritten object by definition. The parsed Vanilla proof instead binds `Audit/Vanilla/50_Shor.prog` at `Audit/Vanilla/Proof.lean:80–81`, with its program binding at `Audit/Vanilla/ProgramRow.lean:62`. `Examples/Shor/Shor.prog:1–14` is another source presentation explaining its relation to the frozen program. Generated Shor artifacts live under `Examples/Shor`, while the primary spec-bearing `50_Shor.prog` lives under `Audit/Vanilla`.

`Audit/Vanilla.lean:10–16` says the module and namespaces deliberately disagree: declarations remain in `QParamSpec.CorpusShor*`. This is survivable with aliases, but is currently a reader instruction to use grep rather than a clear canonical API.

**Impact.** A theorem that a record carries *a* circuit does not by itself establish that it carries the circuit whose disk artifact or resource result the reader has open. Repeated parallel representations force an agent to rediscover the correct bridge and tempt it to prove a nearby easier statement. This finding does not assert the siblings differ semantically; it identifies the unstructured identity burden.

**Fix.** Declare one source artifact and one parsed module as canonical for each program version. Generate fixtures and explicit semantic identity certificates for alternative presentations. Put program identity and source hash in every public claim record. Rename namespaces to match ownership with a deprecation period, and make older hand-built variants explicit reference models rather than competing defaults.

**Confidence/validation.** High for multiple representations and mismatched namespaces. No exhaustive equivalence search was performed.

## 10. [P2] Current proof files retain incompatible historical verdicts

**Evidence.** `Examples/Shor/GadgetSpec.lean:64–73` says symbolic costing returns `none` at every specialization and that this is the live blocker. The same file at `:1174–1187` proves costing is `some`, and its adjacent comment says the older verdict was repaired on 2026-08-20. `Examples/Lookup/Proof.lean:342–345` still says all three rows are blocked on an unimplemented meaning of non-writer postconditions; `Examples/Lookup/Rows.lean:85–140` now exports substantial versions of all three rows. `Audit/Gidney2025/ResourceProof.lean:62–80` says all 25 columns are closed, while later paragraphs in the same long header preserve older statements that top columns are blocked.

`Examples/Shor/GadgetSpec.lean:1189` also calls `m=3,bits=3,N=15` a `W`-admitted point, although that point cannot satisfy the file's documented sizing requirements. The resulting arithmetic pin is useful, but its domain description is misleading.

**Impact.** Search retrieves old claims as if they were live requirements. Agents then reopen completed work, add another correction paragraph, or duplicate a proof because they find the obsolete blocker before the actual theorem. Humans must reconstruct a history of retractions to learn the current contract.

**Fix.** Replace module headers with short present-tense scope statements and links to the public endpoint. Move incident narratives into dated audit notes and preserve the useful counterexamples as regression tests. Do not append a new retraction below an old live-sounding assertion. A stale status sentence should be deleted or clearly fenced as historical when the state changes.

**Confidence/validation.** High. These contradictions are visible within the same current files. This is documentation debt, not evidence that the repaired theorems fail to compile.

## 11. [P2] Generic helpers are discovered through example-specific proof monoliths

**Evidence.** During this review `Audit/Vanilla/Proof.lean` measured 9,293 lines / 496,458 bytes and `Examples/MeasAdder/Proof.lean` 5,474 lines / 284,938 bytes. Their content mixes parsing, AST shape pins, expression evaluation, arithmetic models, primitive gate action, complete rows, repair history, and checks. For example, MeasAdder defines general `cxNat`, `ccxNat`, and bit-action lemmas at `Proof.lean:230–297`; Grover defines another basis-level CCX action and its lemmas at `Examples/Grover/Proof.lean:307–325`.

The Lookup generalization path imports `SegCohD2Run` from `SegCohGeneric.lean:15`: the generic API depends on a fixed-depth development history rather than the fixed-depth test depending on the generic API. `Examples/Lookup/Rows.lean:68–75` even reparses three blocks solely to satisfy a status-survey script's discovery heuristic.

**Impact.** Proof discovery is unnecessarily coupled to historical examples and expensive imports. A human cannot review the trusted definitions separately from thousands of implementation steps. An agent solving a small generic goal has strong incentives to create another local helper because the canonical one has no obvious owner or index. Repeated parse bindings also increase the number of places that must be invalidated after artifact edits.

**Fix.** Separate `Parsed`, `Parameters`, `Semantics`, `Resource`, `Correctness`, and `Tests` for each instance, and extract general helpers by mathematical owner. Reverse generalization dependencies once the generic theorem exists: fixed-depth cases should instantiate it. Have the claim survey consume a registry or declaration attribute, not require duplicate parsing in the same file. Split monoliths by stable interface, not by the sequence in which proof work happened.

**Confidence/validation.** High for counts, imports, and duplicate responsibilities. Similar CCX action helpers are an extraction opportunity; this review has not mechanically proven all such declarations byte-identical.

## 12. [P2] System “discharged” checks are summaries of one listing, not the advertised final claim

**Evidence.** `Audit/Vanilla/ShorSysObligations.lean:13–22` explicitly limits itself to a small witness and says its `#guard`s are computations over a parse, with no execution semantics at that layer. Its checks at `:49–67` accept one qubit ceiling and one runtime ceiling. At `:71–77`, the file acknowledges that the terminating summary walk sees `magic=0` because it prices calls from declared spans without entering them; the resolved walk reportedly did not finish. The positive checks therefore cannot be read as a verified resource theorem about arbitrary executions of the fully expanded fault-tolerant program.

Its title at `:2` says “system-level obligations ... discharged against the artifact itself”, and the Vanilla umbrella's introductory prose (`Audit/Vanilla.lean:5–8`) describes both columns as closed. Those phrases need the qualification in the actual statement, not only in subsequent narrative.

**Impact.** A correct summary check can be mistaken for an execution/resource guarantee. At large scale, the summary/execution separation should be the mechanism that makes verification feasible, but each callee summary needs a proof once; declared spans cannot be the final trusted source of their own bounds.

**Fix.** Export separate `ListingSummaryChecked`, `CalleeSummariesSound`, `ScheduleValid`, and `ExecutionResourceBound` results. Use compositional certified summaries to avoid fully expanding the large system listing. Only the conjunction with summary soundness should receive a final execution-bound name. Keep point-specific checks as tests, clearly indexed by witness parameters.

**Confidence/validation.** High for the checked module's scope and admitted limitation. No full physical execution was attempted, and no new runtime undercount is asserted here.

## 13. [P2] Assumption satisfiability is detached from the actual physical/algorithmic quantities

**Evidence.** `Audit/Gidney2025/FullSemanticCorrectness.lean:132–154` gives paper-inspired assumptions as inequalities on arbitrary functions/numbers and an abstract recovery function. `PaperAssumptionLedger` at `:245–252` bundles those propositions. `paper_ledger_satisfiable` at `:267–271` inhabits it with `dev=0`, several zero parameters, `m=0`, and error 1. This does establish logical consistency of that abstract record. It does not establish that the deviation, mask proportion, or approximation error of this program equals those inputs.

**Impact.** Avoiding custom Lean axioms is good practice, but moving an unverified physical or analytic claim into a named hypothesis does not discharge it. A satisfiable detached ledger is not a feasible operating point for the artifact, and does not rule out an inconsistent *combined* bundle of program requirements, layout, noise model, and theorem side conditions.

**Fix.** Define the assumed quantities as functions of a canonical program/parameter/noise-model record whenever possible. External assumptions should be relations over that record with a short mathematical interpretation, provenance, and exact consumers. Supply a joint witness of the complete endpoint domain; separately label mere consistency witnesses for abstract auxiliary records.

**Confidence/validation.** High. This is a limitation of the certificate, not a claim that the named scientific assumptions are false.

## Status of earlier example-pipeline findings

The previous `Audit/ExamplePipelineReview_2026_09_04/Review.md` was read as a lead list, not accepted as current evidence. Three of its source findings are already repaired in the working tree inspected here:

- GE2021's `w=1` unlookup case is excluded by `1 < w` at `Audit/GidneyEkera2021/60_GE2021.prog:903`; the repair is explained at `:886–902`.
- Its wrong record index is replaced by `c[cb+i]` at `:936`, with the old failure described at `:928–935`.
- CainXu's lookup fit condition is present at `Audit/CainXu2026/80_CainXu2026.prog:340`: `W ≤ pieceCount(bits,gSep)*gSep`.

These are **verified-current source repairs**, not proof that every caller has been updated or every generated artifact is current. The compiler-specific findings in that older report were not revalidated by this subreview; the compiler review covers that boundary. A machine-readable issue ledger should track `open`, `source-repaired`, `proof-repaired`, `artifact-regenerated`, and `regression-checked` separately instead of retaining a static all-open report beside newly repaired source.

## Suggested small public contract

The largest improvement would be one authoritative record per public program, with separate types for obligations and evidence. Conceptually:

1. `ProgramDefinition`: checked parsed source, source identity, parameter schema, layout, and called gadget identities.
2. `AdmissibleParameters`: the actual intended domain, with a concrete inhabited witness and derived child requirements.
3. `SemanticCertificate`: a statement about the canonical circuit/channel, preserving coherence where the algorithm needs it.
4. `CompilationCertificate`: identities and semantic refinement for the exact artifact at each lowering boundary.
5. `ResourceCertificate`: the bound's relation (`=` or `≤`), the execution/cost model it measures, and universally quantified admissible parameters.
6. `AlgorithmClaim`: probability of an executable output predicate, with an explicit list of external assumptions.

Conditional adapters and regression witnesses should remain available but should not register as completed `AlgorithmClaim`s. This preserves the substantial existing mathematics while making the remaining work countable and preventing a new “full correctness” wrapper from disguising an unchanged missing premise.

## Review limits

This pass did not modify definitions, run a full build, verify paper citations against external publications, simulate a complete fault-tolerant Shor execution, or certify the absence of other bugs. Its conclusions concern source-level contracts, endpoint scope, ownership, and reviewability. The valid conditional and pointwise theorems above should be retained under precise names; the report is not an argument to discard working proofs or to replace them with unverified abstractions.
