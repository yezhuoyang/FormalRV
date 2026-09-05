# FormalRV: architecture critique and proposed direction

Review date: 2026-09-04. Scope: the current Lean working tree and sibling OCaml compiler.
This is a substantial first architectural review, not a line-by-line audit of every proof.
The working tree is undergoing a large migration; findings describe files present during this
review. No implementation definitions, theorem statements, or program artifacts were changed.

## Assessment

The strongest idea in this project is worth preserving: specify a parametric program in readable
text, prove semantic and resource properties of that same program, and carry those properties
through explicit compilation stages. There is substantial useful mathematics and there are already
composition rules, negative controls, artifact equations, and axiom checks. Starting over would
discard much of the right work.

The central problem is that the implementation does not consistently make that idea the easiest
path. Too many meanings and side conditions are reconstructed by convention: which parser was
used, which record offset is intended, which input preparation a row assumes, which finite fuel is
sufficient, which cost interpretation is exact, and which theorem actually binds an artifact.
Reviewers must reconstruct these facts from several large modules and historical comments.
Agents respond by building local bridges and local checks, which create further interfaces to learn.

**My strongest recommendation is to redesign the internal proof contract before reorganizing the
folders.** The surface language can remain recognizable. Its internal elaborated representation
and reusable semantic judgment need firmer boundaries. The present `specTriple` is predominantly
a prepared-input assertion; using it as the principal modular Hoare interface creates avoidable
work at every sequential composition. See P01–P05 in `ProofArchitecture.md` for the precise analysis.

“The language design is complete” is a reasonable statement about intended syntax and expressivity.
It should not freeze internal semantics that still conflate missing input with zero, a malformed
claim with an absent claim, or a successful parse with a physically meaningful execution.

## Measured scale and what the measurements do not say

The reproducible inventory found:

| Measurement | Current snapshot |
|---|---:|
| Lean files, including the root umbrella | 1,133 |
| Physical lines, including comments and blanks | 526,221 |
| Files reachable from `FormalRV.lean` | 1,129 |
| Files outside that import closure | 4 |
| Lean lines under `Examples` | 80,424 |
| Lean lines under `Audit` | 119,015 |
| Largest file, `Audit/Vanilla/Proof.lean` | 9,293 lines |
| `Core.QuantumGate` transitive import dependents | 970 |
| Duplicate-name groups the existing scanner classifies as identical statements | 71 |

The duplicate scanner is heuristic: namespaces, local notation, and implicit variables must be
checked before merging any pair. Import reachability is not semantic dependency and does not prove
that a file is useful. Nevertheless, it is inaccurate to describe most of the current tree as dead,
unbuilt legacy code: almost all of it is reachable. Moving files alone will not remove this burden.

The comment-stripped lexical scan found no `sorry` tokens. Its one `axiom` token is the deliberately
rejected self-test in `Verifier/ProofGate.lean:59`. Occurrences of `admit` include structure fields,
not necessarily admitted proofs. The 26 `native_decide` tokens also require declaration-level
dependency analysis; this report does not claim they taint a headline theorem. This census is not
a substitute for `#print axioms`/`#verify_clean` on the exact public theorem.

See `Inventory.json`, `inventory.py`, and the complete check logs for reproducibility.

## Prioritized finding register

Severity describes impact on this project's intended claims. P1 means a correctness, claim, or
verification-boundary issue worth addressing before expanding the corpus. P2 means a substantial
maintainability or reviewability issue. “Confirmed” can mean source-confirmed behavior; execution
evidence is identified separately. A valid conditional theorem is not a Lean soundness bug.

### A01 — P1: the principal semantic judgment has the wrong shape for modular reuse

**Evidence.** `QParamSpec/QParamMeaning.lean:53` zero-fills unnamed input wires;
`QParamSpec/QParamMeaning.lean:866–902` defines the prepared-input `specTriple`;
`QParamSpec/QParamCompose.lean:933` supplies `SpecTriple.seqBlind` using a whole-channel equality
after forgetting/resetting the interface complement. These are actual definitions, not an inference
from slow proofs. Related source details and qualification are in `ProofArchitecture.md`.

**Impact.** A theorem about one prepared input is insufficient to apply a gadget to a state produced
by an earlier gadget. The next proof must reconstruct locality, arbitrary-context validity, record
state, coherence, and reset conditions. This explains why adding another sequence lemma does not
end the back-and-forth: the missing information is in the premise contract.

**Recommendation.** Use a semantic core quantified over arbitrary admissible input states, with
explicit ownership/frame and classical-record conditions. Keep current prepared-input specs as
derived adapters for source assertions and worked examples. Prove the adapter once. Preserve basis
and density lemmas already available; strengthen their public interface at the seam.

**Acceptance.** A measurement-based adder followed by another gadget should compose using their
published contracts, a proved implication between post/preconditions, and a layout certificate.
The client should not unfold `toBaseCom`, the matrix interpreter, parser internals, or both gadget
bodies. Include an entangled spectator in the framing test; basis-state correctness alone is not
the required quantum frame property.

### A02 — P1: invalid execution and a successful spec can coexist

**Evidence.** `QParamSpec/ProgramSatisfiesItsSpec.lean:59–75` does not itself require a well-formed,
trace-preserving lowered program. `QParamSpecPPM/WriterArmVacuity.lean:98,123,189` already records
out-of-range measurement yielding a zero channel and zero satisfying writer assertions. This is
a current known limitation, not a newly discovered contradiction in Lean.

**Impact.** A postcondition that permits zero output can certify no physical execution at all.
An axiom-clean proof and a separate satisfiable cost row do not repair that missing connection.

**Recommendation.** Make execution validity part of the certified-program interface. For full
programs require a normalized input and a trace-preserving semantics under admissible parameters;
for a measurement branch use the correct trace-nonincreasing instrument with explicit branch mass.
Keep “this branch has zero probability” expressible, but never let it stand in for success of the
whole program. Separate q-wire and classical-record references in the resolved representation.

**Acceptance.** Invalid indices, colliding record/data storage, undeclared symbols, exhausted
elaboration fuel, and malformed calls must fail before obtaining a certified-program value.
Documented zero-channel counterexamples must be rejected at that boundary.

### A03 — P1: source-file freshness is outside the normal build dependency model

**Evidence.** `QParamSpec/Core/SourceLoad.lean:98` reads source through elaboration-time IO.
`QParamSpec/FromProg.lean:163,197,244`, `QParamSpec/QParamFromProg.lean:75,118`,
`QParamSpecPPM/FromQppm.lean:57,96`, `QParamQEC/FromQec.lean:68`, and
`QParamSys/FromSys.lean:74,120` use these reads without registering artifact inputs with Lake.
`../lakefile.toml` declares the library but no artifact input targets. `QParamQEC/FromQec.lean:18`
explicitly tells contributors to change the reading Lean file after changing its source artifact.

**Reproduction.** `freshness_probe.py` builds an isolated Lake project using the same toolchain and
the same elaboration-time IO pattern. Initial build succeeds. Editing only the external input
leaves `lake build` green. Direct elaboration then fails the assertion about that input.
`FreshnessProbe.json` preserves the commands and results. No FormalRV source/artifact was edited.

**Impact.** “Both sides are parses of files on disk” means the files at the last elaboration, not
necessarily the current files. A theorem can remain perfectly valid about an obsolete constant.
This undermines both human confidence and automated iteration.

**Recommendation.** Make source files and their transitive `use` closure real build inputs, with
deterministic generated modules or an equivalent Lake target dependency. Track compiler/schema
version and build configuration too. The dependency must reach the theorem consumers, not merely
a separate script that rereads one file. A source digest is provenance, not a semantic correctness
proof; retain the parsed-object and compiler-refinement obligations.

**Acceptance.** Change only a leaf include; the consuming binding and its downstream certificate
must rebuild and reject a deliberately incompatible spec. Test `.prog`, `.qppm`, `.qec`, and
`.sysprog`. Stop requiring meaningless content edits to `.lean` files as a cache workaround.

### A04 — P1: resource readers can turn an invalid claim into no claim

**Evidence.** `QParamSpecQEC/Spec.lean:102–118` uses `filterMap` in `parseResource`, discarding invalid
numbers and unrecognized line shapes. `declared` chooses the first duplicate key;
`specQECCostOK` checks only recognized keys and accepts absence. Its multi-line tolerance docstring
does not match the implementation. The separate PPM case is reproduced in `ProofArchitecture.md`:
a present `meas` expression `(` is reported as present while its check succeeds as if absent.

**Executed probes.** The Lean snippet in `LeanProbes.txt` compiles and establishes these evaluations:

| Input to the QEC resource reader/checker, with an empty body | Result |
|---|---|
| `resource { merges: nonsense }` | parsed as `[]`; accepted |
| a block with `merges: 999` on a continuation line | parsed as `[]` |
| `resource { merges: 0, merges: 999 }` | first value wins; accepted |
| `resource { mergse: 999 }` | unknown key ignored; accepted |

These are component API probes, not a claim that every full-file parser accepts every malformed
input. The component is used by the resource binding command and is independently exposed to
proof authors, so its behavior matters. `QParamSpecSys/Spec.lean:1303–1315` contains a similar
`parseBlockKV` implementation and should be included in the same repair audit.

**Recommendation.** Parse resource blocks once into typed keys and expressions using
`Except Diagnostic`. Preserve `Absent`, `Present valid`, and `Invalid` as distinct states.
Reject unknown and duplicate keys. Represent a complete expected resource schema explicitly;
reserve partial-column checking for an API named as such.

**Acceptance.** Malformed-present, duplicate, misspelled, unknown, and missing-required claims
must fail independently of which frontend/check command is used. A key-presence list is useful
reporting, but should not be the extra convention needed to make a checker meaningful.

**Related dropped-operation defect.** P20 in `ProofArchitecture.md` reproduces a nonempty
`ppmRot` AST with synthesis magic count 9 yielding an empty lowered program, zero reported
refusals, and acceptance of declared zero measurements/magic/statements. This is separate from
malformed resource text: an operation silently disappears along the count/check route. Every
constructor needs an explicit supported lowering or a refusal carried in the same result.

### A05 — P1: the OCaml compiler's “exact” output is not a trustworthy contract yet

**Evidence and reproductions.** See `Compiler.md`. The reviewer rebuilt the compiler and reproduced
declaration-order-dependent call counts in an acyclic ten-gadget chain, machine-integer overflow,
a generic controlled-CCX lowering that introduces Shor-specific free wire expressions, and a
misspelled code-distance option silently selecting a default. Some exact-label/count issues were
already known in earlier reviews and remain present.

**Impact.** Matching a finite corpus does not validate symbolic arithmetic, general input handling,
or the label attached to a bound. Overflow also affects closed-wire equality used in optimization,
so the risk is not confined to a displayed number.

**Recommendation.** Use unbounded arithmetic matching Lean; resolve and type-check the call graph;
replace fixed iteration counts with topological evaluation or a justified recursive recurrence;
make bound kinds explicit. Introduce a generic fresh-wire allocation interface and verify its
footprint. Return a diagnostic on unsupported forms. At the compiler boundary, prefer an
untrusted fast compiler plus Lean-checked per-pass certificates/translation validation to proving
two independent frontend implementations equivalent all at once.

**Acceptance.** Equivalent gadget declaration orders give identical resource results; closed index
equality cannot overflow; generic lowering introduces no undeclared names; CLI refusal is a
nonzero exit; emitted claims state exact/upper/lower and the relevant parameter domain.

### A06 — P1: the public claim is not a single inspectable object

**Evidence.** `ExamplesAndClaims.md` traces the current paper and vanilla endpoints. Several strong
names denote conditional wrappers, a single parameter point, or supplied success assumptions.
Some important Gidney2025 resource theorems are genuinely parametric; this is not uniform across
the papers. The old root `../API_INDEX.md`, `../claims.yaml`, and `Audit/README.md` reference
removed headline declarations. Running `check_claims.py` finds 11 unresolved references.

**Impact.** A reviewer can find a theorem named as a factorization result without finding a proof
that the concrete compiled program, its recovery algorithm, and its resource vector satisfy that
result together. Adding more wrappers or adjectives makes this harder to notice.

**Recommendation.** Export one reviewable certificate for each intended claim. It must identify the
source and compiled objects, admitted parameter domain, execution semantics, success event and
recovery function, resource metrics, approximation error, and external physical assumptions.
Expose missing fields as named obligations in the status report. Do not count a theorem that assumes
the desired algorithmic success as a completed implementation proof.

**Acceptance.** A reviewer starts from a single export and can read every assumption without opening
its proof body. For each bound they can tell whether it is a concrete instance or universally
quantified. A success event must refer to an output computed from the program's records; externally
supplied factors may appear in mathematical hypotheses, but cannot be mistaken for a recovery
algorithm that finds them.

### A07 — P2: extraction of shared lemmas is often unfinished, creating another copy

**Confirmed examples.**

- `QParam/GateLangLemmas.lean:46,54` introduces shared `eval_var_cons_ne/self`, but the same
  statements and proofs remain at `QParam/Ex1_ParallelH.lean:99,105` and
  `QParam/ExH_QFT.lean:132,138`. Those consumers do not import the shared file.
- `forgetRest_add` appears at `Examples/Lookup/ListDriver.lean:131`,
  `QParamPPM/JunkForget.lean:51`, and `QParamSpec/Basis/ForgetMix.lean:52`.
- The existing duplicate scan reports 71 identical-statement groups and 41 similar groups.
  Its full candidate list is preserved in `check_duplicate_theorems.log`; not all are proven
  redundant without namespace and type checking.

**Impact.** A new “single home” file can increase duplication if callers are not migrated in the
same unit of work. Its confident header then points the next agent to a consolidation that did not
actually happen.

**Recommendation.** A shared-lemma extraction is complete only when there is one implementation,
known consumers use it, and any retained compatibility names are aliases with a removal condition.
Put linear-map/partial-trace algebra below PPM and examples, environment laws next to expression
evaluation, and layout laws next to the layout representation. Avoid a catch-all “Utils” file.

**Acceptance.** Choose these two families as a small migration. Check the actual elaborated types,
migrate all callers, and rerun the duplicate census. Do not force unrelated same-named lemmas
into a common definition merely to make a text scanner happy.

### A08 — P2: import direction does not match semantic ownership

**Evidence.** `QParamSpec/QParamMeaning.lean:28` imports the file-loading/spec parser layer.
`Examples/Lookup/ListDriver.lean:34` imports Grover's gadget proof for reusable infrastructure.
The specialist reports show examples importing paper audits and papers importing each other.
`check_layering.py` currently reports 54 warnings, including real upward imports and stale policy
matches after the move of `GateLang`; its exit code is still zero.

**Impact.** A universal lemma becomes unavailable without importing an unrelated algorithm, or an
agent duplicates it to avoid that dependency. A generic parser or proof change then drags a large
unrelated closure into rebuilds and review.

**Recommendation.** Split pure syntax, resolved representation, semantic definitions, semantic laws,
and file/command reflection. Mathematical semantics should not import a source-file command.
Shared arithmetic or quantum lemmas must not live in an example/paper folder. Allow downstream
example/audit aggregators to import applications; prevent application-specific proofs from leaking
into lower contracts. Distinguish a mathematical abstraction with a proved bridge from a rival,
unjustified interpreter—do not ban useful semantic views solely by their return type.

**Acceptance.** Give each module a small stable role and check role-to-role import edges. Retain
temporary exceptions with owners and specific exit conditions. A path rename should not require
inventing a new interpretation of the layer rule.

### A09 — P2: the default build mixes the library, examples, audit experiments, and tests

**Evidence.** `../FormalRV.lean` imports the language, all example proofs, many paper lanes, file
pins, demonstrations, and compiler checks. `QParam.lean:32–47` imports the exercise families.
All 107 example Lean files are in the default root closure. The largest proof modules exceed
5,000–9,000 lines. Import dependence on a foundational module reaches most of the project.

**Impact.** It is hard to tell which modules form the supported library API. Editing an input to a
large shared closure may require substantial rebuilds. Randomly splitting a long file into an
import chain preserves most of that coupling and adds navigation cost.

**Recommendation.** Create explicit targets for the core library, frontend/reflection tools,
examples, tests, and each application. Keep a CI “all maintained targets” target so separation does
not silently reduce coverage. Split long files by contract and dependency, not line count alone:
definitions below laws, laws below instances, and test/report commands at leaves.

**Acceptance.** A parser change can be checked with frontend tests; an arithmetic lemma with its
consumers; a paper endpoint with its claim target. CI still covers the maintained corpus. Publish
import-closure and elaboration-time budgets as diagnostics, not arbitrary limits on mathematics.

### A10 — P2: the migration has left the governance layer out of sync

**Executed evidence.** Eight existing guards were run. Four pass and four fail:

| Existing check | Result in this working tree |
|---|---|
| `check_layering.py` | pass, with 54 warnings and stale baseline notices |
| `check_closure.py` | fail: 8 regressions, mostly removed modules plus stale path policy |
| `check_claims.py` | fail: 11 unresolved claim references |
| `check_system_ledger.py` | fail: many removed modules still in the ledger |
| `check_semantics_rails.py` | fail: one newly detected route and 12 stale allowlist entries |
| `check_prog_sole_source.py` | pass |
| `check_chain_rules_enforced.py` | pass |
| `check_duplicate_theorems.py` | exit 0; advisory duplicate findings |

The workflow also actually runs the missing `FormalRV/QParamSys/ExampleCorpus.lean`.
The inventory separately finds missing `FormalRV/Audit.lean` in workflow commentary; that latter
reference is not itself a failing command. No missing local imports were found in the current root
closure. Thus the issue is a stale CI/documentation contract, not an observed missing-import failure
of the root build. A full Lean rebuild was not attempted.

**Recommendation.** Finish each migration vertically: source, imports, public entry, active docs,
claim manifest, checker policy, and test invocation. Generate inventories and headline tables from
one manifest, and have Lean validate declaration names and types. Do not maintain competing status
claims in root prose, paper prose, YAML, and independent script tables.

**Acceptance.** All current CI commands point to existing files and the current public claims resolve.
Archive obsolete planning/audit prose as historical with a date. There should be one short current
onboarding path and one current status report, with historical investigations linked from them.

### A11 — P2: `#chain_gate` is useful syntactic evidence, not proof of essential dependence

**Evidence.** `Verifier/DepGate.lean:19–36` traverses constants in both declaration types and values.
Its header frames the check as answering whether changing a gadget spec would break the headline.
The executed snippet in `LeanProbes.txt` proves `True` by applying a constant function to an
unrelated theorem. `#chain_gate` accepts the unrelated theorem as cited, although beta reduction
discards the argument entirely.

**Impact.** A dependency gate can confirm that a name occurs without establishing the claimed
logical connection. A type-only mention also counts. This is not a failure of its implemented
closure computation; it is a limitation of interpreting that computation as semantic necessity.

**Recommendation.** Document or rename the command around constant occurrence. Keep it as a
regression aid, and inspect the actual contract and conclusion for semantic adequacy. Use typed
composition certificates and targeted negative-control examples to establish the intended route.
Do not try to replace the current gate with a supposed general algorithm for “necessary lemmas.”

### A12 — P2: naming and documentation preserve the history more clearly than the API

**Confirmed examples.**

- `Core/Gate.lean` declares `FormalRV.Framework.Gate`; its header still describes future quantum
  files and an earlier architecture. `QParam/GateLang.lean` and its shared lemmas still inhabit
  `FormalRV.Shor.Program.GateLang`. These compatibility choices are understandable, but the mapping
  from file to public namespace needs one explicit policy.
- `QParamSpec/Core/SourceLoad.lean:25` advertises an `Exercise/` fallback; the code uses
  `FormalRV/Examples/`. The comment now contains two incompatible descriptions of the same API.
- `QParam/GateLangLemmas.lean:19–24` says it imports its definitions “and nothing else,” but it also
  imports `Verifier.ProofGate`. This is minor behaviorally and symptomatic editorially.
- The PPM/spec reviews identify `seqConseq` advertised without a corresponding declaration,
  incomplete `*SpecSat` names, and literal constants hidden behind apparently general interfaces.
- “Unconditional” is defined in the old glossary as discharging one previously named assumption;
  this is easy to read as no remaining assumptions. “Exact” resource labels have a concrete compiler
  mismatch. These are different severities and should not be treated as cosmetic renaming together.

**Impact.** Long warning-filled histories and repeated “one home” assertions increase reading time
without replacing a compact description of the current type, inputs, outputs, and limitations.

**Recommendation.** Public names should identify the subject and property: `preparedInputCorrect`,
`channelRefinement`, `resourceUpperBound`, `resourceExactAt`, `specToSuccess`, or
`artifactMatchesCompilation` where appropriate. Put status and discharged assumptions in the
manifest/type rather than adding `Real`, `Final`, `Honest`, `Welded`, or `Unconditional` indefinitely.
Preserve genuinely different measured/coherent objects and their bridges. Use compatibility aliases
for deliberate public migrations. Move incident narratives to dated design decisions and concise
regression tests; keep the current contract and any active caveat adjacent to the declaration.

## Proposed smaller architecture

This is a logical decomposition first. Do not create another parallel tree containing copies of all
current definitions. Assign existing modules to these roles, repair dependency edges, then move or
rename modules when their consumers are ready.

```text
Language/          Surface syntax, source locations, names, widths, checked/resolved IRs
Frontend/          One strict parse/resolve/check pipeline; includes and artifact bindings
Semantics/         Canonical instrument/channel meaning; validity; equivalence and frame laws
Spec/              Typed assertions and the reusable judgment; prepared-input source adapters
Resource/          Metric definitions and exact/bound algebra, tied to the same program identity
Compilation/       Passes, per-pass obligations, certificate checker and composition
Library/           Reusable gadget contracts and implementations, independent of any paper
Applications/      Vanilla Shor and paper-specific programs/instances/claims
Tests/             Parser controls, semantic counterexamples, artifact and regression tests
```

The four language stages remain distinct. A uniform framework should share the necessary
composition laws and diagnostic conventions, not erase stage-specific information. For example,
QEC logical-cycle demand and physical scheduling supply are different quantities and need different
types even when they participate in the same final certificate.

### 1. A checked program boundary

Parse the source once to a source-located AST, then resolve names, parameter arities, recursive call
structure, widths, wire spaces, and spec keys into an explicit checked representation. Store a
relation back to the surface object. Free references and invalid expressions must remain errors.
Use distinct reference types for quantum wires, records, and parameter binders; avoid string-based
lookups as the semantic interface. Scope identifiers in symbolic IR and prove bounds at the checked
boundary; do not force every symbolic arithmetic expression into a deeply dependent `Fin` term.

If evaluating a recursive definition needs a budget, expose `OutOfFuel` and prove successful
evaluation agrees with the intended semantics, or use a well-founded definition with explicit
decrease obligations. Returning zero/empty code on exhaustion silently changes the proposition.

### 2. A reusable semantic contract

The schematic shape, not proposed compiling Lean code, is:

```text
GadgetContract(g, params, layout):
  admissible parameters and a valid quantum/classical layout
  well-formed implementation under those conditions
  behavior for every state satisfying Pre(params, layout)
  explicit relation between input/output records and quantum state
  footprint/locality sufficient for framing, including entangled spectators
  Post(params, layout), including returned ancillas where promised
  resource relation for this same g and these same parameters
```

For a deterministic complete program, the semantic map should be trace preserving. For a measured
program, represent the instrument/record distribution explicitly. For an approximate implementation,
use one stated distance/error notion with proved composition rules. Unitary interpretations, basis permutations,
and density maps remain useful mathematical views when related by proved lemmas to the canonical
meaning. Avoid both extremes: duplicating independent semantics, and banning every helpful view.

Place source binders and `requires` pointwise: each admitted parameter/binder assignment must imply
the corresponding behavior. Do not implement logical meaning by inspecting whether a proposition
happens to be syntactically an implication. Preserve syntactic binding decisions as explicit fields
of elaborated assertions.

### 3. Resource proofs that say what they count

Use distinct types for logical gate counts, physical operations, time units, space, probability/error,
and direction of a bound. Summing both branches may be an upper bound; sequential depth is not a
scheduled parallel makespan; a symbolic recurrence is not a closed exact expression until connected
by a theorem. Make each relationship explicit instead of relying on a shared `cost` record name.

For circuits, prove reusable sequence/loop/call recurrence lemmas once. For physical scheduling,
prove capacity and dependency constraints over a schedule certificate, with the hardware model as
an explicit input. Compose the semantic and resource conclusions on the identical checked object.

### 4. Compilation should carry evidence, not require matching implementations by memory

Use the OCaml compiler for fast transformations and scheduling. Specify each pass's input/output
contract in Lean and check an emitted witness/certificate, or prove a Lean reference pass and
translation-validate the OCaml result against it. Arbitrary PPM/QEC channel equivalence is not a
cheap check; use local verified rewrite rules, layout witnesses, and compositional certificates.

Each pass returns the transformed program, updated layout/record map, resource relation, error
contribution, and sufficient evidence to compose with the next pass. The checker should reject an
unsupported pass; it should not make an obligation disappear. Corpus byte-equality tests remain
valuable regressions, but two implementations agreeing on examples can share the same mistake.

### 5. A small human review package per claim

Generate a compact report from the certificate, containing:

1. The exact source artifact and transitive include identities, compiler options, and output identity.
2. The normalized **human-readable** spec, including parameter domain, input preparation, records,
   success event, and resource metric definitions. Keep both parsed syntax and semantic explanation.
3. The exported theorem statement, named residual obligations, and actual transitive axioms.
4. A non-vacuity witness in the intended domain plus, where feasible, a construction for every
   admitted parameter. One N=15 witness does not justify every RSA-size case.
5. The exact lowering/refinement chain, errors, physical assumptions, and whether each bound is
   parametric or a particular instance.
6. Focused negative controls that attack the advertised claim, not merely successful parsing.

A reviewer should not need to understand the OCaml implementation or 9,000 lines of proof tactics
to determine **what has been proved**. They may still need to inspect definitions and mathematical
assumptions to judge whether that theorem models the intended algorithm and hardware.

## Migration sequence, with concrete completion conditions

### Phase 0 — restore a reliable baseline and status

Finish the current migration's broken CI paths and stale claim references. Publish one active
architecture/status entry; archive superseded instructions. Record which target and artifact hashes
were checked. Introduce proper artifact/include build dependencies before relying on incremental
green builds. Do not broaden theorem claims to make old manifest names pass.

Completion: all maintained check commands run against current modules, claims resolve, and the
source-only mutation tests rebuild their consumers. This can be done without changing the language.

### Phase 1 — close the error-handling and compiler boundary defects

Unify strict resource parsing; reject unknown/duplicate/invalid declarations. Fix compiler integer
arithmetic, graph evaluation, failure exit codes, and generic control-wire allocation. Make exact vs
bound status truthful. Remove silent truncation/defaults at checked interfaces.

Completion: the small reproducers in the specialist notes either refuse or yield the correct result;
existing valid examples still pass. A parser property, a resource bound, and semantic refinement
must remain separately identified in the report.

### Phase 2 — pilot the new contract on one measured composition

Use the existing measurement-based adder and a caller. It exercises records, ancillas, arbitrary
placement, sequential composition, and resource recurrence; a purely unitary toy would miss the
current interface problems. Build one universal contract adapter to the existing canonical
semantics and prove the old prepared-input result from it. Prove the caller using only the new
interface and existing arithmetic facts. Keep an old theorem available as a regression during the
transition; do not introduce a second independent semantics.

Completion: two genuine consumers use the same contract; no consumer replays the gadget body;
the frame proof works with a spectator; invalid layout cannot construct the certificate; the
compiled artifact and resource claim are attached to the same source program. Measure reduction
in consumer proof dependencies and proof size before choosing wider migration scope.

### Phase 3 — migrate reusable facts and complete one vertical Shor path

Finish selected shared-lemma extractions, including all consumers. Move universally useful facts
out of examples and paper folders. Migrate the vanilla chain from source through measured semantics,
PPM, QEC and system resources using the published contracts. If algorithmic or hardware obligations
remain, list them as such; do not rename the wrapper as a completed end-to-end result.

Completion: one review package satisfies the checklist above. Only then use its contracts to
expand the paper lanes. Physical model assumptions need not be eliminated, but must be visible.

### Phase 4 — simplify the physical tree and public names

Split library/test/application targets, narrow import closures, and move files according to their
established roles. Retire old proofs only after their remaining consumer graph is understood.
Use Git history for obsolete implementations and dated design decisions for useful rationale.

Completion: aliases have owners and removal conditions; root docs and generated indexes identify
the same public API; no paper needs another paper's implementation to import a universal lemma.

## How to make agent contributions consistent

The current project already has many instructions. More prohibitions alone are unlikely to help.
Make the unit of contribution smaller and give it a machine-checkable destination.

For each task, record the exact public declaration or contract being extended, the accepted semantic
meaning, the owning module, existing lemmas searched, the concrete consumers to migrate, permitted
source/spec changes, and the completion check. Keep this in one current work ledger. Before a new
lemma is created, search by both name and type/meaning; a file-name census misses private duplicates.

An extraction task should include its call-site migration. A proof task should not silently rewrite
the source spec to make it provable. A semantic-interface change should be a separate reviewable
decision with the before/after claim and preserved adapters. An unfinished obligation should remain
visible in the claim status rather than being replaced by another theorem that assumes it.

Use narrow independent ownership for parallel agents: one owns the interface, others prove
consumers against it. Do not have several agents concurrently invent the same frame or environment
algebra in separate paper folders. Generate dependency/duplicate/status reports from the current
tree; keep narrative handoffs short and dated. The objective is fewer concepts a contributor must
remember, not more documents declaring which of several concepts is the authoritative one.
