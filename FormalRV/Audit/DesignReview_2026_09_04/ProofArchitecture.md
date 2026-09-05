# Semantic and specification architecture review

Reviewed 2026-09-04. Scope: `QParamSpec`, `QParamSpecPPM`, selected `QParamPPM`,
`Descent`, and the specification entry points of QEC/System. This is a review of the working
tree, not a claim that the entire project was rebuilt. No production source was changed.
The Lean skill's read-only review discipline was used. Source line numbers identify the working
tree examined during this review and may move as other work continues.

## Main diagnosis

The fundamental problem is the contract between the specification language and the proof library.
`specTriple` looks like a Hoare triple, but it runs a command on one prepared input state. Its
postcondition, meanwhile, is a partial assertion about a band. Ordinary sequence and frame rules
cannot compose these two different abstractions. Much of the subsequent library reconstructs a
universal, local contract from that fixed-input test using basis actions, pair actions, cell lists,
record mixtures, freshness, context congruence, and parsed-field equalities. These are real proofs,
but callers pay for the original interface mismatch repeatedly.

A second problem is that the object named “program satisfies its spec” does not have a consistent
meaning across layers. The source version checks several columns; the PPM version checks only the
quantum triple and evaluates record bands in a different context. Other checkers silently treat
malformed written values as omitted claims. A human has to reconstruct which parts of the file
were actually checked from source code and historical comments.

The way to make this substantially smaller is to define a small semantic contract first, interpret
all parsed clauses into that contract at one bound environment, and make every compiler return or
prove one typed refinement certificate. Keep the existing mathematical proofs as implementations
of the contract. Adding another family of ad hoc “row” lemmas will not solve the root problem.

## Findings ledger

Priority means review urgency, not proof-kernel unsoundness. “Confirmed” below means directly
visible in definitions or a reproduced check. “Existing documented” means the repository already
contains evidence; these are retained because they are still architectural problems, not presented
as new discoveries.

| ID | Priority | Finding | Evidence/status |
|---|---|---|---|
| P01 | High | The central triple is a fixed-input test, not a universal Hoare contract | Confirmed definition |
| P02 | High | Writer postconditions accept an annihilating program; top-level satisfaction does not require physical well-formedness | Existing documented, current |
| P03 | High | Binder scope makes preconditions globally quantified separately from conclusions; outcomes uses a syntax-dependent workaround | Confirmed definitions |
| P04 | High | `ppmSpecSat` omits outcomes, resource, and classical postconditions | Confirmed definition |
| P05 | High | PPM's spec context loses the declared record base and does not carry the array environment | Confirmed definitions |
| P06 | High | Malformed PPM resource expression is reported present and passes the checker | Reproduced with Lean `#eval` |
| P07 | High | Ground PPM lowering silently truncates at fixed call fuel; separate refusal walkers do not track it | Confirmed source path; no long-chain runtime test |
| P08 | High | `frameRefusals` may diverge on valid terminating recursive gadgets | Confirmed recursion/branch logic; deliberately not run to a hang |
| P09 | Medium | Ground PPM lowering uses a fixed ancilla base 64 independently of `dataW` | Confirmed source path |
| P10 | High | Specification evaluation is totalized by zero and fuel is semantic input | Existing documented, current |
| P11 | Medium | Block, definitions, program, layout and environment can be paired independently | Existing documented, current |
| P12 | Medium | `Assertion.err` is parsed but unused in semantic satisfaction | Existing documented, current |
| P13 | Medium | Two expression languages and multiple interpreters impose expensive transport work | Confirmed structure and semantics |
| P14 | Medium | General proof infrastructure imports example and arithmetic application modules | Confirmed imports |
| P15 | Medium | The generic Hoare interface duplicates names and advertises a missing theorem | Confirmed declarations/search |
| P16 | Medium | “Nonvacuous/satisfiable” checks often prove less than the name suggests | Confirmed definition; endpoint inventory is in companion audit |
| P17 | Medium | `denote` names a deliberately incomplete bit simulation | Existing documented, current |
| P18 | Medium | Checkers duplicate and disagree on handling unsupported claims | Confirmed definitions |
| P19 | Low | Historical incident prose, obsolete names and wrong-home helpers obscure the current API | Confirmed examples |
| P20 | High | A symbolic rotation with declared synthesis cost is erased, gets zero refusals, and passes a zero-resource claim | Reproduced with Lean `#eval` |

### P01 — Replace the prepared-state test at the compositional boundary

Evidence:

- `QParamSpec/QParamMeaning.lean:53`, `Ket.toVec`, starts unspecified wires at `false`.
- `QParamSpec/QParamMeaning.lean:866`, `specTriple`, forms exactly
  `rhoIn := toVec assumes * (toVec assumes)ᴴ` and tests `c_eval C rhoIn`.
- `QParamSpec/QParamCompose.lean:933`, `SpecTriple.seqBlind`, requires identical parsed middle
  assertions, matching binders, a particular syntactic ket arm, and the additional equation
  `c_eval C2 sigma = c_eval C2 (forgetRest ... sigma)` for every matrix `sigma`.
- `QParamSpec/SpecTripleCallFrame.lean:85`, `CellStep`, is already the ordinary universal shape:
  `forall rho, satCells L rho -> satCells M (c_eval C rho)`.
- `QParamSpec/SpecTripleCallFrame.lean:1` explains the bridges needed to turn a callee's one
  prepared-state row into a statement about every caller state and its untouched wires.

Consequence: a gadget proves its behavior only when all unspecified wires are zero, although a
caller usually has live data on those wires. Calling it needs a second proof of locality and
coherence. For non-basis states, “works on every basis input” is also insufficient: it loses
relative phase/coherence. The `IsPairChannel` machinery correctly supplies information missing
from the row, but that information should be part of the reusable gadget contract.

The `seqBlind` side condition is stronger than ordinary footprint independence. A command that
does not touch a forgotten wire preserves that wire, so its **full output** still differs from
the output after resetting it. Even `cskip` fails this equation when the forgotten wire contains
nonzero data. The file's own satisfiability witness at `QParamCompose.lean:1021` needs the middle
assertion to name every wire. The docstring “re-prepares (or simply ignores)” at line 942 is
therefore misleading for the “simply ignores” case.

Recommendation: introduce one `Hoare P C Q := forall rho, ValidState rho -> P rho -> Q (eval C rho)`
or the appropriate homogeneous version over positive subnormalized states. Interpret local
assertions as predicates on states; make preparation a separate operation. Retain the present
judgment under an explicit name such as `PreparedInputSpec`, and derive it from the universal
contract. For a caller to use an old prepared-input theorem, its adapter must explicitly supply
the missing locality/coherence proof; do not silently strengthen old theorems.

Do not simply delete the existing cell/pair/mixture machinery. It contains useful implementations
of this universal contract and should be moved below a single API.

### P02 — Physical validity must be part of an accepted program certificate

Evidence:

- `QParamSpecPPM/WriterArmVacuity.lean:98`, `meas_out_of_range_is_zero`, proves an out-of-range
  measurement is the zero channel.
- `QParamSpecPPM/WriterArmVacuity.lean:123`, `satisfiesWriter_zero`, proves every writer accepts
  the zero matrix.
- `QParamSpecPPM/WriterArmVacuity.lean:189`, `specTriple_holds_of_zero_channel`, assembles these
  into a passing writer row.
- `QParamSpec/ProgramSatisfiesItsSpec.lean:59` demands successful lowering but no `WF`, CPTP,
  trace-preservation or in-bounds certificate.
- `QParamSpecPPM/Obligation.lean:148` likewise requires successful lowering and `specTriple`,
  without physical validity.

This is not a Lean inconsistency: support predicates naturally accept zero, and the theorem
correctly proves the predicate that was written. The defect is allowing a nonphysical
annihilating command to be called a program satisfying a physical specification. A positive
probability requirement can rule zero out on selected rows, but `Outcomes.none` cannot.

Recommendation: make successfully checked commands carry well-formedness and a preservation
theorem, or add these fields to a `VerifiedProgram` certificate. Place bounds and distinctness
checks at the typed elaboration boundary. Use source-derived layout, not a hand-supplied large
dimension, to prove the generated ancillas/records fit. For probability claims, separately prove
that the prepared input is normalized. Do not redefine every support predicate to exclude zero:
that would make linearity/mixture proofs harder and would treat the symptom at the wrong layer.

### P03 — Quantification and `requires` are not one compositional semantics

Evidence:

- `QParamSpec/QParamAst.lean:289`, `underBinders`, binds the prefix.
- `QParamSpec/QParamAst.lean:299`, `SpecBlock.pre`, is `underBinders ... requires`.
- `QParamSpec/ProgramSatisfiesItsSpec.lean:59` uses this whole proposition as the antecedent.
- `QParamSpec/QParamMeaning.lean:866` independently binds the prefix again for the triple.
- `QParamSpec/QParamMeaning.lean:1347`, `specOutcomesOf`, independently binds it again and guards
  only with `requires.guard`.
- `QParamSpec/QParamExpr.lean:521` defines `.imp P Q`'s guard as `P`, all other forms as `tt`.

The resulting shape is approximately `(forall x, Requires x) -> (forall x, Post x)`, rather than
`forall x, Requires x -> Post x`. For `forall x < 2` and `requires x = 0`, the former antecedent
is false, although the latter has the meaningful admissible instance `x = 0`. The comments at
`QParamExpr.lean:506` record how an implication was introduced into Shor's `requires` to avoid
exactly this global-precondition problem.

The workaround makes meaning depend on proposition syntax. `P -> Q` and `not P or Q` have the
same logical meaning, but only the first grants an outcomes guard `P`. Further, `specTriple` and
`specCregOf` do not apply this guard at all. Thus the same prefix and `requires` are interpreted
with different scopes in different columns.

Recommendation: elaborate one bound context and interpret **all** columns under one pointwise
implication. If the intended language has a separate domain invariant and per-binder assumption,
give those two roles separate AST fields with documented scope. A syntactic extractor from an
arbitrary logical formula is not a stable semantic interface. Prove equivalence for each existing
block whose meaning is intended to remain unchanged; this migration can alter meaning and needs
human review of the contract.

### P04 — `ppmSpecSat` is not “PPM program satisfies its spec”

`QParamSpecPPM/Obligation.lean:148` conjoins only `ppmDenote ... = some C` and `specTriple ... C`.
It says nothing about `outcomes`, `resource`, or `ensures.creg`. In contrast,
`QParamSpec/ProgramSatisfiesItsSpec.lean:59` includes `specOutcomesOf`, `specCregOf`, cost,
layering, and resource-key coverage.

`QParamSpecPPM/SpecParse.lean:103`, `semanticLines`, removes every resource line from the block;
the associated source comments correctly say this makes `specCostOK` vacuous. This is defensible
inside a column-specific parser adapter, but it needs a single mandatory aggregate certificate
at the public entry point. A proof called `ppmSpecSat` currently cannot transport a source
factoring/probability claim just because the same text is present in the PPM artifact.

Recommendation: rename the current proposition `PpmQuantumRow` or equivalent immediately.
Define one aggregate PPM certificate with mandatory named fields for each present claim,
including classical outcomes and approximation. An unsupported written clause must fail or
remain an explicit unproved obligation; it must not disappear from the accepted aggregate.

### P05 — Context construction differs across the source and PPM paths

`QParamSpec/QParamMeaning.lean:1410`, `blockCtx`, derives `rbase` from `SpecBlock.qWidth`.
`QParamSpecPPM/Obligation.lean:107`, `ctxOfEnv`, fills only `vars`, leaving `rbase = 0` and
`arrs = []`. `ppmSpecSat` uses this latter context for both the precondition and triple.

In addition, `QParamSpecPPM/SpecParse.lean:229` calls `parseSpecBlock` directly. The source parser
attaches `qWidth` at `QParamSpec/QParamParser.lean:1011`; PPM `blockOf` never does that attachment.
Its parsed record bands therefore lack the same layout metadata even if the context function
were replaced. For a program with declared qubit width `n`, `c[0]` needs the record wire at `n`,
not data wire `0`.

The array mismatch also exists in the source aggregate: `specSat` has an `aenv` used to elaborate
the circuit, but `blockCtx` receives no `aenv` and does not construct `Ctx.arrs`. Some surface
paths deliberately reject array-bearing specs; that is a documented unsupported fragment, not a
repair of the public semantic contract. A theorem over manually supplied contexts may still be
correct; it is not automatically a theorem over `specSat`/`ppmSpecSat`.

Recommendation: use a single `BoundUnit` holding the source unit, symbol table, parameters,
array parameters, layout, and parsed contract. Derive all numerical/spec environments from it.
Make the internal dimension a typed field rather than a shadowable string parameter named `dim`.
Add a small record-bearing and array-bearing regression to the aggregate certificate.

### P06 — Malformed PPM resource expressions pass as missing claims

`QParamSpecPPM/Spec.lean:140`, `declaredAt`, returns `none` for both a missing key and a parse
failure. `specPPMCostOK` at line 151 and `specPPMCostLE` at line 182 turn `none` into `true`.
`resourceKeysPresent` at line 194 checks the raw key instead, so it still reports the malformed
claim as present.

Reproduced via Lean LSP `lean_run_code`, with successful completion:

```lean
import FormalRV.QParamSpecPPM.Spec
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
#eval declaredAt ({ resource? := some [("meas", "(")] } : QppmFile) [] "meas"
-- none
#eval specPPMCostOK ({ resource? := some [("meas", "(")] } : QppmFile) [] 1
-- true
#eval resourceKeysPresent ({ resource? := some [("meas", "(")] } : QppmFile)
-- ["meas"]
```

This is an executable counterexample to the public checker, not a proof that an example artifact
currently exploits it. `#eval` was used because the checker includes partial functions; it is not
being described as a new kernel theorem.

Recommendation: return `Except ResourceDiagnostic (Option Nat)`: `none` only means absent;
malformed present text is an error. Iterate over written keys and reject unknown/duplicate keys.
Run the same validation before generating a presence report.

### P07 — Fuel exhaustion is erased before refusal checking can see it

`Descent/CoherentPPM.lean:1113`, `eventsInAt`, maps fuel zero to `[]`. `eventsIn` uses the constant
`callFuelDefault = 256` at lines 1127–1134. `callRefusals` at line 1147 recursively resolves calls
without receiving that fuel, so it has no way to count events removed by fuel exhaustion.
`QParamSpecPPM/Spec.lean:76`, `lowerAt`, and `refusalsAt` consume these separate computations.

A finite chain of resolving calls deeper than this budget can therefore truncate to fewer/no
events while `callRefusals` sees no missing call. The source comments call the margin protection
against silent truncation, but a large fixed constant does not establish that property. This is
a source-derived finding; no deep-chain executable experiment was needed or run.

Recommendation: return success/failure together from one elaborator. Fuel exhaustion must be a
diagnostic, never the empty program. Prove a checked `Done` result agrees with the semantic
elaborator. Where recursion is structurally terminating, make its measure explicit; where a
budget is retained, prove successful evaluation is stable at all larger budgets.

### P08 — The frame-refusal detector explores branches that execution cannot take

`QParamSpecPPM/Spec.lean:105`, `frameRefusals`, expands gadget calls recursively; its `.ite` arm
adds both branches and its loop arm scans the body without considering an empty range. A
terminating recursive gadget of the ordinary form “if n = 0 then nop else call g(n-1)” still has
its recursive branch explored when `n = 0`. With natural subtraction saturating at zero, the
detector can recurse forever. The source's `callRefusals` does evaluate the condition.

Even without recursion the detector refuses unreachable frames, which can be an intentional
conservative fragment check but is different from the claimed count of losses in a particular
elaboration. Mixing that conservative walk with recursive inlining produces the hang.

Recommendation: remove the independently recursive detector from the acceptance path. Either
perform a finite syntactic fragment check with explicit cycle diagnostics or report unsupported
constructors while performing the actual checked elaboration. Keep “syntactically unsupported”
and “dropped during this run” as separate diagnostic categories.

### P09 — A fixed ancilla offset is not a layout proof

`Descent/CoherentPPM.lean:1121` defines `ancBaseDefault := 64`; `eventsIn` always uses it.
`QParamSpecPPM/Spec.lean:76`, `lowerAt f env dataW`, calls `eventsIn` without conveying `dataW`
or the file's layout to that base. Consequently a data region wider than 64 can overlap the
ground interpretation of `anc[0]`. The comment calling 64 “deliberately large” is incompatible
with an unrestricted parametric language intended for Shor-scale inputs.

Recommendation: require a layout allocation record and injective, disjoint embeddings for data,
ancillas, source records, and measurement records. The same record should feed lowering,
assertion interpretation and resource accounting. Reject a missing layout instead of guessing.

### P10 — Zero defaults and fuel are part of what the current theorem actually means

`QParamSpec/QParamExpr.lean:380` interprets the whole expression language through `Complex`.
At lines 443–464, a missing definition or exhausted call fuel produces `0`. Variable/array/
amplitude lookup also has defaults. Argument binding uses `params.zip vals`, so the evaluator
itself does not distinguish an arity mismatch from a shorter binding plus fallback lookup.

`Audit/RecursiveDefinesAndFuel.lean:147` and line 151 already record the zero-fuel behavior and
a wrong under-fueled recursive value. Its audit explains which recursive corpus definitions
cannot merely be rewritten as a sum or product. This is existing good evidence, not an open
question about whether fuel can matter.

The public `specSat` takes one fixed `fuel : Nat` outside `forall env`; it has no field asserting
that all definitions used by that parameter point finish before that fuel. A theorem can thus
be fully kernel-checked about the truncated evaluator rather than the intended recursive
function. Explicit value lemmas with sufficient symbolic fuel can repair individual rows, but
the aggregate type does not insist they exist.

Recommendation: elaborate declarations to a scoped and typed core before interpreting them.
Resolve names and arities once, preserve primitive-recursion structure or emit termination
obligations, and distinguish undefined/exhausted from numeric zero. As an incremental step add
`EvaluationComplete` and fuel-stability proofs to the aggregate bound-unit contract. Do not
claim all recursion can be banned; the repository's own audit shows why it cannot.

### P11 — The binding interface lets unrelated components type-check together

`QParamSpec/QParamFromProg.lean:48` returns a `SpecBlock` separately from `defenvOf` at line 56.
Its commands declare block and definition table independently. The file itself identifies the
risk of reading one artifact's block against another artifact's functions. The aggregate
`specSat` also receives `b`, `de`, `genv`, `aenv`, and `prog` separately, with no provenance
relation in the type.

PPM's `qppm_spec_def` emits the block and definitions together at
`QParamSpecPPM/SpecParse.lean:289`, which is a useful improvement, but they are still two
independent constants after elaboration. Individual `rfl` pins are helpful regression evidence,
not a substitute for making wrong pairing unrepresentable.

Recommendation: parse once to a `Module` containing declarations and contracts, resolve a
`UnitId` within it, and state verification against that selection. Give a theorem the bound unit
as one parameter. Generate projection lemmas automatically for existing callers during migration.

### P12 — An approximate assertion has no approximate meaning yet

`QParamSpec/QParamAst.lean:218` stores `Assertion.err`. `QParamSpecPPM/SpecParse.lean:229` parses
the PPM `within ||.|| <= ...` suffix into it. `specTriple` does not inspect `err`; neither does
the source aggregate `specSat`. The existing comments explicitly acknowledge this.

Exact equality can imply an error bound only if the bound is nonnegative and the metric is
specified. Ignoring the field also accepts an exact-equality row carrying a negative bound,
although distance is not at most a negative number. For a genuinely approximate compiler,
requiring exact equality is usually unprovable rather than unsound; these two failure modes
must not be conflated.

Recommendation: make exact and approximate contracts explicit constructors sharing a documented
metric. Connect existing telescoping bounds to that metric and prove approximation composes.
Until that exists, an aggregate certificate should reject or explicitly expose a nonempty `err`
field as unsupported. Define error-budget provenance from emitted synthesis, not just a numeral.

### P13 — The evaluation boundary causes proof traffic unrelated to algorithms

`QParamSpec/QParamExpr.lean:66` stores scalar variables as `Complex`; `toI` at line 110 floors
the real part, and `toN` additionally truncates negative values. Circuit expressions use natural
numbers. At `SProp'.holds` (line 487), comparisons compare these floors, whereas expression
`iteCmp` uses `cmpHolds` over actual complex equality or real-part order (line 467).

This may be coherent on a proved integer-valued fragment, but the AST does not encode that
fragment. Proofs therefore carry conversion, environment agreement and freshness facts through
long files: `QParamCtxCongr`, `DefEnvCongr`, `RenameCongr`, `BlockFieldCongr`, and a 4,000+ line
`Basis/Rail.lean`. These are evidence that syntax/evaluation bookkeeping has escaped the front
end and become work for every semantic proof.

Recommendation: retain the surface language if desired, but elaborate to typed expressions for
indices, integers, real probabilities/error bounds, complex amplitudes, and predicates. Interpret
the common index fragment once, with a commuting theorem for circuit and spec expressions.
Resolve scoped variable IDs rather than repeatedly proving facts about string shadowing. Move
environment and free-variable analysis into a small shared syntax library.

### P14 — Generic proof APIs depend on concrete applications

Confirmed imports:

- `QParamSpec/QParamCompose.lean:54` imports `FormalRV.Examples.Grover.GadgetSpec`.
- `QParamSpec/Basis/Rail.lean:29` imports `Arithmetic.Correctness`, Babbush lookup arithmetic,
  `Examples.DJ.GadgetSpec`, and the example module `QParam.Ex1_ParallelH`.
- `QParamSpec/QParamCtxCongr.lean:34` directs callers to a generic complementary congruence
  theorem under `Examples.Lookup.ArbCtx`.

The reason given is sensible locally: reusing an existing lemma avoids re-proving it. The net
effect is the wrong dependency direction and an ever-larger common import closure. An agent
working on a small spec rule must inspect unrelated examples to find its canonical lemmas.

Recommendation: promote each generic lemma once to the lowest semantic/syntax layer that its
statement actually uses. Keep a deprecation alias at the old location. Enforce an import rule:
`Language`, `Semantics`, `Logic`, `Compiler` cannot import `Examples` or paper-specific modules.
Arithmetic modules should consume the proof library, not own its universal rules.

### P15 — API aliases and comments inflate the apparent number of rules

`QParamSpec/HoareChain.lean` is already a useful sequence/consequence/loop/frame entry point.
It should be reused; a new “missing generic Hoare rules” project would duplicate effort.
However it presents parallel `hoareSeq_*`, `hoareLoop_*`, etc. names and extra theorem-equality
pins, while retaining original names and historical derivations. Examples include
`cellStep_seq_is_hoareSeq_cells` at line 324 and `seqBlind_is_hoareSeq_rows` at line 364.
The file also derives `CellStep.ofFrame` through yet another path at line 149 after
`CallFrameTwoWindow` had already derived it through `ofMeet`.

These equalities are kernel-checked, but equality of proofs of the same proposition is cheap in
Lean because of proof irrelevance. Such a pin confirms compatible proposition types; it does not
show a shared implementation, enforce proof provenance, or establish semantic coverage.

Separately, `QParamSpec/SpecTripleConseq.lean:43` advertises `SpecTriple.seqConseq`, but the file
contains no declaration of that name; it defines `postHolds`, `runPost`,
`specTriple_eq_runPost`, and `SpecTriple.weakenPost` only. This is a concrete false API promise
that can send another agent searching or reimplementing.

Recommendation: choose one public name per rule and use module re-exports without parallel
theorem families. Put compatibility aliases in one explicit `Compat` module. Keep a small set of
integration examples showing real composition; do not use a theorem-per-alias as the main
discoverability mechanism. Generate an API inventory from actual declarations.

### P16 — Existential nonvacuity is useful but substantially weaker than coverage

`QParamSpecPPM/Obligation.lean:167`, `ppmSpecSat_nonvacuous`, is only
`exists dim env, b.pre ...`. It does not require positive/normalized input, satisfiable writer
cells, successful lowering at the intended parameter family, or even a nonempty binder domain.
With `forall x < 0`, `underBinders` makes both pre and triple vacuous.

`QParamSpec/QParamCompose.lean:69`, `SpecCost`, has only successful cost computation and matching
resource expressions; it has no `requires` assumption. Consequently a theorem named
“column_is_satisfiable” concluding only `SpecCost` does not certify an admissible point. The
companion examples/headline review identifies current instances.

Recommendation: give evidence precise names and types: `PreconditionWitness`,
`PositiveInputWitness`, `CostAtAdmissiblePoint`, `ParametricVerification`. A selected toy witness
is a valuable regression check, but it does not establish intended-scale applicability. For each
parametric headline, prove an explicit admissible family containing the advertised range.

### P17 — “Denote” is overloaded between physical semantics and a blind projection

`QParamPPM/Denote.lean:132`, `QParamPPMAST.denote`, is a bit-state interpreter. Its `.rot`,
`.ppmRot`, `.prepMagic` and unresolved `.call` arms return the input state (lines 145–178).
`basisDefinedN` at line 205 identifies a restricted fragment, and the module header correctly
warns that agreement of blind interpretations is not faithfulness.

That warning is important but not a good public API. A natural-looking `denote` theorem can be
read as quantum compiler correctness even though both sides erase phase/superposition behavior.
Keep this tool if it is useful for classical basis debugging, but name it `simulateBasisBits`
and accept a certified fragment when a faithfulness claim is intended. Reserve `denote` at the
top level for the full semantic object or qualify it with the projection's name.

### P18 — Resource validation policies are duplicated and inconsistent

PPM, QEC and System each implement their own key-list parsing/presence/default policy.
`QParamSpecQEC/Spec.lean:102` uses `filterMap` and `toNat?`, silently discarding malformed values
and malformed pairs; `specQECCostOK` at line 130 treats a missing key as true. PPM instead stores
raw text but loses parse failures at evaluation time (P06). Both check fixed known-key lists
instead of validating every written claim. The source aggregate takes a different approach:
`resourceIsFullyMeant` explicitly rejects unimplemented resource keys.

Recommendation: share a validated resource-claim schema with typed keys, units, relation
(`exact` versus `upperBound`), and syntax diagnostics. Keep layer-specific counters, but require
every present claim to be discharged by the aggregate. A valid upper bound does not generally
need to be attained to be meaningful; tightness is a separate optimization/quality theorem.
The PPM comments currently conflate these two obligations.

### P19 — Documentation and naming retain too much incident history

Examples:

- `QParamMeaning.lean:1` says “this file proves nothing” although it now contains many theorems.
- It refers to removed names such as `SpecBlock.sat`/`specTripleStabilises` and old paths such as
  `FormalRV/QParamSpec/DJ.lean`.
- `QParamAst.lean:303` describes the old full-density ket arm as current, although the current
  implementation uses `satisfiesKetStab`.
- `QParamCompose` is described as the resource calculus but also contains semantic sequence
  rules, binder eliminators, general matrix facts, and framing helpers.
- `Basis/Rail.lean` holds bit arithmetic, expression evaluation, cost sums, parsing bridges,
  loop folds, physical channel lemmas, phase-band facts and algorithm-specific arithmetic.
- Namespaces such as `FormalRV.QParamSpec.QParamSpec.Meaning` repeat the domain name; helper
  homes and facade modules disagree about the natural place to search.

The dated explanations are valuable audit history, but they compete with the current definition
and repeatedly tell a reader that a now-fixed issue is open. Move incident narratives to an
append-only design/audit log. Put only current semantics, preconditions, limitations and a short
example next to the declaration. Replace all-caps certainty and repeated star/warning markers
with explicit status fields in the claim ledger.

### P20 — All three refusal counters miss an erased symbolic rotation

`Descent/CoherentPPM.lean:1103` maps `.ppmRot` to no events, because no concrete synthesis has
been supplied. `callRefusals` at line 1181 returns zero for it; `frameRefusals`'s catch-all at
`QParamSpecPPM/Spec.lean:125` also returns zero. The ground checker therefore accepts zero
resources for an instruction that explicitly carries a nonzero synthesis resource.

Reproduced through Lean LSP with successful completion:

```lean
import FormalRV.QParamSpecPPM.Spec
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
private def unsupportedRotation : QppmFile :=
  { prog := .ppmRot false [⟨.lit 0, .z, .q⟩] (.lit 6) (.lit 9)
      (.lit 0) (.lit 1) (.lit 0) (.lit 3),
    resource? := some [("meas", "0"), ("magicT", "0"), ("stmts", "0")] }
#eval (lowerAt unsupportedRotation [] 1).length -- 0
#eval refusalsAt unsupportedRotation []        -- 0
#eval specPPMCostOK unsupportedRotation [] 1   -- true
```

`prepMagic` also emits no event; its comments say to pair ground counting with a parametric
supply count. The public ground checker does not package that condition. This reinforces the
need for one checked elaboration/cost certificate rather than adding a fourth loss detector.
Treat an unsynthesized rotation as an explicit unsupported obligation, or carry a synthesis
certificate/cost in the target semantics. Erasing it is neither.

## What should be retained

This review is not an argument to discard the mathematical development. Several pieces already
express the right abstractions and should become the new core's implementations:

- `CellStep` and `MxStep` already provide universal composition over state predicates.
- `HoareChain` already contains reusable sequence, consequence, loop and frame rules.
- `BaseCom.c_equiv` is the correct extensional relation for equal channels; the PPM obligation
  already has a transport lemma using it instead of syntactic command equality.
- `CleanLowering.lean` correctly makes fresh-wire assumptions explicit and composes them.
- `LoweringComposition.lean` correctly exposes junk commutation/additivity conditions instead
  of assuming that arbitrary ancilla effects commute.
- `Descent/METHOD.md` correctly recommends compositional compiler proofs, source anchors,
  and success-implies-correctness statements for partial compilation.
- `LoweringDomain.lean:1044`, `cost_is_total_on_lowerable`, already proves that successful
  source lowering implies cost availability. Therefore the implication-shaped cost conjunct
  in source `specSat` is awkward but is **not a demonstrated current cost-refusal loophole**.
  Package the cost witness using this theorem instead of reporting that old bug as still open.
- The repository has excellent negative controls for several old mistakes. Preserve these in a
  focused regression suite and link them from short current documentation.

## A smaller target architecture

One possible organization, with names illustrative rather than a requested bulk rename:

```text
Language/
  Surface/              text parsing, source spans, syntax errors
  Core/                 scoped typed expressions, parametric commands, resolved units
  Elaboration/          checked name/arity/layout/fragment elaboration
Semantics/
  Quantum/              density/channel semantics, locality, CPTP, partial trace
  Classical/            record values and events
  Resource/             typed cost algebra, exact/bound relations
Logic/
  Assertion/            predicates, preparation, exact/approximate observation
  Hoare/                one universal triple; seq/conseq/frame/loop
  Contract/             one bound-unit aggregate and compiler refinement certificate
Compiler/
  CircToPPM/            local leaf certificates + structural composition
  PPMToQEC/
  QECToSystem/
Library/                reusable arithmetic/quantum gadgets and their contracts
Examples/               source artifacts + short instantiation/assembly files
Audit/                  negative controls and generated coverage/trust reports
Compat/                 temporary old names with removal plan
```

The important change is the dependency order, not the directory spelling. No core file should
need an example to prove a universal fold/context/frame lemma.

A generic compiler certificate should bind the actual source and target units and contain:

1. Successful elaboration with resolved names, correct arity, sufficient fuel/termination and
   the shared parameter/layout context.
2. Physical well-formedness and source/target wire embeddings.
3. Semantic refinement on the advertised input predicate, with equality or a named error metric.
4. Resource refinement from the actual source/target computation with typed units.
5. Output-event/record correspondence, including the observation map after discarding scratch.

Use a typed linear/channel object for scratch effects and locality instead of independently
passing `J : DensityMat -> DensityMat`, additivity, commutation, support and physicality wherever
possible. The current junk lemmas can supply its constructors. An observation-level refinement
`observeTarget (eval target (embed input)) = eval source input` is often the desired statement;
prove its sequence rule under explicit locality/freshness, rather than forcing whole-state
equality with unspecified scratch.

## Feasible migration with proof obligations

### 1. Close the acceptance holes before reorganizing directories

Add strict malformed/unknown/duplicate resource validation, fail on fuel exhaustion, and stop
using a fixed ancilla base in an unconstrained parametric interface. Add aggregate checks that
expose unsupported `err`/classical/outcomes fields. These changes should have small negative
regressions and do not require porting arithmetic proofs.

Proof/check obligations: rejected input must not become a success by dropping fields; successful
checked elaboration must equal the existing elaboration on its declared supported fragment.

### 2. Introduce `BoundUnit` and one context constructor

Bundle program, parsed clauses, definitions, parameter/array bindings and layout. Keep generated
projection constants so existing proofs remain usable. Make source and PPM context agreement a
theorem over this object, including record bases and array values.

Proof obligations: parser projections recover the original constants; expression interpretation
commutes with parameter binding; layout embedding is injective, disjoint and in bounds.

### 3. Establish the new Hoare core and adapt old rows

Define universal state-predicate semantics independently of parsed syntax. Re-export the useful
`CellStep`/`MxStep` rules as instances. Give prepared-input rows a clearly named adapter. Use
explicit semantic implication at the assertion boundary instead of parsed-field equality.

Proof obligations: universal triple implies the old prepared row under its valid-input theorem;
old rows lift to a universal triple only under explicit locality/coherence hypotheses. Prove
sequence/consequence/loop once; prove the frame rule with an actual disjoint channel embedding.

### 4. Repair the parsed binder/guard semantics explicitly

Interpret the block once under `forall bound context, requires -> all present columns`.
Compare old and new meanings per module. Do not hide a statement change behind a “refactor”.

Proof obligations: block-level equivalence for intended unaffected cases; explicit corrected
contracts for cases using the implication-antecedent convention; nonempty admissible families
for headline programs. Test logical equivalence of rewritten preconditions.

### 5. Package the PPM compiler proof around local certificates

Start with one small basis gadget, one quarter-rotation gadget with fresh ancilla/record state,
one bounded loop, then a small composite such as the primer/DJ. Derive quantum, record and
resource results from the same compiled target object. Keep detailed matrix calculations in the
leaf modules; composite files should apply rules and solve layout/arithmetic conditions.

Proof obligations: leaf physicality, clean-wire pre/post, local semantic/error relation,
source-anchored cost relation, and one structural compiler theorem covering sequence/loop/call.

### 6. Extract generic lemmas and retire compatibility deliberately

Move general lemmas out of DJ/Grover/Lookup/Arithmetic examples, retaining aliases temporarily.
Split `Basis/Rail`, `QParamCompose`, and semantic-definition files by responsibility. Generate an
API index and a check that core imports do not reach examples. Remove old families only when
all consumers use the new facade and the aggregate certificate remains checked.

Measure success by shorter representative proof files, fewer explicit context/fuel/layout
arguments, smaller core import closure, and a human-readable theorem that names the actual
artifact and all its obligations. Raw theorem counts and more anti-vacuity aliases are not good
measures of progress.

## Review limits

The malformed PPM-resource and erased-rotation examples were evaluated by Lean successfully
using the available compiled imports; their relevant implementation arms were also inspected in
the current source. These `#eval` results are executable checks, not newly added kernel theorems
or a fresh rebuild of the imported closure. Other findings above are based on current definitions,
import edges, and existing checked theorem source. This subreview
did not run a full build, did not measure proof performance, and did not certify every current
example or every historical status claim. The parent review and companion reports cover build
integration, the OCaml compiler, and the headline Shor/resource claims.
