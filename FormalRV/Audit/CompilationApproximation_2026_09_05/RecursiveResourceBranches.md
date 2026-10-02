# Nested resource functions, parameter branches, and saved-program scoping

This checkpoint extends the existing compiler certificates and proves additional actual
saved resource rows. It does **not** establish all Examples or complete Shor specifications.
Original `.prog` and `.qppm` files are unchanged.

## Resource proofs through nested calls

`ResourceFunctionComposition.lean` extends the previous one-call bridge. The caller checks
the first matching definitions and the actual argument binding, then consumes a proved
callee-body result. Bodies can contain further applications of the same rule. `StableValue`
states correctness at every fuel above a minimum; sequences use the maximum child depth,
function applications add one, and loop iterations do not consume function fuel.

This reuses the existing evaluator, index translation, prefix-sum emitter, and resolved-body
resource theorem. It introduces no target-channel or numerical correctness oracle. Argument
arity is explicit. Natural subtraction and loop-prefix bindings keep their existing meaning.
The fuel-zero theorem records the evaluator's zero result and does not admit nonzero work.

The concrete clients use the actual declarations and bodies in
`Audit/GidneyEkera2021/GE2021.qppm`:

| Gadget hierarchy | Saved function evaluation | Actual scoped reservation |
| --- | --- | --- |
| `cxCascade` | One function level | `6*n` measurements, `8*n` frames, zero T |
| `accYSwapG` calling three cascades | Every fuel at least two | `18*bits` measurements, `24*bits` frames, zero T |
| `cuccaroMAJ` / `cuccaroUMA` | Leaf functions | Each invocation: 50 measurements, 50 frames, 7 T |
| `relocMajChain` / `relocUmaChainRev` calling those leaves | Two function levels | Each chain: `100*n` measurements, `100*n` frames, `14*n` T |
| `relocAdder` calling the two chains | Every fuel at least three | `200*n` measurements, `200*n` frames, `28*n` T |

`EkeraCallHierarchy.lean` and `EkeraAdderHierarchy.lean` prove these results parametrically
and connect the parent applications to the actual scoper output. The adder reservation
includes both parameter branches. A reservation is an upper bound on execution cost;
it need not equal the cost of the selected branch.

This is composition through an **acyclic nested call hierarchy**. It does not yet establish
the decreasing-parameter, self-recursive QROM hierarchy.

## Actual saved resource rows

`NamedPhysicalResources.lean` supplies one reusable nine-field column theorem.
`EkeraHierarchyRows.lean` uses it for the actual saved `accYSwapG` and `relocAdder` rows,
including exact pins to the saved file, definitions, selected body, and written expressions.
The actual allocator widths are proved:

| Gadget | Ancilla reservation | Record reservation |
| --- | --- | --- |
| `accYSwapG` | `9*bits` | `27*bits` |
| `relocAdder` | `100*n` | `300*n` |

These row theorems explicitly require the named layout parameters to equal the actual
reservations and chosen data-end expression. The row alone neither proves those bindings
nor proves that data addresses fit or that the total embedding fits a physical capacity.
The reported zero synthesis value concerns the resolved resource-count functions; it is
not a proof that earlier synthesis introduced zero approximation error.

`PauliLegacyRows.lean` proves the actual whole-program resource columns for
`Pauli.qppm`, `PauliSeq.qppm`, `PauliLoop.qppm`, and `PauliCond.qppm`.
The exact rows are checked against every execution. The conditional row is an upper bound
against the actual reservation. This reuses the strict legacy reader without inventing
missing physical-resource fields. These are resource results, not four new quantum proofs.

## Parameter branches containing retained classical controls

`GuardedProgramBranches.lean` provides guarded capsule and packet composition for parameter
branches. It selects the branch's guard set and approximation/amplification bounds, while
enlarging the clean-resource reservation to cover both branches. The existing allocator's
restoration of the incoming classical map is retained.

`GuardedBranchDraft.lean` encapsulates that rule. `GuardedProductionFrontend.lean` now
constructs it from source and saved target syntax, requiring the same parameter predicate.
The children still prove their own local lowering and frame obligations. No target semantic
equation is supplied by the program client.

`GuardedBranchRegression.lean` checks generated branches with different retained classical
controls and different nonzero Rz truncation errors. Both parameter choices satisfy the
generated conditions, and the actual compiler theorem carries the selected positive error
through to `ApproxLowersUpToJunkOn`. The existing transport of source approximation,
`compilerError + continuity * sourceError`, remains unchanged. A full saved specification
must still prove its written error budget covers that transported bound.

## Whole-program scoping and the recursive blocker

`ProbeSavedScoping.lean` is a read-only runtime diagnostic, not a Lean certificate. It uses
the actual parser, truncation resolver, and scoper, then traces the first refusal using the
actual allocator for each successful prefix. The tested results are:

| Actual saved program | Fuel 64 / 128 | Fuel 512 |
| --- | --- | --- |
| `Examples/Shor/Shor.qppm` | Refused | Accepted |
| `Audit/Gidney2025/Gidney2025.qppm` | Refused | Accepted |
| `Examples/Lookup/Lookup.qppm` | Refused | Refused in recursive `unaryQROMSegCoh` |
| `Audit/GidneyEkera2021/GE2021.qppm` | Refused | Refused in recursive `unaryQROMSegCoh` |
| `Audit/CainXu2026/CainXu2026.qppm` | Refused | Refused in recursive `unaryQROMSegCoh` |

The first two successful results currently remain runtime diagnostics. Two attempts to
turn them directly into kernel-checked witnesses exceeded the 8 GB Lean memory limit,
including an attempt with noncomputable witness declarations. The attempted code is retained
as `WholeProgramScoping.attempt.txt`, outside the Lean aggregate; it is **not a certificate**.
Further work should encapsulate intermediate gadget scoping results instead of reducing
the complete call-expanded tree in one proof. No claim is made here that the complete
quantum channel, truncation budget, record interpretation, capacity, or specification is
proved for either saved program.

The current `ScopedCalls.inlineAt` scopes both arms of a parameter branch before an
environment is evaluated. Consequently it can repeatedly expand a recursive arm even when
the base-case parameter would select the other arm. `RecursiveScopingRegression.lean`
proves an isolated counterexample: its selected arm is `nop`, but its unreachable recursive
arm causes refusal at **every finite fuel**. The all-fuel theorem is about that explicit
small AST; it is not an all-fuel theorem for the three saved files in the runtime table.

This exposes a completeness limitation of the current verification path. It does not
invalidate soundness theorems whose successful-compilation premises have been discharged.
Supporting the saved recursive hierarchy requires a parametric call rule with a proved
decreasing measure, private resource offsets, and a matching execution/resource semantics.
Silently dropping an arm, unrolling a fixed witness, or assuming target correctness would
not close the required universal specification.

## Remaining work and validation

Whole-program channel/specification proofs for vanilla Shor and Gidney still need complete
producer/prepass and synthesis support. Lookup, Gidney/Ekera, and Cain/Xu additionally need
the recursive-call interpretation above. Full-corpus saved-row instantiation, capacity and
access/SSA assembly, classical assertions/outcomes, and reviewed approximation budgets
remain unfinished. The existing measured-conditional definite-assignment restriction is
unchanged: skipped writes cannot justify a later read.

**Validated at 2026-09-09 06:33:55 UTC:** all 9,191 aggregate jobs passed; all 66 guarded
exports were accepted with standard axioms only (60 new declarations and six existing
frontend exports). All 984 target inputs matched both the checkout and private snapshot.
There were no missing/rejected exports, unresolved paths, unrecorded target inputs, or
private/target mismatches. The focused build passed 4,046 jobs.

The broader 2,398-input inventory records five concurrent main-checkout changes outside the
target: `FormalRV.lean`, `Audit/Hoare.lean`, and Cain/Xu's `HoareModExpDischarge.lean`,
`HoareSemanticChain.lean`, and `HoareSemanticDischarge.lean`. These are retained in the report;
the broader freshness command exits 1, while the target validator exits 0.

The aggregate imports all new proof modules. Validation uses the existing source snapshot,
kernel axiom guards, and target-dependency freshness check. Machine-readable evidence is in
`RecursiveResourceBranches.validation.json`; the prior 9,181-job checkpoint is preserved as
`ReusableCompilation.before-recursive-resource-branches.*`.

The validation helper now resolves each `#verify_clean` in its actual namespace, including
sibling namespaces and intervening sections. The former first-namespace assumption would
misidentify the new guarded packet export. Six Python tests cover this lookup and the
existing external-input snapshot invalidation. Runtime diagnostic inputs are separately
hashed in `ProbeSavedScoping.inputs.json`; these hashes do not promote runtime results to
kernel certificates.
