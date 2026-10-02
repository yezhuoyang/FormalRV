# Progress and next-session prompt

This handoff records the last successful verification at 2026-09-11 02:17 UTC.
The summarization turn could not rerun shell checks because process creation failed
with `helper_unknown_error: apply deny-read ACLs`. Recheck current files before work.

## Copy this prompt into the next session

Continue the existing formalization of the compiler from QParam `.prog` to
QParamPPM `.qppm` in `C:/Users/yezhu/Documents/FormalRV`.

My intended result is reusable, nearly mechanical proof of compiled program specs:
assume the semantic specs in the input `.prog` are proved, combine them with the
general compiler correctness theory and local gadget certificates, and derive the
actual saved `.qppm` spec. Do not reprove each quantum algorithm from scratch.

Preserve these design requirements:

- Preserve symbolic parameters, loops, and gadget-call structure; lower local gadgets.
- Include approximation in both specification and proof. A conservative bound is fine.
  Never derive an exact target spec from an approximate source by dropping its error.
- Software frame updates are applied at the end of each local gadget. Keep this
  responsibility local in the certificates.
- Only data qubits are fixed and reusable. VM-provided resources have local zero-origin
  indices and SSA discipline. Explicitly verify fresh allocation, read-before-write,
  capacity, and parameter/index arithmetic.
- All generated proof obligations must remain human-reviewable in QParamSpecPPM in the
  same `.qppm` file. Written `verify` markers alone are not proofs.
- Reuse existing infrastructure first. No `sorry`, custom axioms, `native_decide`,
  assumed target semantics, or weakened statements to manufacture coverage.

### Read first

Audit directory: `FormalRV/Audit/CompilationApproximation_2026_09_05/`.

1. `PROGRESS.md` — latest milestone and earlier history.
2. `LookupCompleteProgram.md` — exact scope, allocation formulas, approximation bounds.
3. `LookupSpecification.lean`, `LookupApproximateSpecification.lean`, and
   `LookupSpecificationInputs.lean` — new complete Lookup endpoints.
4. `FormalRV/QParamSpecPPM/SpecificationCompletion.lean` — new reusable adapter.
5. `LookupCompleteProgram.lean` — cumulative verification target.

Read the installed Lean skill before editing Lean. Last known path:
`C:/Users/yezhu/.codex/plugins/cache/lean4-skills/lean4/4.8.7/skills/lean4/SKILL.md`.
Search for applicable AGENTS.md instructions. No subagents unless explicitly authorized
by the user or applicable instructions. The checkout is heavily dirty/untracked and
other sessions work in it; preserve unrelated changes and processes.

### What is completed

There are **four canonical Example whole-program spec endpoints**, conditional on
the proved source spec and explicit admission conditions:

1. DJ: `FormalRV.Examples.DJ.CompilationChecks.verified` and `.Verified.sound`.
2. Grover: analogous endpoints in `FormalRV.Examples.Grover.CompilationChecks`.
3. PauliCall: `PauliCallSpecification.verified_program`.
4. Lookup: `LookupSpecification.verified_program` and `.family`, for
   `Examples/Lookup/Lookup.qppm`.

This counts whole `spec program` endpoints, not every gadget row or every file in
those directories. Whole-program coverage of the three Shor audit targets is **zero**.
DJ/Grover use dedicated certificate assembly. PauliCall uses the newer general
producer. Lookup assembles the existing all-depth recursive compiler infrastructure.
Do not claim a universal automatic certificate producer already covers all four.

The last milestone added one complete Example program: Lookup. It reuses the original
parsed source theorem and joins the saved full assertion/outcome columns, retained
operation bounds, zero synthesis error, and SSA/read-before-write/capacity admission
for the same actual target execution. It constructs an original source execution,
so the source premise is not vacuous because source execution is absent.

The general Lookup endpoint accepts arbitrary closed parameter expressions and
explicit geometry. Its family endpoint supplies a layout for all depths and widths.
The input helper proves agreement of every parameter and supplied table entry, and
the parsed source precondition for positive depth/width with `T[k] < 2^W`.

The semantic target is capture-avoiding instantiation of the saved root, followed by
closed recursive scoping and fresh allocation. It is NOT a proved denotation of the
raw symbolic root under an interpreter that requires closed recursion tests. The
source execution is related back to the original unspecialized parsed `.prog`.

`SpecificationCompletion` completes specs with no separate classical-register
conjunct and `outcomes none`. It reuses the same comparison state and error bound.
PauliCall now also uses it; existing theorem signatures were preserved.

Canonical Lookup is exact. `LookupApproximateSpecification.verified_program` uses
one fixed source/target pair for arbitrary inherited source-error expressions:

```
sites = 3*W*2^d + 39*(2^d-1)
slots = 3*sites
epsilon_target = 576^sites * 2^(1+slots) * epsilon_source
```

Its `saved_program` also completes the existing audit `LookupExplicitError.qppm`,
whose inherited allowance is 1/8. That audit artifact is not another Example count.
This bound is conservative and can be large; do not describe it as tight.

### Verification evidence

`LookupCompleteProgramEvidence/` contains the final manifest, build log, exit code,
source check, and `LookupCompleteProgram.validation.json`:

- Combined build passed 9,311 jobs.
- All 727 tracked declarations accepted, including 16 newly added declarations.
- No missing/rejected exports or unrecorded target inputs.
- All 1,096 inputs matched: 1,065 Lean modules and 42 stamped source readers.
- 21 audit tests passed.
- Final source check: 2026-09-11 02:16:58 UTC; validation: 02:17:04 UTC.

The initial successful build detected concurrent edits to
`Audit/Gidney2025/Gidney2025.prog`. Its snapshot and affected dependencies were
refreshed and rebuilt; final hashes all matched. Initial evidence is preserved
separately. No CLI build remained active when the milestone finished.

### Remaining work and next priority

Increase complete whole-program coverage through reuse. Inspect the remaining corpus
and select a concrete next endpoint, rather than adding unrelated gadget wrappers or
counting theorem exports as programs. `Examples/Lookup/LookupLegacy.qppm` is a candidate
for immediate reuse but has NOT received this new semantic endpoint. Verify its
actual source/target differences before treating it as covered.

The ultimate targets remain `Audit/CainXu2026`, `Audit/Gidney2025`, and
`Audit/GidneyEkera2021`. Earlier Gidney retained readout work includes
`GidneyReadoutCallData`, `GidneyReadoutCalls`, `GidneyReadoutCursor`,
`GidneyReadoutCallTransport`, and `GidneyReadoutCallBudgets`; these are components,
not whole Shor proofs. Remaining issues include automatic enclosing-call certificate
construction, inherited-error ceilings, and corpus-wide printed SSA/capacity/resource
obligations. The legacy Lookup operation-count row still does not itself declare
all physical capacities; the theorem carries explicit VM admission separately.

### Build workflow and pitfalls

Previously used isolated warm workspace:
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.
Lake: `C:/Users/yezhu/.elan/toolchains/leanprover--lean4---v4.29.1/bin/lake.exe`.
Python: `C:/Python314/python.exe -X utf8`. Set `LEAN_NUM_THREADS=2`.

Current permissions may allow writes only inside the project. Inspect permission
settings before using the external warm workspace; use authorized tooling or an
isolated workspace under an allowed root. Do not bypass sandbox restrictions.

Use one CLI build at a time per workspace. Never snapshot/copy into a workspace
while its build is running. Do not interrupt unrelated main-workspace builds/LSPs.
Use focused builds for new modules, then a cumulative aggregate with
`snapshot_reusable.py`, including literal `.prog/.qppm` inputs. Seed a new evidence
directory from the latest manifest and an empty `ComplicatedPrograms.sources.json`
containing `{"files":{}}`. Reuse the script's reader stamps to invalidate reflected
artifacts only when their input hashes change. After building, run:

```
python -X utf8 snapshot_reusable.py --verify --evidence-dir NEW_EVIDENCE
python -X utf8 validate_checked_calls.py --milestone lookup-complete-program --evidence-dir NEW_EVIDENCE
python -X utf8 -m unittest discover -s . -p 'test_*.py'
```

Paths above are relative to the audit directory; see the scripts for snapshot/target
arguments. Add a new validator milestone when adding new public checked endpoints.
Inspect every validation result, including concurrent changes, before reporting success.

Avoid huge definitional reductions of entire interpreters: rewrite proved scoping
equations, then use allocation/denotation pins. `Option.bind_eq_bind` and
`Option.bind_some` are both sometimes needed. Local reducibility control helps avoid
expanding generated certificates. The simp combination `eval_index` plus unfolding
`value` can loop; `simp [-eval_index, ...]` avoids it. Avoid broad cast normalization
under complex `toI`; use explicit cast lemmas. `segment` is ambiguous unless qualified
as `LookupCallerData.segment`. Keep Lean lines within 100 characters.

Work autonomously, report concrete scope and evidence, and leave a precise handoff
without inflating whole-program coverage.
