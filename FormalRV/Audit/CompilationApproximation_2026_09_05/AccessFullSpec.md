# Definite assignment, capacity, and full assertion transport

This checkpoint extends the reusable proofs; it does not claim full Examples or whole-Shor
semantic coverage. No original `.prog` or `.qppm` is rewritten.

## Actual accesses, including skipped paths

`QParamSpecPPM/AccessSummary.lean` extracts handle reads and creations from the actual resolved
PPM AST. Handles keep their ancilla, internal-outcome (`m`), or source-record (`c`) namespace.
The compositional summary removes a suffix requirement only when the prefix definitely
creates that handle. A measured conditional contributes requirements but no guaranteed
creations to the following code. Parameter branches use the actual valuation; loops use
their actual binder values, including descending order and shadowing.

`analyze_sound` proves the summary covers every selection of measured branches. `safe_iff`
connects the summary to the prefix property: every actual read follows a creation on that
same execution path. `Verified.read_before_write` starts with an empty handle environment.
Repeated reads are permitted; creation uniqueness is supplied separately by the SSA theorem.
Unresolved calls, synthesis instructions, and dynamic record-dependent index/branch
expressions are rejected. The last check catches both `recBand` and direct reads of `#regs`;
the record supplier's default zero is not treated as a verified outcome.

`AccessCapacity.trace_creations` proves each execution's creations are a **sublist** of the
existing reserved SSA writes, preserving multiplicity and order. `Admitted.execution`
combines unique zero-origin reservations, definite assignment, and explicit namespace
capacities. It proves unique executed creations and bounds **every read and creation**.
`AdmittedAt` also supports a gadget placed in explicit caller windows; it still assumes no
preexisting handles. It does not silently reinterpret a nonzero origin as a zero-origin
whole-program certificate.

## Saved Cain/Xu readout and real layout

`ReadBeforeWrite.lean` checks the literal saved `cxExpMeasure` gadget and the actual scoped
output of the existing semantic producer. Both assignment proofs are parametric. For
`N=numMults*wExp`, the zero-origin namespace capacities are `3*N` ancillas, `6*N` internal
outcomes, and `N` source records. The placed-gadget theorem includes its explicit `cb`.

The established semantic instance (`wExp=1`, `numMults=2`, `expWire=0`, `recBase=2`, `cb=4`)
also satisfies placed namespace admission. Its generated physical column evaluates to
`6 + 12*N + 1`, including the private preparation-reset records and the parity wire.
`SavedCapacity.Stage.capacity_admission` connects the emitted expression, declared capacity,
and the actual interpreter's three bases through the existing `ResourceColumn.Layout`.
The regression admits the 31-wire, two-trip instance and rejects three trips at capacity 31.

Other regressions reject a missing guard, confusing `c[0]` with `m[0]`, reading a conditionally
created outcome outside that condition, changing an ascending dependency to descending
order, a one-slot shortage, and implicit dynamic-record reads. A repeated-read case passes.

These access traces account for printed VM handles. The physical interpreter's preparation
reset records are already charged by `ToCirc.mWidth`; they are not confused with the printed
`m` namespace. Quantum support, placement, and local compiler admission are still required
from the semantic producer. A numeric count alone is never a quantum execution certificate.

## Quantum and classical clauses with inherited approximation

`ResolvedFullSpec.lean` uses the existing quantum assertion and classical `cregHolds` meanings
at **one common comparison state**. It retains the definition-aware error guard and the
existing transformation `compilerError + continuity * sourceError`.

There was a real proof-interface issue: classical equations use left support `P*σ=σ`, whereas
the capsule's locality theorem controls `P*σ*Pᴴ`. `DensityMat` is a matrix type and does not
itself assert Hermiticity. The new source comparison certificate therefore records the right
support `σ*Pᴴ=σ` too. `of_exact_source` derives it mechanically from the two existing exact
source columns and `c_eval_conjTranspose`. For an approximate source, the common witness and
both supports must be supplied by its proved full source specification. Two independent
approximate witnesses do not establish the full assertion.

`GuardedFullSpec.classical_preserved` derives both supports from the capsule's existing
locality theorem and band-projector idempotence. Its only new address obligation is that
the classical bands lie below the retained-data boundary. They may overlap retained guards:
their computational-basis projectors commute there. The proof does not assume a whole-target
classical equation or strengthen the existing capsule structure with an unproved field.

`compiled_source` and `reviewed_prog_source` reuse the actual guarded producer, saved
synthesis/scoping stage, original `.prog` source proof, and independently reviewed target row.
The latter preserves the whole source postcondition, including its inherited error.
`joint_witness` exposes the existing quantum and classical meanings at that same target
comparison state. The regression uses a nonempty classical clause and retains
`1/64 + 2*(1/32) = 5/64`; replacing this with the compiler-only `1/64` is rejected.

Here “full assertion” means the quantum and classical parts of `ensures`. The existing
outcome-probability transport remains a separate column. Whole-file certification must assemble
it with this assertion proof and the resource/access certificates for the same saved stage.

## Validation

Validated at **2026-09-09 03:29:46 UTC**: all **9,173 aggregate jobs** passed, and all **55 new
exports** were accepted with standard axioms only. All **960 actual target inputs** matched
both the checkout and private snapshot. There were no missing/rejected exports, unrecorded
target inputs, unresolved paths, or private/target input mismatches.

The broader **2,327-input** inventory records one concurrent checkout change outside this
target's dependency closure: `FormalRV/Examples/CompilerExport/GuardedLoopScope.lean`.
Consequently the whole-inventory freshness command reports a mismatch, while the target
validator passes. The mismatch remains in both reports; it was not removed or waived.

See `AccessFullSpec.validation.json`, `AccessFullSpec.validation.stdout.json`,
`AccessFullSpec.freshness.log`, and the canonical `ReusableCompilation.build.log` / source
manifest. The preceding successful checkpoint is preserved as
`ReusableCompilation.before-access-full-spec.*`.

## Remaining requested coverage

- Actual whole-program source-spec instantiations across Examples and all three Shor audits.
- Missing guarded parameter-branch/loop, descending/embedding, prepass, and synthesis-in-run
  semantic producer paths.
- Resource-function definition/fuel correspondence for retained calls and proofs against the
  actual resolved/scoped instruction counter.
- Migration or strict verification of legacy four/five-field saved resource rows, including
  all physical capacity fields and the same written approximation clauses.
- Instantiation of the new access, full-assertion, and capacity interfaces for every admitted
  saved program. Dynamic record-dependent indexing requires an additional supplier/access
  proof; it is conservatively rejected by this checkpoint.
