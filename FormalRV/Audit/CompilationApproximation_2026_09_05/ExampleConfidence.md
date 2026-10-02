# Example certification review, 2026-09-05

This is the historical review. The later DJ/Grover proof lane and its verification
status are recorded in [ComplicatedPrograms.md](ComplicatedPrograms.md).

The completed local-rule and compositional proof library does **not** certify every example's
full specification. The eight `verify` lines declare obligations; a file containing them has
not thereby discharged them. `CheckedCompilation.Verified.sound` concludes the approximate
quantum column, not the outcome, classical-register, cost, or VM SSA columns.

## Evidence that is complete

- `verification-final-build.log` records a successful 3921-job Lean build and standard-axiom
  audits of the compiler/certificate induction, gate dictionary, actual quarter/T capsules,
  frame closure, and the concrete Primer artifact theorem.
- `Examples/Primer/RzLadderCheckedCompilation.lean:68` supplies all eight proofs for arbitrary
  ladder parameters; line 89 pins the printed artifact and proves its parsed approximate
  quantum postcondition. This uses the explicitly specified truncation synthesis policy.
  It does not certify every production synthesis implementation.
- Production compiler regeneration checks cover 22 artifacts across Examples and the three
  paper audits. Agreement with generated text is distinct from semantic certification.

## Examples-only inventory

| Category | Files | Spec blocks | Both quantum clauses present | `within` rows |
| --- | ---: | ---: | ---: | ---: |
| Canonical corpus | 19 | 241 | 131 | 8 |
| Deliberate negative fixtures | 5 | 6 | 6 | 0 |
| Handwritten QParamPPM examples | 4 | 6 | 0 | 0 |
| Shor LP2 variant | 1 | 47 | 26 | 2 |
| Total | 29 | 300 | 163 | 10 |

These are textual counts, not proofs. All 241 canonical blocks carry the eight declarations.
Two approximate rows in `ShorLegacy.qppm` have `ensures unspecified`. Two handwritten files repeat
`spec program`, yielding 298 distinct file/unit pairs. Inventory method: `rg --files Examples
-g '*.qppm'`, split at anchored `spec NAME:` headers, and count `assumes {{`, `ensures {{`,
`within`, and `ensures unspecified`. Canonical membership is `SourceSpecs.corpusUnits` with
its three Audit entries excluded.

## Concrete gaps

1. **Approximate Shor outcomes are not justified by the quantum transfer theorem.**
   `Examples/Shor/Shor.qppm:5036` has a nonzero parametric `within` budget, but lines
   5038-5039 retain the source success lower bound unchanged. The LP2 program does likewise
   at lines 4671 and 4673-4674. `compiler/lib/progc.ml:475-483` modifies only the inherited
   `ensures` text and copies `outcomes`. No approximate probability-transfer proof connects
   these columns. This is an unproved transfer, not a demonstrated numerical violation of
   that particular lower bound.

2. **LP2 still has out-of-scope loop indices in its budgets.**
   `Examples/Shor/Shor_LP2.qppm:4498` and `:4671` use `i` and `s` after their loops;
   the corresponding resource expressions have the same defect. Canonical Shor uses closed
   nested sums. Binding arbitrary global values for `i,s` would not repair the loop sum.

3. **The quoted DJ row is not fully certified.**
   Its reachable program is exact Clifford, so `synthEps: 0` is appropriate and compilation
   need not weaken its probability merely because other files use synthesis. However,
   `Examples/DJ/PPMProof.lean:222` still assumes whole-program lowering correctness.
   `Examples/DJ/Proof.lean:441` proves the source outcome column; target transfer remains
   separate. `ArtifactIsTheCompilation.lean:45` contains a stale raw-syntax equality rejected
   by the recorded build (also documented in `PROGRESS.md`). The generic verification entry
   point does not import or certify that failed theorem.

4. **DJ's ambient-dimension requirement still describes obsolete reusable records.**
   `Examples/DJ/DJ.prog:38-46` explains `12*n+8` using two reusable outcome slots.
   Current `QParamPPM/ToCirc.lean:531-547` allocates a fresh record for each measurement and
   an additional reset record for each preparation. At `n=1,a=1`, the emitted program and
   reachable oracle contain twelve quarter gadgets, requiring 36 internal records alone;
   its `requires` nevertheless admits `dim=20`. The internal slots are 0 through 35, so the
   last record is at least wire 35 for every natural-number `mBase`: no in-range placement
   exists at this admitted point. `Obligation.lean:80-83` and `:107` use the same `dim` for
   the interpreted command and parsed requirement. This is a
   mismatch in the ambient-register proof model; it is not a claim that the ideal DJ
   algorithm needs 36 data qubits. The VM interface needs an explicit relation between
   logical data size, dynamically supplied resources, and the semantic ambient dimension.

5. **Classical addressing needs an explicit embedding boundary.**
   DJ emits `c[n+1+i]` (`DJ.qppm:568`) although the source and spec use private `c[i]`.
   `ToCirc.recOf` treats emitted `c` indices as flat physical wires. The source outcome proof
   explicitly uses `Ctx.recBase=n+1` (`Proof.lean:433-446`), so the differing spelling alone
   does not prove an incorrect output probability. It does show that the emitted surface
   currently exposes the flat embedding rather than the requested zero-based VM register.

## Approximation obligations needed for full specifications

- Every approximate quantum row must expose a closed parametric budget with explicit inputs,
  tied to the actual local synthesis policy. Certificate composition must prove that budget;
  an emitted `synthEps` count alone is not such a proof.
- Outcomes require their own transfer theorem. A source lower bound `p` can be weakened to
  `p - delta` only after proving an event-probability discrepancy bound `delta` for the actual
  compiled execution and record interpretation. Exact preservation can instead be proved
  separately when available.
- The present quantum bound is a density-matrix L2 operator-norm bound scaled by the input
  norm. It is not a trace-distance or diamond-norm bound. Subtracting its numeric epsilon
  directly from a probability is therefore not licensed by the existing theorem.
- `SameClauses` currently requires identical outcome syntax. It records preservation of
  text, not outcome correctness; a general implementation of weakened outcome specifications
  must extend this contract deliberately.
- The current source-reuse endpoint assumes an exact source quantum specification. If the
  source itself has approximation error, its contribution also needs a composition theorem.
- Resource counts, dynamic allocation/SSA, complete data-region coverage, actual artifact
  pins, and admissible parameter bindings remain separate proof obligations.

This review changed no program, budget, or theorem claim. It records why neither a successful
library build nor the presence of all eight declarations establishes full corpus correctness.
