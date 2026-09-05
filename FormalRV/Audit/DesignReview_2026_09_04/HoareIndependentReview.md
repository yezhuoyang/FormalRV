# Independent review of the common Hoare interface

Reviewed the new common calculus, parsed/physical/cell/frame adapters, and the three paper
endpoints by reading their statements and proofs. This final review did not run Lean/Lake or
mutate build caches; the integration owner performs the final source-fresh build. Earlier
Gidney lane builds and the twelve hard proof-gate checks are recorded separately in
`GidneyHoareImplementation.md`.

## Findings fixed during review

1. **Absolute probability contracts needed physical inputs.** A quantum support assertion also
   holds on the zero matrix, so an unrestricted `Triple AssertionHolds C SemanticPost` cannot
   prove a positive absolute Born-probability lower bound for an ordinary linear channel.
   Adding physical validity after constructing that triple would not repair the obligation.
   The final `QParamSpec/Hoare/Semantic.lean:40` instead uses
   `InvariantTriple ValidState`, and its constructor at line 47 consumes a semantic proof
   whose input already includes normalized positive-semidefinite validity. The output preserves
   validity; the projections at lines 55 and 62 retain the input restriction. Fixed by inspection.

2. **The probability adapter must not silently accept ignored assertion fields.** Legacy
   `postHolds` supplies quantum assertion semantics, not the classical assertion list or an
   approximation-error interpretation. The final `Semantic.lean:23` checks that both assertions
   exist and have `err = none`, outside the state implication. Its `StateAssertionHolds` at
   line 27 also evaluates `cregHolds` on the current state. This is an honest exact-state
   adapter; approximation semantics remain a separate future task. Fixed by inspection.

3. **Public IQFT assertion fuel could erase the workspace.** `QParamExpr.lean:443` evaluates a
   definition call to zero when fuel is zero. Previously the public Cain–Xu IQFT endpoint
   accepted arbitrary assertion fuel, allowing computed workspace widths to disappear.
   `Audit/CainXu2026/HoareIQFT.lean:208` now fixes assertion fuel to 8; the generic helper is
   private. The current longest workspace-definition path is three calls
   (`regWidth → pieceCount → ceilDiv`). This closes that public zero-fuel instance for the
   current source. A future language-wide replacement should make evaluation failure explicit
   or prove fuel adequacy/stability; a fixed numeral alone does not generalize to edited definitions.

## Open boundaries and follow-up work

- **Record expressions in numeric requirements are still context values.**
  `QParamSpec/Hoare/Parsed.lean:34` checks `requires` with `SProp'.holds` in `Ctx`.
  `QParamSpec/QParamExpr.lean:430` evaluates `bandRead` using `c.regs`, independently of the
  density matrix. Neither adding a normalized-state invariant nor checking an unrelated
  classical assertion automatically proves that an arbitrary numeric record read agrees with
  the current physical record. A future feed-forward contract must carry an explicit agreement
  condition or interpret these requirements as predicates on the state. This is an inherited
  semantics boundary, not a counterexample to the present calculus or the migrated rows.
  Validate the eventual adapter with a nonzero-record example and a record update followed by
  a dependent next call, including nonzero record base and stride.

- **The local parsed contract intentionally covers the quantum column only.**
  `Parsed.lean:24–36` defines `AssertionHolds`, `BlockAt`, and `Block` through `postHolds`.
  Their documentation now says “quantum”; they do not establish classical assertions,
  approximation bounds, physical validity, or outcomes. Use `SemanticAt` for the stronger
  exact physical-state contract, with its explicit additional proof obligations. Do not present
  a `Block` theorem as a full specification verification merely because it mentions a parsed row.

- **The Cain–Xu IQFT row proves workspace preservation.** Its pinned assumes and ensures are
  the same zero-workspace writer (`HoareIQFT.lean:106`). The universal frame proof is useful
  and applies to coherent states, but a skip command would satisfy this particular row too.
  Actual Fourier-transform behavior and the final success probability need separate assertions
  and mathematics. The file title and current theorem documentation correctly state this scope.

- **Prepared-state endpoints remain prepared-state endpoints.** `PreparedAt` at
  `Parsed.lean:50` restricts the input to `Assertion.toVec` and its legacy initialization of
  unspecified wires. This restriction is visible, and no rule in the reviewed interface turns
  it into a universal local assertion contract. Extending GE or Gidney to arbitrary states
  satisfying a partial writer requires a real preservation/linearity/coherence argument.

- **Logical validity does not certify an inhabited physical precondition.** `Triple` allows
  false preconditions, as Hoare logic normally does. Hard axiom gates likewise certify proof
  dependencies, not source intent, nonempty domains, or final probability adequacy. Keep
  concrete admissible layouts and normalized input witnesses beside public application
  contracts, especially when adding new requirements or generated source bindings.

## Do the current proofs actually chain parsed assumes/ensures?

| Endpoint | Established connection | Remaining restriction |
| --- | --- | --- |
| Cain–Xu `HoareProof.computeInv_parsedCall` | Universal parsed quantum contracts for actual lowered calls compose through the common sequence rule. | Numeric layout/requires and parameter interpretation remain explicit; not a final outcomes theorem. |
| Cain–Xu `HoareProof.notB_parsedCall` | A symbolic bit-update invariant connects the parsed row through the common loop rule. | Quantum assertion contract with explicit stride/bounds conditions. |
| Cain–Xu `HoareProof.iqft_parsedCall` | Actual source lowering is tied to a universal parsed workspace frame contract, at fixed assertion fuel 8. | Does not assert Fourier action or measured distribution. |
| GE `draft_call_prepared_hoare` | Actual lowering and a coherent vector loop establish the parsed prepared-input readout row. | Exact prepared input; the resource companion proves selected counts separately. |
| Gidney `HoareLoop2.parsed_prepared_contract` | The parsed loop row reuses an actual step/loop proof through the canonical calculus; future record freshness is preserved in the loop invariant. | Prepared basis-mixture family and explicit clean-workspace/record conditions; no arbitrary coherent-input claim. |

The common `Triple` rules and `InvariantTriple` composition are ordinary predicate-transformer
arguments over the existing `c_eval`. The cell adapter reuses that same core, and the unitary
frame adapter proves preservation on arbitrary supported matrices without assuming a basis
permutation. I found no additional soundness defect in the reviewed sequence, loop,
consequence, exact-state, frame, or physical-preservation rules. This is a bounded review,
not an independent re-verification of every imported mathematical theorem.

No reviewed public endpoint assumes the desired final Shor success bound and then repackages
it as a proof. The three final paper-level probability/resource conclusions remain separate
obligations; this migration does not establish them.

## Artifact check at review completion

The current compiler command
`progc --check 60_GE2021 70_Gidney2025 80_CainXu2026` reported **3 byte-identical, 0 differ,
0 refused**, after both table-driven sources acquired the accessed-entry width requirement.
This checks source-to-PPM freshness, not compiler correctness. Cain–Xu QEC/system propagation
remains blocked by reader failures and unrelated regeneration drift documented in
`ArtifactPropagation.md`; those live downstream files were preserved.
