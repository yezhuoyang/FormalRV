# Retained-control composition and source-specification reuse

This continuation implements a reusable approximate contract for runtime classical controls.
It does not complete the automatic pending-run/call producer or certify a whole Shor audit.
The previous descending-loop checkpoint is preserved separately.

## Implemented

- `QParamSpecPPM/ClassicalRead.lean`: structural `ReadOnly` permits measurement/control reads
  of a record while forbidding gates that write it. It derives projector locality, preservation
  of the classical invariant, and commutation of conditional junk with subsequent readers.
  This is distinct from `ComFresh`, which also forbids reads. No channel equality is an input
  to the read-only checker theorem.
- `ConditionalApproximation.lean`: a child's nonzero approximation bound lifts to the actual
  conditional using `ConditionalCapsule.conditionalJ`. The skipped branch stays the identity.
  Projecting the taken branch does not increase the operator norm, so its compiler error is
  still `epsilon`. The resource-map continuity ceiling is `B + 1`.
- `GuardedRegionComposition.lean`: the new capsule reuses existing exact and approximate
  coherent capsules without extra quantum premises. It tracks the retained guards separately
  from fresh private resource intervals. Sequence requires only read-only use of earlier
  controls by the suffix. Its generated error is `L2*epsilon1 + epsilon2*K1`; target, ideal,
  and resource-map amplification factors are tracked separately. Conditional and sequence
  rules also derive future-resource cleanliness and locality.
- The guarded frame is equality of the **complete retained marginal**, including its
  correlations, for states classical at the listed controls. It does not claim that dephasing
  an arbitrary coherent retained guard is the identity. `classical_preserves` composes this
  invariant through the resource maps. The original stronger capsule API remains unchanged.
- `ClassicalExecution.lean`: a separate structural source check allows measurement's X
  write while maintaining computational-basis classicality. `frame_at_source` derives the
  frame at actual source outputs from that check and initially classical controls; fresh
  zeroed SSA controls satisfy the latter automatically. `retained_error` bounds the entire
  retained target/source state difference with the explicit forgetting-channel amplification.
  It includes classical/data correlations and does not assume a whole-source invariant.
- `ScopedGuardedPacket.lean`: source `elabAt` and stateful `allocCircAt` adapters for real
  `.cif`/`.cond`, plus sequence and actual scoped-interpreter correctness. Source classical
  addresses are used unshifted, matching both existing interpreters. Cursor and binding-map
  results are those returned by the allocator, not reconstructed counts.
- `ScopedGuardedLoops.lean`: preserved ascending loops of guarded packets, including nested
  uses through the same packet interface. Cross-iteration obligations forbid later writes to
  earlier guards. Every runtime ordinal uses the existing source and allocation semantics;
  zero-trip loops still require the unconditional symbolic allocator-body check. The exact
  error/amplification folds and the allocator's `recordPitch` are retained.
- `GuardedSpecTransport.lean`: reuse a proved, possibly approximate source quantum row for
  the actual scoped compiled execution. Writer postconditions use locality directly when
  their wires are below the retained bound and disjoint from guards. This matches the form of
  the Shor audits' data-zero quantum postconditions. No target-specific assertion preservation
  lemma, classicality of a comparison matrix, or extra witness reset is needed on this path.
  The bound remains `compilerError + writtenContinuity*sourceError`, including nonzero source
  error. Raw, policy-resolved, and kernel-reviewed reannotated-row endpoints are provided.

`GuardedCompilation.lean` is a regression for these general rules, not another claimed Shor
proof. Its parametric program loops over a conditional symbolic Rz, repeatedly reading the
same retained record. Actual compiler, truncation-policy, scoper, and allocation pins are
proved. The complete target packet is constructed internally from the existing Rz rule;
`transfer` accepts only the source quantum proof plus spatial/written-budget inputs. Both
the source and target remain loops. The one-iteration error is positive, and a concrete
instance has error below one. Negative controls reject guard overwrites, including a
measurement that writes the guard, while permitting repeated reads.

## Exact remaining milestone boundary

1. **Automatic compiler producer:** unfinished. The guarded contracts remove the retained-
   control composition obstacle, but they are still composition rules. A full producer must
   traverse the actual `PendingDerivation`, keep open merged runs across `.seq`, and bind
   source/target gadget lookups, substitution/renaming, placement, and scoped allocation.
   It must construct the child packets internally, not accept a whole target semantic proof.
   Ascending guarded loops are implemented; a general guarded descending/past-preservation
   counterpart and remaining structural dispatch still need integration.
2. **Error transfer:** the shared guarded writer endpoint is proved for packets constructed
   by the rules above, with both error sources explicit. Arbitrary synthesized rotations
   inside a mixed maximal run still need the policy-aware flush producer; the regression
   uses the already proved symbolic Rz truncation rule. Other synthesis policies require
   their local implementation proofs. This continuation emits no new production `.qppm`.
3. **Complete Shor audit:** unfinished. The current work supplies no new whole-Shor theorem
   and proves no full Shor outcomes or resource column. Existing corpus parser issues and
   missing target clauses reported by the source-clause census remain separate obligations.

For the call work, reuse `QParam/Ex5_CallCapture.lean:413` (`elab_substE_lit`) and `:559`
(`call_rule_raw`) where their actual capture/lookup/fuel conditions hold. They already handle
resolved nested calls. The target scoper uses `substEWithAvoid`, so its alpha-renaming and
caller-protection semantics still need a bridge; do not replace it by unhygienic raw
substitution or assume that compiling after numeric substitution equals instantiating an
already compiled gadget (parameter equalities can change merging).

## Validation

All new exports use `#verify_clean`. Individual build logs are named after their modules in
this audit directory. The combined target is `ReusableCompilation.lean`; its source manifest
and two-sided hash check record the exact source snapshot used. Final results are recorded
in `GuardedCompilation.validation.json`: **9,079 jobs**, **54 accepted exports**, and **860
target-dependency inputs** matching both sides at 18:32:31 UTC. All private bytes in the
1,771-input manifest match. Two concurrent main edits were to historical cache extras outside
the target closure; the report lists them explicitly. The broad helper's mismatch report is
retained rather than relabeled as an all-input success.
