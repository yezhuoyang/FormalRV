# CainXu modular-exponentiation completion

Scope: the canonical `CainXu2026.prog` and its parsed QParamSpec rows. No `.qppm`
generation, new quantum evaluator, new language constructs, or paper-level bug claim.

## Verified implementation work

- `HoareLoadedComposition.parsed_multiplication_channel` proves the actual two-pass
  `cxMultiplication` call. Each pass is supplied by `HoareLoadedPass`; the second
  pass retains the first pass's normalized record history and clean QCLA scratch.
- `HoareLoadedModExp.parsed_modexp_channel` proves the actual complete `cxModExp`
  loop, with the alternating source/target registers, table offsets, full two-pass
  record stride, and all iterations. There is no multiplication-correctness premise.
- The original GE loop theorem delegates to the new scratch-aware version of the
  same theorem. The original public signature is preserved. Both clients use the
  existing `family_channel_range` rule; there is no second range semantics.
- `HoareModExpInput.sourceWriter_value` interprets the authored full tensor for
  arbitrary spectator words. `writer_wires_iff` proves exact output-wire membership;
  the old one-way theorem is retained as a wrapper, without another endpoint proof.
- `HoareModExpWriterAction.parsed_writer_action` identifies the actual parsed output
  writer with the complete arithmetic fold of the input writer, for all amplitudes,
  spectator values, and bounded arithmetic words. It reuses the GE finite-register
  action theorem and the already checked CainXu source-expression interpretation.
- `HoareModExpPost.post_of_channel` uses the existing normalized-mixture forgetting
  rule. Every omitted record is proved outside the output tensor; no extra data or
  scratch band is silently discarded.
- `HoareModExpDischarge.parsed_contract_from_top` supplies every amplitude instance
  of the actual `cxModExp` row at the canonical program call. The direct Lean check
  `cx-modexp-discharge-check-4.log` passed, exit 0. Its dependency gate cites the
  actual circuit, writer, table, admission, and source-call proofs and excludes
  the older conditional output-result paths. This is a discharge at the program's
  admitted call; it is not counted as a universal standalone `Block` theorem.

The two-pass and outer circuit channels passed `cx-multiplication-build-1.log`
(3,969 jobs) and `cx-modexp-channel-build-1.log` (3,970 jobs), respectively.
The writer and postcondition modules passed their checks in
`cx-modexp-writer-action-build-3.log`; the complete build status is recorded below.

## Verified program endpoint

`HoareModExpAdmission` and the modular-exponentiation row discharge have passed.
`HoareSemanticDischarge.parsed_program_semantic` supplies that row to the existing
eight-statement semantic chain and passes the final aggregate. The actual program
establishes `SemanticAt`, including validity, cleanup and `Pr >= 1/16`, under its
authored requirements. Its remaining arguments describe parameter/context agreement,
table agreement between source and elaborator, and the declared record base. None
assumes gadget correctness, an intermediate state, or the final probability.
The obsolete `parsed_program_semantic_with_only_modexp_assumed` wrapper was removed;
the new endpoint invokes the maintained conditional core with all rows supplied.

## Findings and proof-interface corrections

1. The raw source measurement-count arithmetic uses truncated natural subtraction.
   Associative regrouping is not automatic. `source_record_stride` now owns the
   checked regrouping and both callers cite it.
2. Multiplication and modular exponentiation must preserve the extra QCLA scratch
   through every prior record mixture. A loop interface carrying only the GE carry
   bands cannot discharge the CainXu caller. The shared loop rule now carries an
   explicit scratch invariant, with the old empty-scratch interface preserved.
3. The existing input interpretation on spectator word zero was insufficient for
   the universally quantified source row. The new interpretation covers arbitrary
   spectator words; it does not weaken the amplitude binder.
4. Output-wire inclusion alone cannot justify forgetting records. The exact
   membership equivalence now proves both inclusion and exclusion using one set
   of endpoint evaluations.
5. Direct Lean checks require the imported `.olean` to exist. A failed Lake rebuild
   removed an input artifact; `cx-modexp-writer-action-check-2.log` therefore records
   a missing-import failure, not a failed mathematical proof or a successful check.
6. Initial proof attempts failed on unreduced `if False`/`if True` expressions and
   on treating an abbreviation and its numeric expansion as separate arithmetic
   atoms. These were corrected by explicit simplification. Failed attempts are
   retained in logs; no admitted declarations are an accepted endpoint.
7. A broad simplification over the elaborated call was expensive. A separately
   checked source-call lemma now verifies the arguments before applying the
   channel equation. Its temporary probe passed in `cx-modexp-call-probe-1.log`.
   The duplicate direct check 3 and the first semantic-build discharge worker were
   intentionally stopped during this refactor; neither is recorded as a success.
   The temporary probe was removed after its proof became `source_call_elab` in
   the maintained discharge module.

## Separate obligations still open

- General multiple-piece `cxLaRunwayAt` source-row discharge. Its accumulator
  pieces are contiguous, while its padded addend and QCLA scratch blocks are
  separate. The current complete modexp path uses the authored single-piece guard.
- Recursive source-contract coverage and proof of every reachable gadget row.
  Source coverage at the preceding checkpoint remains GE 0 missing, CainXu 28,
  Gidney2025 23. A proved parent implemented by its children is not a substitute
  for adding and proving every missing child row requested by the user.
- Gidney2025's complete implementation and final outcome bound. The conditional
  prime-loop handoffs and proved readout leaves do not supply the coherent prime
  implementation, tail, Fourier readout, or table-to-discrete-log success argument.
- The standalone `cxModExp` contract under only its own guard. The discharged family
  is every amplitude instance at the canonical program call; it does not quantify
  over additional standalone contexts admitted only by the callee guard.

## Final validation

`lake --no-cache build FormalRV.Audit.Hoare` passed, exit 0, **4,455 jobs**.
Log: `cx-modexp-final-aggregate-1.log`. The final program endpoint's clean-proof gate
and all nine required dependency checks passed. The row discharge also excludes
the two earlier conditional output-result paths. No `sorry`, custom axiom, or
`native_decide` was introduced.

All five canonical/shared/draft `.prog` SHA-256 hashes were compared with the
preceding validated checkpoint and match. The exact hashes, successful direct
checks, historical failures, and conservative row counts are recorded in
`FullChainValidation.json`. No source-reader refresh was needed because the
source files were unchanged. No `.qppm` or compiler output was edited.

This closes CainXu's current program endpoint. It does **not** close all three
requested paper implementations or complete recursive contract coverage.
