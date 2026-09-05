# Gidney2025 Hoare migration: implementation and proof boundary

This supplements `Implementation.md` with the Gidney lane's exact dependency and validation
record. Paths below are relative to `FormalRV/` unless explicitly prefixed `compiler/`.

## What now depends on the common calculus

`Audit/Gidney2025/HoareLoop2Core.lean:29` defines the state after iteration `k` as the exact
`bandMix` over all record slots produced so far, with representative basis function
`foldMap (l2F ...) k f`. The following proof obligations are explicit:

| Obligation | Use in the proof |
|---|---|
| `2 ≤ cl` and `cl ≤ D` | Executed step widths agree with the source's bounded loop and the closed record count |
| `dlogBase + 3*(D+2) ≤ cb` | Every step's bit action fixes the record region |
| `cb + (D-cl)*(D+cl-2) ≤ dim` | Every step's fresh record band fits the density-state dimension |
| `∀ i < (D-cl)*(D+cl-2), f (cb+i) = false` | Fresh record slots are initialized before the loop |

`step` at line 50 uses the existing measured-adder action `MxLC_gLoop2Step` and `MxL_push'`.
`Frames_foldMap` proves that earlier iterations preserve all future record slots; they are
therefore still zero when the next step needs them. The index bound is required only for
iterations the loop actually executes.

`loop` at line 82 uses the canonical `Hoare.Triple.range`. The existing
`Semantic/Loop2RowCorrect.lean:254` now obtains its channel-action equation from this theorem.
Thus the existing arithmetic proof of the source's `gLoop2` row actually depends on the new
Hoare chain. Its postcondition proof still reuses the established arithmetic fold and writer
projector facts. It does not reconstruct the arithmetic or introduce a second interpreter.

`HoareLoop2.lean:47` reuses the actual `gLoop2_lower` call lowering. Its lines 34–44 reread the
source and prove equality with the existing specification, gadget environment, and definition
environment. The public `parsed_prepared_contract` at line 61 deliberately returns `PreparedAt`.
It is a theorem for the fully prepared input of the old row, not an unsupported universal lift
to arbitrary density matrices satisfying only its partial writer assertion.

## Source correction

`Audit/Gidney2025/70_Gidney2025.prog:608` now explicitly initializes the operand and helper rails
in `gLoop2Step.assumes`. Previously the input mentioned only the interleaved data rail. The
existing prepared-state interpretation supplied unnamed zeros silently, which made the old
row provable while hiding obligations needed for local composition.

The new source orders the two zero work factors before the data factor. The preparation proof
in `Semantic/Loop2StepRow.lean` uses `basisOf_ketConst_of_agrees` twice to show that writing these
zero factors onto an already zero background does not change the prepared input. The signature
of `gLoop2Step_correct` is unchanged. Its parsed input pin was intentionally updated to the
corrected source. The corresponding inherited clause in `70_Gidney2025.qppm` was synchronized.

This repairs the hidden quantum work-rail assumption. It does not, by itself, initialize the
measurement records in a general current state. `HoareRequirements.lean:48` pins the absence of
an explicit classical initialization equation, and the loop theorem keeps record initialization
as an explicit hypothesis. A numeric context condition involving `c[...]` is not automatically
an assertion about the density state's record wires.

## Dependency ownership repair

`Semantic/Loop2Row.lean` formerly imported `Resource/OnePrime.lean` solely for
`ResourceProof.elab_call_lit_args`. This pulled a long resource proof chain into semantic work.
The lemma is specialized to the parsed `gGadgets` environment, despite being structurally
generic elaboration plumbing. It now lives in `Bindings/Elaboration.lean:24`; its declaration
namespace, signature, docstring, and proof are preserved. `OnePrime` imports the new owner, and
the semantic loop imports that owner directly. There is one declaration, not a copied proof.

## Remaining genuine specification obligations

- `gQftMeasure` has no quantum `ensures`. `HoareRequirements.qft_has_no_quantum_post` proves this
  from the source. `qft_block_requires_empty_input` proves that any proposed quantum `BlockAt`
  for that row would force its input predicate to be empty. This is a boundary theorem, not a
  proof of the row's distribution or a normalized-state counterexample.
- The old proposed postcondition `|r⟩` for every universally quantified result was impossible.
  No replacement pure-state postcondition or new mixture syntax was invented.
- The basis-input uniform distribution cannot detect whether the approximate QFT implements the
  paper's intended coherent transform. A coherent-input probability/approximation theorem is
  still required, as is the final program's probability link.
- The loop theorem tracks exact mixtures of basis assignments. It does not establish arbitrary
  off-diagonal coherence or the full Shor program's final outcome bound.

## Validation completed in this lane

- `lake build FormalRV.Audit.Gidney2025.HoareAudit` completed successfully after the source and
  semantic dependency changes. All invocations used `LEAN_NUM_THREADS=2`.
- A subsequent direct check of the final `HoareAudit.lean` accepted all twelve hard
  `#verify_clean` checks, including `step`, `loop`, `parsed_prepared_contract`, the changed
  `gLoop2Step_correct`, and all source requirement checks. Their transitive axiom sets contain
  only `propext`, `Classical.choice`, and `Quot.sound`, or are empty.
- OCaml `progc --check 70_Gidney2025 80_CainXu2026` reported **2 byte-identical, 0 differ,
  0 refused**. Cain–Xu synchronization was separately requested and limited to the authorized
  quantum-width/record-base changes and requirement clauses.
- The first attempted semantic build hit existing failures in `Resource/Tail.lean`: a missing
  argument at line 1270, a source pin mismatch around 1767, argument/type mismatches around 1824,
  and timeouts. These are not fixed by this migration. The helper extraction removes that
  accidental dependency from the focused semantic target.
- The root task owns the final integration build that refreshes reachable source-binding
  traces. Ordinary Lake replays alone are not evidence that a changed `.prog` was reread.

The wider workspace was already extensively modified. This note attributes only the changes
described here to this lane and does not call the whole repository clean.
