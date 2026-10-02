# Fourth-loop retained state and comparison lookup — 2026-09-11

The parsed `gLoop4Step.assumes` now supplies the entire nine-statement arithmetic
prefix while retaining the padded residue, copied address, clean power-product
workspace and every unused record. This output establishes the complete input
of the actual lookup inside the following conditional. That lookup consumes
its existing coherent source contract and retains the accumulator, carry rail,
flag, residue and subsequent records.

The surrounding conditional, comparison, phase corrections and final cleanup
are not composed yet. These results do not close the whole fourth step or
Gidney2025's coherent outcome. No new whole gadget or source row is counted.

**Audit.Hoare passes 4,593 jobs, exit 0**, with all 1,168 frozen FormalRV
Lean/source inputs and the exact import closure matching. The five touched
proof modules pass 32 clean-proof checks and eight dependency gates, with
only standard axioms. All five canonical `.prog` source hashes are unchanged.
The completed result, log and input manifest are recorded under
`tmp/loop4-comparison-*`. The intermediate retained-prefix aggregate also
passed 4,592 jobs with 1,167 frozen inputs (`tmp/loop4-retained-*`).
No source-reader refresh was needed because the source bytes did not change.

## Proof ownership and removed duplication

- [`HoareModularArithmeticFrame`](../Gidney2025/Semantic/Arithmetic/Modular/HoareModularArithmeticFrame.lean)
  owns the common subtraction/readout/add-back frame. It consumes both adders'
  scratch records and retains arbitrary fixed cells outside their actual data,
  scratch and persistent-record locations. It reuses the maintained source
  frame rules and `Triple.seq`.
- [`HoareLoop3ArithmeticFrame`](../Gidney2025/Semantic/Loops/Loop3/Locality/HoareLoop3ArithmeticFrame.lean)
  now calls that common theorem. Its public signature and contract are unchanged;
  the duplicate internal sequencing proof is removed.
- [`HoareLoop4ArithmeticFrame`](../Gidney2025/Semantic/Loops/Loop4/Locality/HoareLoop4ArithmeticFrame.lean)
  supplies the same theorem with geometry derived from the complete parsed
  fourth-step guard. It proves actual source lowering and combines the arithmetic
  result with all caller-retained cells.
- [`HoareLoop4LookupPrefix`](../Gidney2025/Semantic/Loops/Loop4/Composition/HoareLoop4LookupPrefix.lean)
  owns the stronger `parsed_prefix_with_frame`. Its intermediate states follow
  from the original source assumes, the opening lookup's postcondition and
  preserved cells. The previous public `parsed_prefix` is now a consequence of
  this stronger theorem, leaving one maintained prefix implementation proof.
- [`HoareLoop4ComparisonLookup`](../Gidney2025/Semantic/Loops/Loop4/Composition/HoareLoop4ComparisonLookup.lean)
  extracts and lowers the actual conditional lookup, derives every child guard,
  and consumes its parsed amplitude-family contract. `prefix_supplies_lookup`
  uses the stronger prefix's output to supply the full lookup input.
  `parsed_framed` proves the lookup output together with the state required by
  subsequent calls. Its dependency gate checks actual source-contract use.

The development-only `HoareLoop4PrefixFrame.lean` was consolidated into the
canonical prefix module and removed. There is no second prefix owner. The
language, compiler, basic semantics and all canonical `.prog` bytes are unchanged.

## Record allocation and state handoff

The retained suffix begins at the actual second lookup's record base:

```
tailBase = cb + 2^w4 - w4 + 3*f + 1
```

The lookup consumes exactly `2^w4 - w4 - 1` scratch records. Its retained suffix
therefore begins at

```
nextBase = cb + 2*(2^w4 - w4) + 3*f
```

This is the source's comparison record base. Both identities and containment
within the parent's declared record interval are proved for the parametric
values. The lookup's table offset is exactly `tOff + 2^w4`; the first lookup's
offset or already-used records are not silently substituted.

The input handoff is a proved containment of owned cells, not a premise that
the caller supplies the desired intermediate state. The arithmetic prefix
provides the zero operand rail; the lookup postcondition retains address and
product workspace; the frame provides the residue and unused records.

The comparison lookup's output uses the supplied ANF array. Its result is

```
xorNN (f+1) 0 (anfFoldN Tanf w4 (f+1) (tOff + 2^w4) addr (2^w4))
```

The lookup adapter does not assume the mathematical comparison-table value.
It also does not assume that the conditional executes: `prefix_supplies_lookup`
proves the precondition after the real prefix, while `parsed_framed` proves the
actual child call. Composition through the branch selector and the rest of that
branch remains an explicit obligation.

## Source and interface defects still needing repair

1. **Missing table requirements.** The current fourth-step source guard does
   not identify either ANF lookup with its intended arithmetic table, and does
   not state the two phase-table agreements. The proved first arithmetic prefix
   expects an encoded modular operand, as detailed in the
   [previous prefix review](FourthLoopLookupPrefix_2026_09_11.md). These laws must
   be explicit QParamSpec requirements propagated through actual callers. A
   private Lean table-law hypothesis would not discharge the source contract.
2. **Whole guards are coupled to scalar geometry.** `step_guard_iff` and
   `loop_guard_iff` currently identify the complete source guard with scalar
   layouts. Adding array requirements requires separating geometry projection
   from the complete source admission proof. Keep the latter complete; do not
   silently discard the new clauses when updating caller adapters.
3. **Higher arithmetic rows retain obsolete no-wrap restrictions.** The local
   fourth-loop rows now specify modular sums, while higher parents still impose
   budgets for unwrapped accumulation. Those restrictions exclude the intended
   multi-window run at modulus 730295. The initial mask may exceed the modulus,
   so removing the budget also requires an initial-reduction invariant.
4. **`gidneyCompare` omits record initialization and separation.** Its source
   guard states only width and an upper record bound; its assumes omits the
   fresh records required by `gidneyMeasReverse`. The actual fourth-step lookup
   now supplies these records, but the standalone comparison interface still
   needs repair. This review identifies missing interface obligations; it does
   not claim a newly certified counterexample to that row.
5. **The comparison row does not express relative phase.** The source quantifies
   over individual basis inputs and multiplies each entire output writer by
   `(-1)^cmpCarry`. That is a global phase on each separate basis-state density
   matrix. It cannot establish the relative comparison phase across a coherent
   family. An explicit amplitude-family source row and a measured-channel proof
   are needed before this row can support the coherent outcome.
6. **Record/data correlations remain absent from reset-only interfaces.**
   Preserving fresh records and proving basis support does not specify the joint
   state of measured masks and data. The corrected phase tables and vent
   cancellation must consume the same measured outcomes that produced their
   phases. Reuse the existing off-diagonal channel results for this extension.
7. **Historical measured-adder comments are inconsistent.** The long discussion
   around the retired `measAdder_coherence_at_n2` test mixes obsolete allocations
   and conclusions. That retired dim-6 statement has out-of-band records and an
   inappropriate pure output; it is not evidence that the currently admitted,
   fresh-record implementation is incorrect. Width-one warnings also do not
   establish a failure for source rows guarded by `n ≥ 2`. These comments need a
   scoped historical cleanup; no new circuit bug is inferred from them here.

## Remaining scope and accounting

Missing source rows remain **Gidney2025 5 / CainXu2026 21 / GE2021 0**. The five
Gidney units are `gQftStage`, `gUnloop3Rounds`, `gUnloop3Round`, `gUnloop3HalfA`
and `gUnloop3HalfB`. Source-row presence, an implementation proof, an actual
callee application, a complete parent chain and a coherent outcome are separate
measures. This continuation improves caller handoffs and consumes one more
lookup occurrence; it does not reduce the missing-row count.

The larger prefix remains a basis-support result for the fixed source binders,
with arbitrary outside caller matrices. The lookup child itself has a coherent
amplitude-family contract; specializing it does not make the whole measured
prefix coherent. Complete conditional composition, comparison and phase
contracts, releases, uncopy, quantum loop invariants, higher caller table/state
handoffs and the full Gidney outcome remain open. The previously documented
executed table-region collision must also be resolved before claiming a
nonempty intended admission witness.

CainXu and GE2021 semantic files and all `.qppm` files were untouched. Their
previously stated recursive proof boundaries remain in force.
