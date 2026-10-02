# Fourth-loop lookup and arithmetic prefix — 2026-09-11

The original parsed `gLoop4Step.assumes` now supplies the copy, opening lookup,
addition, operand X-readout and inline modular fixup. Their actual calls consume
the maintained source contracts and compose through `Triple.seq`; both lookup
state handoffs are proved. The resulting accumulator is expressed in terms of
the supplied ANF array. The whole fourth step, its coherent phases and the
Gidney2025 outcome are still unproved.

**Audit.Hoare passes 4,590 jobs, exit 0.** All 1,165 frozen FormalRV Lean/source
inputs and the exact import closure match. The three new modules pass 12
clean-proof checks and three dependency gates, with only standard axioms.
All five canonical `.prog` source hashes are unchanged. Validation is recorded
in `tmp/loop4-lookup-prefix-validation.json`, with the aggregate log and
frozen input manifest alongside it. Earlier failed development checks are
superseded by this completed aggregate; no source-reader refresh was needed
because the source bytes did not change.

## Proof ownership

- [`HoareLoop4LookupContract`](../Gidney2025/Semantic/Loops/Loop4/Composition/HoareLoop4LookupContract.lean)
  extracts the actual second statement of `gLoop4Step`, pins its `lookupPP`
  arguments, and proves lowering at arbitrary supplied arrays. Every callee
  geometry and record requirement follows from the complete parsed parent
  guard. `parsed_contract` supplies the coherent child row at every amplitude;
  `parsed_cells` consumes that row at fixed operand values.
- [`HoareLoop4LookupArithmetic`](../Gidney2025/Semantic/Loops/Loop4/State/HoareLoop4LookupArithmetic.lean)
  proves that lookup leaves the accumulator, carry rail, fixup flag and later
  records untouched. Its actual postcondition establishes every input cell
  needed by the maintained arithmetic/readout/fixup chain. `parsed_triple`
  composes these calls with the shared frame and sequence rules.
- [`HoareLoop4LookupPrefix`](../Gidney2025/Semantic/Loops/Loop4/Composition/HoareLoop4LookupPrefix.lean)
  obtains the copied address and all fresh workspace from the actual parsed
  source assertion. `source_handoff` proves the lookup input and its retained
  frame are subsets of the source-owned cells. `parsed_prefix` composes the
  existing copy proof and the new arithmetic sequence. `source_prefix_shape`
  pins all nine statements, in order, to the parsed gadget body; only sequence
  parentheses are regrouped for composition.

The new modules are imported by `Audit.Hoare`. Their dependency gates require
the actual child contract, caller handoffs and sequence/frame rules. They reject
the old whole-conditional-addition implementation shortcut. The proof reuses
existing lookup, arithmetic, readout, bit-writer and frame semantics.

## Interface duplication removed

The first-loop and third-step lookup adapters separately proved the same scalar
context binding. `HoareLookupWriters.argumentCtx` and `argumentCtx_values` now
own this operation. Both existing public `context_values` theorems reuse the
shared proof with unchanged signatures; the new fourth-step adapter also uses
it. Caller arrays and amplitudes are retained. No language or compiler change
was required.

## Precise result and missing source requirements

For the copied residue window `addr`, let `u` be the existing ANF lookup result
XORed into the initially zero operand rail. The checked prefix returns

```
HoareModAddBackChain.result f trunc ((u + acc) % 2^(f+1))
```

This conclusion has no premise asserting the intended arithmetic lookup or an
intermediate state. The only array-context premise identifies the interpreter's
`Tanf` entries with the arrays supplied to the actual lowered program.

The current local source guard still omits the table law needed to identify
this result with its named `lookup4Val` postcondition. With
`x = lookup4Val(w4, i, j, addr)`, the already-proved modular arithmetic path
expects the operand `0` when `x = 0`, and `2^(f+1) - trunc + x` otherwise.
An explicit `lookupVal(w4, f+1, tOff, addr)` equation must state that encoding
over every executed address. The loop and all higher callers must supply that
requirement. Adding an unproved Lean hypothesis would not close the source
contract. The comparison table and both phase tables also need their own
explicit agreement requirements.

The parent rows still impose no-wrap bounds and unwrapped sums, whereas the
local loop now specifies reduction modulo `trunc`. At the intended modulus
730295, the parent bounds exclude multiple lookup windows. The mask may itself
exceed this modulus, so deleting the budget is insufficient: the first update
and subsequent reduced-accumulator invariant must be justified. These existing
source defects are not fixed or hidden by the new prefix theorem.

The table encoding issue concerns the repository's specification and its
connection to supplied arrays. It is not evidence of a defect in the published
algorithm. The locally available author's `_precompute_table4.py` computes the
negative truncated whole-window contribution; array placement and circuit word
encoding still require their explicit source-level connection.

## Remaining scope

No canonical `.prog`, `.qppm`, compiler or CainXu proof file changed. Missing
source rows remain **Gidney2025 5 / CainXu2026 21 / GE2021 0**. No new whole
gadget implementation or source row is counted. One opening lookup call now has
its child contract, admission and both state handoffs consumed by a larger
source-bound prefix.

The prefix result is a basis-support contract for the fixed source binders,
with arbitrary outside caller matrices. It is not a coherent family theorem
across different residues or accumulators. It does not yet specify the
measurement-record correlations, all spectator output bands, the comparison,
phase corrections, product releases or final uncopy. Those are needed for the
complete step and loop, higher caller handoffs, and the coherent outcome.

The existing third-loop arithmetic-frame proof and shared
`HoareModAddBackPlacement.frame` provide the next reuse path for retaining the
remaining prefix output bands. Their proof machinery should be reused when
strengthening this interface; a new quantum semantics is unnecessary.
