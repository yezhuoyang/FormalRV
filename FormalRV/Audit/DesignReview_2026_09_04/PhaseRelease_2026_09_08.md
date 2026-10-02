# Gidney2025 release contract and deferred-phase findings

Scope: the canonical `Audit/Gidney2025/Gidney2025.prog`. No `.qppm`, compiler,
grammar, or base quantum semantics changes. **Audit.Hoare passes all 4,422 jobs,
exit 0**, including the new source-bound release contract.

## Implemented in this continuation

`powerProductRelease` previously had no source spec, although the same circuit's
action was already proved in the maintained GE2021/Gidney2025 proof modules.
The canonical Gidney2025 source now states its complete address/tree cleanup row.
Its input names the computed tree, including the constant-one root, and initializes
the fresh physical record band explicitly. Its guard bounds both data and records.
The output retains the address and clears the entire tree. Width zero is admitted.
This is a basis address/tree contract. The universal Hoare theorem additionally
allows arbitrary spectator states; it does not turn the source row into a
universally quantified coherent-address contract.

`HoarePowerProductRelease.lean` connects that parsed row to the parsed named call.
The checked endpoint is `parsed_block`, a universally bound canonical `Block`,
with every `requires` discharged at the same binder assignment as its assertions.
Unlike a prepared-input row, this accepts arbitrary caller states satisfying the
input support predicate. The proof uses the existing coherent `release_pair`,
`triple_of_pair_support`, `mix_preserves_cells`, and the existing release action's
cleanup theorem. The source's `ppSpec` evaluation is transported using the existing
cross-paper definition congruence. There is no new circuit interpreter or new
quantum primitive semantics.

This closes one actual gadget implementation obligation and its missing source
interface. It is not a
proof of `gOnePrime`, `gPrimes`, or the full Shor outcome. In particular, the release
of a power-product tree must not be confused with the later X-basis release of a
lookup word whose phase correction was deliberately deferred.

## Validation

- `pprelease-source-refresh.log`: exit 0, 4,421 jobs. The source-refresh script
  invalidated the affected source readers before rebuilding the existing Audit
  graph. This checkpoint preceded the import of the new release proof.
- `pprelease-direct-check-3.log`: exit 0 for the core implementation and parsed
  `Block` proof, before the concrete guard witnesses were added.
- `pprelease-final-aggregate-3.log`: exit 0, 4,422 jobs, including the complete
  new module and both witnesses. All clean-proof and source-dependency gates pass.
- `small_requires` checks admissibility at widths 0 and 2; `witness_tree_value`
  checks that address 3 at width 2 really has computed tree word 15. These are
  guard/value witnesses, not substitutes for the universally quantified proof.
- G25 source SHA256:
  `91E1DEEEAB03F6FED95EE56A380CBFE71BB5032D6FE037A3F6932303AA0019D7`.
  CX source remains
  `B856A95CA17E2C9251447EB33C519BF22A2A02F03FD39794873E8D08E967C744`.

The first auxiliary witness checks failed because expression evaluation is not
definitionally reducible and the complex natural cast of zero needed an explicit
rewrite. The final proof uses existing `valN_var`, arithmetic evaluation, and
`holds_le` lemmas. The failed logs are superseded by the exit-0 aggregate; no
partial elaboration or individual acceptance message is counted as validation.

## Confirmed translation defect still open

Author reference, available locally:
`Library/2505.15917/source/assets/gen/detailed_example_code.py`, lines 29, 93–96,
and 122–125. The author accumulates the lookup vent across every prime pass and
the final clearing pass, then applies one phaseup per exponent window.

The canonical translation's `tailAfterPrimes` instead reads the Z-basis reset
record of the dlog accumulator. That record contains its cleared value, not the
X-measurement masks produced by the lookup releases. Its phase-table address also
selects the prime-zero cube rather than all contributing passes. These are defects
in the translation, not evidence that the author's algorithm has the same defect.

The actual lookup mask for window `j` in a `gLoop1` call with record base `cb` is:

```
cb + j*(2^w1 - w1 + 2*D - 2) + 2^w1 - w1 - 1 + D - 1 + b
```

for `b < D`, produced by `mxDescending`. Correcting the tail must consume these
records for every executed pass with the corresponding lookup table.

## Interface limitation that a tail-only fix would miss

Before correction, those records are correlated with relative phases on coherent
address inputs. The current `gOnePrime`/`gPrimes` pure-state contracts omit consumed
ordinary records. The conditional composition theorem proves an implication from
those contracts; it does not establish that these particular implementations
satisfy them. Redirecting the final read alone does not repair the intermediate
proof obligations.

The existing `AssertionHolds` semantics compares the retained coherent ket's
density after forgetting unnamed wires. Forgetting phase-correlated records can
destroy coherence. This cannot be replaced by a basis-state proof, because a
global sign on each separate basis row does not establish relative phases.
Repair must keep the pending phase relation through its owning scope and close it
using the existing measured/coherent composition rules. An eager correction after
every lookup would change the author's phaseup resource count; it must not be
silently substituted for the deferred optimization.

## Stale comments corrected; parser scope still matters

`QParamSpec/Parser.lean` already has `recWriteBands` for callee writes and checked
read-only consumer calls in `uncoveredReads`. The old claim that clause (1b) has
no call arm was inaccurate and has been corrected at the main tail finding.
This does not mean an arbitrary gadget can both import an old record band and
allocate a fresh one: the current producer/consumer distinction still constrains
the common owning scope. Existing parser regression controls check dead reads,
read-before-write, and out-of-band access; no check was weakened here.

The tail's final address window is now clipped in both source calls, with checked
source-bound copy semantics and matching resource proofs; see `TailWindow_2026_09_08.md`.
Further source work includes the missing saved compute phases in `gUnloop3` and
the implementation-table connections. The full Gidney2025 outcome and the
half-of-gadgets target remain open.

The fresh-record requirement also needs to be propagated through the other measured
callee interfaces. Syntactic allocation establishes where a record is written; it
does not establish the initial physical state in a universal `BlockAt` assertion.
In particular, the older basis `gLoop1` row names the quantum data/scratch but not
its fresh record band. The parent may provide clean records, but the local row
must expose that fact if its proof uses it. This continuation exposes it for
`powerProductRelease`; it does not claim all measured callers have been repaired.

## Build and folder-design follow-up

The source-refresh build reparses the shared bindings and then rebuilds affected
semantic and resource modules. `Resource/Bindings.lean` alone took 334 seconds in
this run. The proof reuse also inherits a broad dependency:
`GE2021/HoarePPReleaseCoh` imports `Semantic/PowerProductRelease`, which imports
`Resource/Chain` and Gidney2025 lookup proofs. A future dependency refactor should
extract the shared release action/pair lemmas below paper-specific resource and
binding modules, preserving their statements. Do not duplicate those lemmas in a
new proof path just to avoid the import cost. The current continuation reuses them.
