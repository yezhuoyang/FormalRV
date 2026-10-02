# First-loop source-row consumption


## First-loop caller preflight and marginal composition draft, 2026-09-18

The read-only combined interface preflight passed nine clean gates and four dependency
gates. It includes the migrated conditional readout state, exact probability, actual gadget
binding, reset recovery and the first loop's all-binder call instance. Evidence:
`tmp/loop1-readout-binding-preflight2.log`.

The first preflight exposed a proof elaboration error in the iteration wrapper: `at_row`
was inferred at the values before binding `mr`. The checked correction explicitly supplies
the bound values and simplifies the unchanged command parameters. Statements, source clauses,
circuit bodies and probability bounds are unchanged. This is a proof integration repair,
not a paper or transcription bug. The frozen aggregate-check1 still contains the earlier
wrapper. Preserve its failed closure before applying `tmp/repair_readout_iteration_binding.py`
and retry with unchanged-source refresh inheritance.

The first-loop consumer draft now supplies copy, product, readout and release rows and
composes retained marginals through the maintained Hoare range rule. The release consumer
uses the existing full spectator theorem: only its own record band must be fresh. Arbitrary
future spectator correlations are retained. No uniform distribution is inferred from the
release row's `outcomes none` clause.

These new consumer proofs are NOT yet validated or installed. Earlier direct checks stopped
at dependencies being rebuilt or the old/new readout core collision, before elaborating the
draft. A combined read-only preflight is now checking the source modules together; the normal
module build and source-aware aggregate remain required afterward.

The first-loop adder still uses its raw coherent channel. Its authored `gidneyAddNoCarry`
contract remains a basis arithmetic row, so this work does not close that coherent use edge
or certify complete recursive consumption. Inline table and vent proofs also remain explicit
parts of the parent's implementation. No strict closure count or paper checkpoint increases.


## First-loop callee composition preflight passed, 2026-09-18

The read-only combined candidate now passes all 24 new clean gates, nine dependency
gates and eight contract-use gates, with no missing gates or forbidden proof constructs.
`window_of_rows` and `command_of_rows` use all four supplied contracts: copy, product,
coherent readout and release. `command_from_source` supplies the actual source-row proofs.
The range proof uses `Triple.marginal_range`, and the release/uncopy tail preserves the
retained marginal. The parent chain is gated against the old raw copy, product, readout,
release, window and whole-loop shortcuts.

Evidence and exact inlined providers are preserved in
`tmp/loop1-consumer-preflight6-checked/validation.json`. The preceding branch-sum repair
replaces a failed syntactic rewrite with an explicit finite-sum congruence; no mathematical
claim, source assertion, circuit or success bound changes.

This is a candidate proof-development check. Its normal modules and parsed-parent handoff
still require validation, and nothing from this first-loop draft is installed. The adder
still uses its coherent implementation channel rather than an authored coherent source
contract. Complete recursive closure, final paper outcomes and the strict closed-row count
remain uncertified. No paper checkpoint or completed-row count increases.


## Parsed first-loop parent handoff preflight passed, 2026-09-18

The candidate `HoareLoop1Contract.source_marginal` now connects the complete authored
`assumes` family to the complete authored `ensures` family through the four-contract
consumer chain. The existing `prepared`, `block` and actual `parsed_contract` wrappers
check with this handoff. Dependency gates require the new chain and exclude the old
whole-loop and window channel proofs from the parent's Block proof. Existing cell
consumers still read the parent's Block through `cells_of_block`.

Exact candidate inputs, all gate names and the successful log are archived in
`tmp/loop1-parent-preflight-checked/validation.json`. The source assertions, circuit,
table laws and outcome bounds are unchanged. This is a proof-composition improvement,
not a transcription or paper repair.

These modules are not yet installed and still require a normal source-aware aggregate
build and fresh census. The measured adder remains an explicit coherent source-use gap;
complete recursive closure and the final paper claims are not established. No closed-row
count or full-paper checkpoint is inferred from this candidate preflight.


## First-loop source consumers installed and aggregate-checked, 2026-09-18

The six new consumer modules and the revised parsed parent are installed. The first-loop
Block now consumes copy, product, coherent readout and release contracts through retained-state
composition. The aggregate gates exclude the old whole-loop shortcut from this parent proof.
The measured adder remains a coherent source-contract gap, so full recursive closure is open.
The checked source-aware aggregate, fresh census and unchanged post-install hashes are recorded
in `tmp/readout-canonical-migration/canonical-installation/validation.json`.
