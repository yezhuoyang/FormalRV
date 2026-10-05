# Contract dependencies before gadget implementations

The user's required order is: prove that the actual parsed gadget contracts compose
to each canonical `.prog` program's final semantic row, then discharge the remaining
gadget contracts. The all-gadget milestone is **not yet achieved**. This continuation
changes proof interfaces and audit checks, and proves no new gadget implementation.
It changes no `.prog`, `.qppm`, grammar, evaluator, or basic semantic definition.

## Actual composition changes

GE2021's `HoarePreparationChain.PreparationRows` contains exactly three source-row
obligations at the two coset calls' and Hadamards call's actual formal contexts.
`preparation_from_top_contracts` derives their admission guards from the top source
and consumes each field through the existing coherent preparation and Hoare sequence
rules. `preparation_rows_from_top` is the separate implementation-discharge adapter.
`preparation_from_top` remains a compatibility wrapper over those two functions.

`HoareModExpPreparationHandoff.parsed_prefix_from_contract` now requires those rows.
The measured final endpoint in `HoareContractChainMeasured` propagates them as explicit
hypotheses, alongside the loaded-modexp, coherent-IQFT and exponent-measurement rows.
The endpoint still derives the actual canonical top `SemanticAt`, including `ensures`,
the nonzero good-event probability at least 1/16 and physical-state validity. It does
not assume the final outcome, a handoff equality, or an arbitrary prefix triple.
Its dependency exclusions now forbid the preparation implementation row proofs too.

The older `parsed_program_from_contracts` and
`canonical_program_semantic_row_from_contracts` endpoints were removed. They
duplicated the whole-program proof while bypassing the exponent-measurement row
and discharging preparation internally. `HoareContractChain.lean` now contains
shared handoffs and final-row interpretation only; `HoareContractChainMeasured`
owns the single maintained conditional whole-program consumer. The independent
implementation correctness theorem is retained and forbidden by the consumer's gate.

This accounts for **six of seven gadget call sites**, not all gadgets. The fresh
parser census identified the last statement as a `readout` gadget call; its frame
and trace facts still come from the lowered command. Its separate work-record
outcome is not read by the top's exponent-only event. Do not add an unused `readout`
row hypothesis merely to inflate coverage. Recursive composition inside the large
arithmetic and preparation gadgets is also not supplied by this endpoint.

CainXu's `iqft_program_stage_lower` now establishes only the actual statement's
lowering. The parsed `HoareModExpIQFT.parsed_modexp_iqft` consumer takes both actual
modexp and IQFT rows; it no longer proves IQFT internally. Its dependency gate
forbids `iqft_program_stage`, `iqft_correct`, and GE's `gIdealIQFT_correct`.
The existing retained-state handoff, formal argument rebinding and `Triple.seq`
are unchanged. This remains a statement-5/6 pair, starting at modexp's prepared
input. It is not a theorem from the program's initial state. The complete callee
guard and the program's preparation and terminal-outcome handoffs remain open.

## Checks that prevent misleading closure reports

`Verifier/ContractGate.lean` supplements the existing constant-dependency gate with
`#contract_uses theorem [hypotheses]`. It inspects the proof value after eliminating
local lets and rejects named row hypotheses that are unused. Negative controls
cover an unused parameter and an unused local let. It is used at the GE preparation,
prefix and final composition layers and at both CainXu pair consumers. The GE
preparation gate additionally cites all three structure projections.

This is a necessary syntactic check, not a proof of logical necessity. A hypothesis
can still be forwarded to a helper that ignores it or used in a dead branch. Each
consumer must therefore be reviewed and gated, and implementation exclusions remain
necessary. Source coverage, binder/argument binding, implication handoffs and coherent
frames are separate requirements. Passing either gate does not replace those proofs.

`scripts/surveys/SurveyPaperContracts.lean` reads all three canonical sources with the same
`SourceLoad.loadProg`, `parseChecked` and `parseSpecFile` used by the maintained proof
bindings. It follows calls under loops, branches and reversed calls recursively,
including `use` files, and reports missing state columns and amplitude binders.
`RecursiveContractCoverage.json` records all edges, not just a manually selected list.

The former Python surveys independently parsed raw source with regex, ignored `use`,
and classified theorem headers containing `specTriple Req` as proofs even when that
occurrence was a hypothesis. Their "non-blocking" policy also stopped at proved
parents, contrary to the user's current recursive requirement. Both entry points
now use the single Lean census; they no longer advertise heuristic proof status.

| Program | Reachable gadgets (excluding program) | Missing specs |
|---|---:|---:|
| `ge2021Ideal` | 33 | 0 |
| `cainxu2026` | 50 | 29 |
| `gidney2025` | 50 | 25 |

Zero missing source specs is only an inventory result. It does not mean the rows
are true, coherent enough for their callers, or recursively composed.

## Remaining work, in the required order

1. CainXu: promote the preparation interfaces to preserve the actual caller's
   coherent spectators; compose preparation into modexp; derive the full callee
   guards; identify the modexp post-vector with the arithmetic reference; consume
   terminal measurement and derive the source's final good-event bound.
2. Gidney2025: repair the canonical coherent accumulator contract, add the missing
   `gPrimes` interface and a QFT measurement contract applicable to coherent input.
   The current cleanup-only modexp and basis-uniform QFT rows do not specify the
   distribution needed by the top outcome. Validate the proposed draft against the
   actual bodies before promoting it. Put every table/CRT/approximation premise in
   the canonical `.prog`; do not assume an external final-distribution theorem as
   a substitute for this chain.
3. For all three: descend through every actual caller/callee edge. Reuse existing
   sequence, loop invariant, consequence, locality, finite-family and measuring-row
   rules. Write missing meaningful source interfaces before proving their bodies.
   Keep `readout`'s current implementation/locality boundary explicit.
4. Only after the conditional source path is established, close the remaining
   gadget implementations using the existing semantic backbone.

The source guard is not yet known sufficient for standalone GE/Cain exponent
measurement record capacity: the row omits an explicit `cb+n <= dim` condition,
although the program caller provides the bound. This previously recorded audit
item remains open; this continuation does not assert a new counterexample.

## Validation

The first interface build passed 3884 jobs. The revised final/pair consumers passed
4066 jobs; adding contract-use checks passed 4067 jobs. Negative contract-use controls
were rejected as expected. The checked source census ran successfully and its
`--require-specs` mode returned exit 1 for the documented source holes.

The aggregate build and exact source hashes are recorded in
`ContractDependencyValidation.json`; `contract-dependency-aggregate-build.log` is
the full build log. The prior `PaperContractValidation.json` and source semantic
checkpoint remain historical snapshots rather than being overwritten.
