# Modular-exponentiation and readout continuation — 2026-09-08

Status: validated. `lake build FormalRV.Audit.Hoare` passed **4430 jobs, exit 0**, in `modexp-readout-aggregate-1.log`. All new clean-proof and dependency gates passed against the final source revision. The overall three-paper goal remains incomplete.

## Checked progress

- `HoareLoadedModExpWriters.inputWriter_ready` derives lookup, workspace, control and fresh-record admission from the actual parsed input writer, including arbitrary spectator words.
- `HoareLoadedModExpDischarge.parsed_row_from_top` proves the coherent parsed GE2021 modular-exponentiation row for arbitrary amplitude tables. It uses the existing full channel and writer-action owners; the full normalized measurement mixture is retained before the established forgetting adapter.
- `parsed_contract_from_top` closes every amplitude binder instance. Choosing the zero amplitude only obtains the common lowered command; each arbitrary amplitude instance is proved separately and identified by deterministic lowering.
- `HoareContractChain.canonical_program_semantic_row_from_proved_contracts` passes its direct Lean check. The former `C5`, arithmetic lowering and `hmodexp` arguments are removed. Preparation, modular exponentiation, IQFT and measurement contracts are all supplied. Its canonical source final state/outcome row remains restricted to the supported geometry and table laws in the parsed top guard.
- Direct endpoint log: `ge-contract-complete-check-1.log`, exit 0. Clean and dependency gates pass. This is not a recursive proof of every reachable gadget spec; final residue readout still enters that endpoint through locality.
- The shared `roLoop_word_contract` passes its targeted build (`readout-contract-build-1.log`, 3825 jobs, exit 0). It derives a universal support triple from the existing coherent readout loop and basis-pair support rule.

## Source defect and validated repair

GE2021 `readout` wrote the measured bit by conditionally flipping the physical record cell. The old source input left that cell arbitrary, so a dirty record flips the reported value and refutes the claimed classical postcondition and probability one. The old prepared-state proof hid this because all unnamed cells started at zero.

The shared `.prog` now names the record band as zero in `assumes`, bounds it by `dim`, and explicitly admits a natural nonempty width expression (`1 <= bits + gSep`). The existing positive register-width guard and all body/resource/output columns remain. Both canonical and draft targets inherit the repair. `Semantic.Readout` pins the new input and proves its prepared density is unchanged on the old zero background; the existing prepared adapters consume the new input.

`HoareReadoutDischarge` is now checked: source guard decoding, universal quantum/classical support, normalized probability-one semantics and all parsed binder instances. It uses the existing channel and shared support rules; no new basic semantics or correctness assumptions are introduced.

## Remaining requested work

- CainXu coherent modular-exponentiation implementation and recursive lookup/QCLA contracts remain open.
- Gidney2025 final outcome remains open. In particular deferred lookup phases must be corrected with the actual vent records across every prime, and pending correlated records must be represented by honest owning-scope contracts. The earlier pure intermediate contracts cannot be treated as established coherent actions.
- Gidney2025 implementation tables, the `ehLogD` connection and final success estimate remain open. No new claim about a defect in the author's algorithm follows from a defect in this translation.
- Full recursive gadget-contract coverage remains open in all three lanes. A proved outer source row is not proof that each internal source row has been independently discharged.
- `.qppm`, `.sysprog` and compiler work are outside this continuation.

## Dependency cleanup

The generic `roChain_comOK` lemma now lives beside the shared readout contract in `QParamSpec/Hoare/ReadoutContract.lean`. Both GE2021 and CainXu use that owner. `wordBandCells_support` extracts the existing record-projector argument from `wordBandCells_probability` for reuse by classical postconditions. No new semantics or duplicate channel induction was added.

## Intermediate build failures

- `readout-source-refresh-1.log`: 3744 jobs, exit 0; checked explicit record input and compatibility of the prepared adapters before the later natural-width guard clause.
- `readout-discharge-check-1.log`: exit 1; the source guard decoder passed, but the direct check reached two new shared declarations before their rebuilt objects were available. The counterexample also needed an explicit `outerOf` namespace import, now added.
- `readout-isolated-check-1.log`: exit 1 before proof elaboration. Prepending a partial FormalRV directory to LEAN_PATH shadows the whole package, so dependencies were not found. No isolated result is claimed.
- `readout-discharge-refresh-1.log`: exit 1 after fresh source and most dependencies rebuilt. Moving `roChain_comOK` changed an import while Lake retained the old dependency graph; the terminal owner was scheduled before the new shared object existed. The shared object subsequently built and passed both gates. A cleanly started follow-up build is required; no verifier rejection was bypassed.

- `readout-discharge-check-2.log` and `readout-discharge-check-3.log`: all source-contract gates passed; only the negative regression's equality between two definitionally equal `pureOf` aliases was unfinished. The final explicit `rfl` closes it.
- `readout-discharge-check-4.log`: exit 0. All guard, support, semantic, parsed-body/lowering and dirty-record counterexample gates pass with standard Lean axioms only.
- `modexp-readout-source-refresh.json` records all 24 affected Audit.Hoare source readers: 18 were invalidated before the targeted source refresh, and the remaining 6 were invalidated before the aggregate. No changed `.prog` reader relies solely on an old cache trace.

## Review notes for the next Gidney2025 changes

- Rechecked the local primary reference `Library/2505.15917/source/assets/gen/detailed_example_code.py`, lines 29, 83–96 and 122–125. It accumulates lookup vents through every prime and the final clearing pass, then applies the resulting phase per exponent window. The current source tail still uses the reset records and the prime-zero cube; this continuation does not claim that repair is implemented.
- `HoareVent.parsed_bound_call_correct` already proves the complete current parsed `ventCorrectAt` row for every admitted record/target binder assignment. Do not duplicate it from the older prepared-only adapter in `Semantic/VentCorrect.lean`. That existing basis-target row still cannot by itself justify the deferred coherent lookup phases.
- `HoareOutcomes.mzDescending_universal` and `mzDescending_local_assertions` already prove the reset loop's support behavior. The latter explicitly takes fresh-record support outside the parsed assumes. The canonical `mzDescending` and `mxDescending` specs still omit those physical zero records; their older prepared proofs must not be reported as universal source-contract discharge.
- The shared source readers cause broad rebuilds: even this readout contract repair rebuilds resource/lookup modules above `Resource.Chain`. The actual remaining reader inventory was computed before the final aggregate so already-invalidated readers did not need another blanket refresh. Preserve this evidence rather than claiming a normal cached Lake build reparses changed `.prog` files automatically.

## Final validation and exact scope

- `modexp-readout-aggregate-1.log`: **4430 jobs, exit 0**. It checks all added declarations, the new GE endpoint, the negative readout regression, the moved shared helper, and the maintained CainXu and Gidney2025 modules. No new `sorry`, custom axiom or native evaluator proof was introduced.
- `git diff --check` passes for the touched tracked code and source files. The new proof files satisfy the 100-column style limit.
- Final GE shared source SHA256: `7A790446C069EB3FB10ADD5CA9B0806BF0C431F9F1CDCC14BE2BD7B69266BC90`. The canonical and draft wrappers, CainXu source and Gidney2025 source hashes are unchanged; `FullChainValidation.json` records all five.
- The modexp discharge covers all amplitude instances at the actual program's supported parameter/table contexts. It does not yet decode every possible standalone `gModExpIdealLoaded.requires` context into a universal gadget Block. Count that boundary separately from the completed removal of the program endpoint's modexp assumption.
- The readout theorem is a universal source semantic row, including every admitted natural argument context and binder assignment. Its lowering is bound to the parsed gadget body. The canonical program endpoint still uses final-readout locality; this patch does not claim its outer chain consumes the new readout row instead.
- CainXu coherent modexp, Gidney2025's full outcome chain and complete recursive gadget-contract closure remain open. No Gidney2025 implementation or full-chain closure is counted in this continuation.
