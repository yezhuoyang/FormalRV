# Gidney2025 first-loop contract consumption — 2026-09-09

Historical composition checkpoint. The complete loop invariant and source contract are now recorded in
[GidneyLoop1Invariant_2026_09_09.md](GidneyLoop1Invariant_2026_09_09.md).

## Current continuation: three actual calls compose

The current endpoint is `HoareLoop1LookupAgreement.parsed_intended_update`.
For each executed first-loop iteration it lowers the actual adjacent lookup, shifted
adder and X-readout statements and proves the intended arithmetic update modulo `2^D`,
with the operand and carry rails cleared. Its input explicitly includes the lookup
address/clean workspace, initial accumulator, clean carries and fresh records. The
parent source guard supplies all admission facts and the table law. There is no
assumed callee correctness or assumed state handoff in this endpoint.

```text
parsed lookup source Block (all coherent amplitudes)
  → select actual packed basis amplitude
  → shared coherent-row-to-cell support rule
  → actual lookup output + preserved accumulator/carries/fresh records
  → actual shifted adder source input
  → actual readout source input
  → modular sum + clean operand and carry rails

gLoop1.requires table law
  → maintained lookupVal and lookup1 evaluators
  → the modular sum is the intended arithmetic window update
```

### Proof ownership and boundaries

| Module / theorem | Checked result |
|---|---|
| `HoareCascadeContract.block` / `parsed_call_contract` | Universal coherent original `cxCascade` row and binding to the parsed gadget/call. All ten interpretation pins are internal. |
| `HoareLoop1CopyContract.copy_contract_at_iteration` | Both real copy calls, including the final clipped width, have the source contract with their guards discharged. |
| `QParamSpec.Hoare.CoherentCells.cellStep_of_coherent_blockAt` | Logical adapter consuming a coherent source row at a basis amplitude, then reusing the Kraus support theorem for arbitrary matrices. |
| `HoareLookupCells.source_cells` | Actual lookup input/output cells obtained from the coherent source row. Its generic row premise is supplied by the proved source Block at the caller. |
| `HoareLoop1LookupContract.lookup_cells_at_iteration` | Source-bound cell contract for every executed lookup. |
| `HoareLoop1LookupAdderReadout.parsed_triple` | Three actual calls compose with `Triple.seq` and `Triple.frame`; both intermediate state handoffs are proved. |
| `HoareLoop1LookupAgreement.parsed_intended_update` | The segment adds the intended arithmetic lookup from the parent's source table requirement. |

The shared `parentEnv` now includes every `gLoop1` parameter in source order. Its
iteration context binds `j` once. `LoopLayout` also carries exponent coverage and
the final-window bound. Existing lookup/adder/readout proofs use this same environment.
This prepares the whole-body connection; it does not itself prove the loop invariant
or the lowering of a surrounding `gLoop1` call.

### Validation

**`Audit.Hoare` passed 4,493 jobs, exit 0**, in `g25-loop1-lookup-chain-aggregate-1.log` with
`LEAN_NUM_THREADS=4`. All 36 code/source hashes match `g25-loop1-lookup-chain-validation-inputs.json` after
the build. All five tracked paper `.prog` hashes match the preceding successful
fresh-source validation. No source reader refresh was needed. The aggregate includes
the unchanged GE2021 and CainXu canonical endpoints and all new dependency gates.
LSP checks also accepted the new source and logical adapter proofs during development;
the aggregate result is the final integrated evidence.

Source inventory is unchanged: GE2021 33/0, CainXu2026 50/25, Gidney2025 50/22
(reachable gadgets / missing source rows). This pass proves one additional universal
source contract (`cxCascade`) and more caller use; source presence is a separate count.

### Additional design findings

| Finding | Resolution / remaining action |
|---|---|
| The cascade's prepared proof required callers to provide ten independent interpreter pins. | Derive them in one source context using the existing band and recursive XOR evaluation lemmas. Reuse the maintained circuit action. |
| The old gate-matrix proof requires positive ambient dimension, but the parsed row admits an empty cascade at dimension zero. | Prove the actual empty command is `skip` and its two source vectors agree. No extra source precondition was added. |
| Cascade lowering was restricted to an empty array environment. | Generalize the maintained lowering lemmas with an optional default array argument. Existing callers retain their original syntax. |
| The segment environment omitted `m`, `expBase` and `W1`. | Use one complete parent parameter environment and derive the window bounds with `LoopLayout`. |
| Coherent marginal equality and fixed-cell support have different normalization behavior. | Select a normalized basis amplitude, consume the actual Block on every admitted basis state, recover support by positivity, then apply the existing Kraus support rule. No new semantics or basis-to-coherence shortcut. |
| Lookup's output alone does not initialize the adder's fresh records or preserve the accumulator. | Prove command locality on all retained rails and record sub-bands, then use the canonical frame and sequence rules. |
| The executed table fold and intended arithmetic recurrence use different evaluators and fuel budgets. | Reuse both evaluator proofs at one sufficient fuel, then consume the parsed equality. No table-equality hypothesis escapes separately. |
| `SProp'.cmp` compares via `toI`. | Prove both table values are natural casts before extracting their equality. Do not treat the source comparison as arbitrary complex equality. |

### Remaining work

All five first-loop call sites now have admitted callee contracts. **Only the three
adjacent lookup/adder/readout calls are connected by proved state handoffs.** The
whole first-loop source row still needs the initial/final copy handoffs, retained
exponent/address/product/future-record assertions, the complete loop lowering and
invariant, and the existing `pyLoop1` evaluator at the final source writer.

Fixed-operand support does not certify the relative phases across different operand
binders needed by the full coherent prime/tail chain. The Gidney2025 outcome,
top-level table/`ehLogD` connection, QFT/success argument and complete recursive
source coverage/use remain open. The previously recorded `gLoop2Step` fresh-record
concern still needs an actual dirty-record audit before changing its source contract.

No `.prog`, `.qppm`, `.sysprog`, compiler or basic semantic definition was changed
in this continuation. Existing used implementation proofs remain the backbone.

## Historical checkpoint: adder/readout pair

The remainder records the preceding successful 4,487-job pair checkpoint. Its
remaining-gap descriptions are historical; the current boundaries are above.

This continuation keeps the `.prog` sources unchanged. It connects the already declared
adder and readout rows to their actual first-loop calls and state handoffs. The complete
Gidney2025 outcome and recursive inventory remain open.

## Completed proofs

- `HoareAddNoCarry.cells_contract_at` and `frame_contract_at` reuse the maintained shifted
  measured-adder channel, its arithmetic/cleanup proof, and the shared Kraus support rule.
  The original standalone proof is their offset-zero specialization.
- `HoareAddNoCarryPlacement.source_contract` reads the pinned source writers and places
  their data cells. Its `records_fixed` proof retains absolute physical record addresses.
  It establishes the complete original guard as well as the placed separation condition.
- `HoareLoop1AdderContract.adder_contract_at_iteration` lowers the actual parsed shifted
  call, evaluates its real arguments and consumes the source-bound arithmetic contract.
  Every required layout fact follows from the parent source guard.
- `record_partition` proves that lookup, adder and readout records exactly fill a trip.
  `readout_records_preserved` proves that the adder keeps the following readout band clean.
- `HoareReadoutContracts.mx_support` establishes reset support on arbitrary matrices
  whose physical records start clean, including coherent inputs and spectators. It reuses
  the existing reset theorem on all basis labels and the shared Kraus support rule.
  `mx_blockAt` now supplies the universal parsed pre/post contract, and the existing
  `mx_semantic` endpoint consumes it. Array-free lowering accepts arbitrary caller arrays.
- `HoareLoop1ReadoutContract.readout_contract_at_iteration` lowers the actual fourth
  statement and derives its complete source guard from the parent guard. It instantiates
  the universal parsed readout contract for every declared operand binder.
- `HoareLoop1AdderReadout.parsed_pair` pins the adjacent third and fourth source statements
  and composes their actual commands with `Triple.seq`. It consumes both parsed contracts;
  the adder's arithmetic output and preserved fresh records establish the readout's actual
  `assumes`. `HoareReadoutFrame.retained_frame` now retains the accumulator sum and clean
  carries through readout. The final assertion fixes all three data rails: read rail zero,
  target `(a + b) mod 2^D`, and carry rail zero.
- `HoareReadoutFrame.mx_frame` reuses `ResetFrameCells.satCells_frame_of_avoids` to preserve
  arbitrary fixed cells outside the actual readout data/record footprint. Its rail-specific
  specialization is consumed by the adjacent-pair proof.
- Shared `Hoare.Cells.satCells_append` combines the arithmetic support and record frame.
  `cellStep_of_blockAt` converts the parsed basis contract into the existing cell interface,
  completing the inverse of the already available `blockAt_of_cellStep` adapter.

The composed segment, for each admitted pair of fixed operands, is:

```mermaid
flowchart LR
  P["a, b, carries = 0<br/>adder and readout records = 0"]
  A["Parsed shifted<br/>gidneyAddNoCarry"]
  Q["a, sum, carries = 0<br/>readout records = 0"]
  R["Parsed mxDescending"]
  E["read = 0, target = sum<br/>carries = 0"]
  P --> A --> Q --> R --> E
```

Here `sum = (a + b) mod 2^D`. Both call guards follow from the parsed parent guard.
The middle assertion establishes the declared readout input; the final assertion
combines its declared output with the retained accumulator/carry frame. `Triple.seq`
joins these two actual commands.

## Validation

The final direct checks all exited 0, including clean-proof and actual-dependency gates:

- `g25-placed-adder-frame-check-2.log`
- `g25-loop1-adder-check-6.log`
- `g25-mx-universal-support-check-3.log`
- `g25-loop1-readout-check-2.log`
- `g25-cell-handoff-adapters-check-2.log`
- `g25-loop1-adder-readout-check-3.log`

The stronger accumulator/carry endpoint passed its isolated direct check in
`g25-adder-readout-framed-scratch-4.log`, exit 0, including the clean-proof and actual
sequence/frame dependency gates. Its promoted implementation passed the final
**`Audit.Hoare` aggregate: 4,487 jobs, exit 0**, in `g25-loop1-framed-aggregate-1.log`
(`LEAN_NUM_THREADS=4`). All 28 code/source hashes match
`g25-loop1-framed-validation-inputs.json`, and all five tracked paper source hashes
match the preceding successful fresh-source build. The final aggregate checks the
promoted module names, imports, strengthened endpoint and dependency gates together.

The earlier `g25-loop1-composition-aggregate-1.log` was stopped to promote the stronger
endpoint and reuse completed work with four workers. It was error-free when superseded,
but is a partial log, not a successful final build. The earlier direct pair check listed
above certified the weaker read-rail-only checkpoint.

All five tracked `.prog` hashes match the preceding successful fresh-source build, so
this continuation does not force another source-reader refresh. See `FullChainValidation.json`
for the final result. Source coverage is unchanged: GE2021 33/0, CainXu2026 50/25,
Gidney2025 50/22 (reachable gadgets / missing source rows).

## Review findings and decisions

| Finding | Action |
|---|---|
| The standalone source record assumption uses a physical `q` band, so shifting every writer band moves records incorrectly. | Keep the source unchanged. Place interpreted cells below the gadget's data footprint and prove that its record cells stay fixed. |
| The unshifted adder and new shifted proof would duplicate the arithmetic and mixture reasoning. | Use one shifted implementation and specialize it at offset zero. |
| A mixture-support projector proof duplicated an existing general lemma. | Reuse `SpecTripleMeasFrame.satCells_bandMix_iff`. |
| Lookup and adder caller admission would independently decode the same parent guard. | Extract `LoopLayout` once in `HoareLoop1LookupContract`; both callers consume it. |
| The adder's output omitted the following readout's fresh records. | Prove an explicit frame contract and derive the readout record partition from the parent guard. |
| Readout's universal quantum support was obscured by its physical-state semantic wrapper. | Prove `mx_support` and `mx_blockAt` through the existing reset proof; keep physical validity and the semantic wrapper. |
| Direct `change` through the recursive lowering failed to reduce its embed arm. | Rewrite the existing `Circ.toBaseCom` equation explicitly; the language and lowering are unchanged. |
| The existing parsed-basis/cell adapter only exposed one direction, obscuring consumption of a parsed readout contract. | Add its logical inverse in the same shared module and consume it in the actual sequence proof. |
| `SemanticProof.gDefs` and `ResourceProof.gDefs` independently parse the same source. | Pin their definitional equality at the handoff. Consolidating source-reader ownership remains a design improvement; no third reader was introduced. |
| A contract's fresh records and the arithmetic result have to hold on the same intermediate state. | Prove preservation explicitly, combine the assertions, and apply the canonical sequential rule. A guard proof alone is insufficient. |
| The segment's `callEnv` contains the variables used by lookup/adder/readout, but does not yet include `m` and `expBase`, which the two copies use. | The whole-loop proof must bind the complete parent environment and prove agreement with each segment environment. Extracting the statements alone does not close this parent connection. |
| `mxDescending` is lowered to an ascending loop over its strided wires. | The proof pins the implemented order. The name is misleading for review; consider a coordinated source/proof rename after checking all call sites. No rename is made here. |

The placement adapter maps the named interpreted source cells. It is not a generic injective
wire relabeling or a theorem conjugating arbitrary whole states; the maintained shifted
adder implementation supplies the actual channel proof independently.

## Remaining boundaries

The full five-statement loop invariant, lookup input/frame handoffs, frames for the
remaining rails, and coherent phase relationships across different operand binders are
not established by the fixed-operand adder row. Prime/tail phase handling, table binding,
QFT, the success bound and complete
recursive source coverage/consumption remain separate outstanding work. No claim is made
that source-row presence alone establishes a proof or that a caller guard proves its state input.

The next loop invariant can now consume the pair's modular sum and two clean rails.
It must also retain the exponent, address, product and future-record assertions, compose
the two copies and lookup, and connect the actual parent environment. Reuse the existing
`ComAvoids` frame rules for those untouched cells.

One additional source-contract audit remains: `gLoop2Step` declares only its three data
rails in `assumes`, while its body calls measured adders. Its `requires` separates and
bounds records, but does not initialize their state. Check the actual dirty-record action
before certifying this as a universal row, and propagate any justified fresh-record repair
through `gLoop2` and its parents. This is a concrete missing-input concern, not a proved
counterexample to that whole gadget or a claim against the published algorithm.

No `.qppm`, `.sysprog`, or compiler files were edited by this continuation.
