# General lookup and shared power-product contracts — 2026-09-09

## Validated result

`lake --no-cache build FormalRV.Audit.Hoare` passed, exit 0, **4,472 jobs**, in
`lookup-contract-final-aggregate-2.log` at the Lake root. The previous intermediate
aggregate passed 4,470 jobs in `lookup-contract-final-aggregate-1.log`.
All six new Lean modules are included through `Audit.Hoare`; their clean-proof and
dependency gates pass. The five audited `.prog` hashes still match
`FullChainValidation.json`. This continuation edits no `.prog` or `.qppm` files.

## Closed: general CainXu lookup locality

`CainXu2026.HoareLookupContract.parsed_block` proves the actual `cxLaRunwayAt`
source row as a guarded universal `Block`. Its result includes lowering of the
actual 15-argument parsed call, and handles all amplitude binders and every piece
count admitted by the source. Numeric and table conditions still come from the
actual `requires`; neither a callee-correctness nor a locality premise is assumed.

The proof is split by responsibility:

- `HoareLookupSupport`: recursive QROM, QCLA carry-tree, masked CZ loop, and both
  power-product release loops avoid every wire outside their stated bands.
  Record bounds include all QROM and release records, not just the W data reads.
- `HoareLookupWires`: the parsed two-sum ket names exactly those bands. Both sums
  are nonempty, their binder updates preserve all physical parameters, and the
  output wire set is contained in the input wire set.
- `QParamSpec/Hoare/PreparedFrame`: the existing reset semantics and finite basis
  expansion prove reset idempotence and absorption. `block_of_forget_comm` and
  `block_of_avoids` then lift a prepared coherent row to the canonical local triple.
- `HoareLookupContract`: the locality proof applies to a command channel-equal to
  the actual lowered call. It consumes the previously checked general prepared
  row and discharges the shared promotion rule.

The older `HoareLookupGeneralSource.parsed_prepared` remains a useful internal
proof dependency. Use `HoareLookupContract.parsed_block` for the stronger public
source contract. No quantum evaluator, assertion meaning, or arithmetic semantics
was added or changed.

## Closed: universal power-product rows in all three papers

`GidneyEkera2021/HoarePowerProductContract.lean` proves the universal parsed
`powerProduct` row by reusing `HoarePowerProductCoh.whole_pair`, `action_bands`,
and the shared `triple_of_pair_support`. It interprets the source input cells and
the selected output cell, derives layout from `requires`, and keeps both numeric
binders inside their own evaluated bounds.

`Audit/HoarePowerProductContracts.lean` transports that same proof to
`Gidney2025.HoarePowerProductContract.parsed_block` and
`CainXu2026.HoarePowerProductContract.parsed_block`. Each adapter checks the actual
parsed source columns, relevant definitions, guard meaning, and call lowering.
All three retain arbitrary array and lowering environments. The implementation
is proved once, not copied across papers.

This continuation strengthens two gadget families: general lookup in CainXu,
and power-product computation at three paper-specific source rows. No new source
row was declared, so the recursive coverage inventory is unchanged.

## Review findings and limits

1. **Prepared-state promotion was a real proof-interface gap, now closed for
   general lookup.** Naming a coherent ket implicitly zeroes unnamed wires in a
   prepared row. The universal contract requires a separate frame argument;
   simply renaming `PreparedAt` to `BlockAt` would be unsound.
2. **Discard sets change after release.** The output omits measurement records
   named by the input. Reset commutation alone was insufficient; absorption of
   the smaller discard set into the larger one supplies the missing step.
3. **Recursive footprints must include record history.** Checking just the
   arithmetic registers would miss dependencies in QROM and release conditionals.
   The new footprint covers the authored total record budget.
4. **Basis-indexed source rows still have limited expressive strength.** The
   universal `powerProduct` row proves its actual selected-bit postcondition for
   every fixed input address, including arbitrary spectator states. It does not
   turn that basis-indexed specification into a relative-phase specification
   across addresses. The existing pair implementation proof is stronger; a
   compositional coherent caller must retain that distinction. The same warning
   applies to the inherited fixed-basis `maskedPhaseFlips` row.
5. **A proved standalone row is not complete recursive composition.** The new
   lookup theorem is integrated into the audit build. Existing loaded arithmetic
   still uses its coherent channel proof. No artificial dependency on an unused
   source theorem was inserted into an endpoint to claim recursive closure.
6. **Historical status was misleading.** The design-review README still called
   the September 6 checkpoint current and said CainXu's outcome was open. It now
   points to this checkpoint and distinguishes the proved canonical endpoints
   from open recursive and standalone obligations.

## Remaining work

- **Gidney2025 outcome implementation:** saved X-release masks, all-pass vent-phase
  accumulation, missing compute-time unloop phases, coherent intermediate rows,
  table/ehLogD conditions, capacity and approximation/success estimates remain
  unresolved. These are repository translation/proof issues; this continuation
  does not establish an error in the published paper.
- **Recursive source coverage and discharge:** unchanged checked inventory from
  the preceding source checkpoint is GE2021 33 reachable / 0 missing source rows,
  CainXu 50 / 25, Gidney2025 50 / 23. Presence is not implementation closure, and
  implementation closure is not a proof that every caller consumes that row.
- **Coherent interfaces:** strengthen and consume phase-sensitive recursive rows;
  do not infer relative-phase correctness from basis-state density assertions.
- **Standalone CainXu modular exponentiation:** its broader own guard still has
  a separate obligation beyond the already proved canonical program call.

The canonical CainXu and GE2021 semantic endpoints retain zero callee-correctness
hypotheses and their previously documented source requirements and success bound.
All three complete recursive paper chains are **not** yet proved.
