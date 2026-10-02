# Shifted comparator call and fourth-loop handoff (2026-09-11)

Follow-up: [the placed parsed comparator contract](ComparatorPlacedBlock_2026_09_11.md) is now supplied at the actual fourth-loop call. The checkpoint below is historical.

**The actual fourth-loop comparator call has a proved coherent action, and its width,
separation and capacity come from the parsed parent spec. Audit.Hoare passes 4,601 jobs,
exit 0, with 1,176 frozen inputs.** The standalone comparator Block remains proved.
The preceding lookup supplies the comparator's fresh carries, flag and record cells.
The full incoming coherent operand family and enclosing conditional are still open.

Evidence: `tmp/comparator-placement-validation.json`, `tmp/comparator-placement-inputs.json`,
`tmp/comparator-placement-aggregate.log`. Every frozen hash and the exact import closure match
after the build. The comparator modules, new caller adapter and shared frame helper pass
44 clean-proof checks and 16 dependency gates. The five canonical `.prog` hashes did not change;
the prior 37-reader source refresh remains applicable. No `.qppm` file was edited.

## Concrete closures

- `HoareCompareSweep.prefix_inverse_pair`, `compare_pair` and `compare_family` now quantify over
  a caller offset. Qubits move by `off`; records stay at `cb + k`. They prove the measured
  inverse and correct overflow phase for arbitrary finite amplitude families, including all
  off-diagonal entries and arbitrary spectator labels.
- `HoareCompareSource.call_lower` binds the existing command to the actual parsed gadget, with
  evaluated arguments, arbitrary elaboration/lowering environments, arbitrary array environment,
  any offset, and fuel `G + 16`. `parsed_lower` remains the standalone specialization. The
  existing full `HoareCompareContract.block` and `parsed_contract` still pass.
- `HoareLoop4Compare.statement` extracts the comparator from the actual `gLoop4Step` body.
  `source_shape` checks that it is the shifted call to the parsed comparator row's unit.
  `lower` lowers that exact call at fuel `G + 17`, including its embedding.
- `geometry` derives width, quantum/record separation and the whole record interval's fit from
  `StepGuard`. `callee_requires` proves the parsed comparator guard in the actual argument
  context. `parsed_family` consumes the parent source guard and the generalized implementation
  to prove this call's coherent action; it explicitly retains an incoming-family premise.
- `lookup_supplies_fresh` consumes the preceding lookup's parsed, framed contract. Using the
  canonical consequence rule, it derives the fresh comparator carries, flag and all records.
  These cells are taken from the retained parent frame, not introduced as extra assumptions.

No additional complete gadget or source row is counted in this continuation. The work strengthens
reuse of the already-proved comparator and closes specific caller obligations. Missing rows remain
Gidney2025 5 / CainXu2026 21 / GE2021 0. Presence is not semantic discharge or recursive use.

The new placed-call endpoint is a source-bound channel theorem with an explicit incoming-family
premise. It does not yet consume a transported `gCmpReq` Block on the parent's correlated state.
The standalone Block and its actual parsed assertion interpretation remain checked separately.

## Proof structure and review findings

1. **Identity-only proof interfaces obstruct actual callers.** The previous source adapter fixed
   offset zero, named arguments, empty arrays and one fuel. Both real comparator callers are
   shifted. The same proof is now parameterized; the old zero-offset inverse is not retained
   as a duplicate implementation. The mathematical carry/overflow theorem remains unchanged.
2. **Measurement placement needs two address conventions.** Applying a uniform wire shift to
   records would change the program. The generalized inverse and source lowering keep `cb+k`
   absolute throughout. The old general channel relabeling theorem only covers straight-line
   circuits, so it cannot discharge this measured comparator. Maintained gate shifts and the
   existing AND-release pair theorem suffice without introducing channel semantics.
3. **Split the large proof by responsibility.** The descending inverse now lives in
   `HoareCompareInverse.lean`; phase/arithmetic and finite families stay in `HoareCompareSweep`.
   The declarations retain the `HoareCompareSweep` namespace across these two files. Source
   lowering, parsed assertion interpretation, full Block and parent use stay separate.
   The numerical regression uses the same `compareCell` at offset zero.
4. **A record-start bound is insufficient.** The caller now proves
   `nextBase + (f+1) <= cb + stepSize`, rather than only `nextBase <= cb + stepSize`.
   That makes every fresh comparator record available and in dimension.
5. **Guard, scratch handoff and coherent operand handoff are distinct.** Fresh cell support
   does not prove the incoming coherent amplitude family. The new theorem does not turn
   per-operand basis-support arithmetic into a coherent channel claim. Its remaining premise
   is explicit, and this report does not count the enclosing branch or full step as closed.
6. **Canonical source binding is checked.** Caller extraction has a definitional shape proof;
   it cannot silently select `skip` if the source body changes. Dependency gates require the
   caller proof to cite that source binding, the shared parsed lowering, the parent guard,
   the coherent implementation, and the earlier lookup contract where relevant.
7. **Name the reverse caller precisely.** The other comparator call is in `gUnloop3Step`,
   not `gLoop3Step`. The latter's support chain is already checked and contains no comparator.
   Conflating these names would send another agent back through completed forward-loop work.

## Remaining work

The next substantive task is to derive the comparator's coherent operand family from the
conditional lookup, carrying its correlations with the wrap record, address, accumulator and
spectator registers. Interpret the placed parsed assumes/ensures and consume the callee Block.
Then compose comparison, X-readout, phase corrections and releases through
the canonical conditional/sequence rules and complete the fourth-step invariant. This is more
than the fresh-cell handoff proved here.

The generic offset proof is also ready for `gUnloop3Step`'s call at `helpBase`, but its actual
caller extraction, guard and full state handoff have not been supplied here. Complete recursive
contract coverage/use and Gidney2025's coherent outcome remain open. CainXu and GE2021 endpoints
remain checked by the aggregate; their complete recursive coverage/use is not newly claimed.
No new claim about a defect in a published paper follows from this interface refactor.
