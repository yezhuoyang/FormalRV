# Third-loop call admission and modular table encoding

This continuation concerns `Gidney2025/Gidney2025.prog`. It repairs the outer
`gLoop3` interface and connects its executed `gLoop3Step` call to the existing
full step contract, including its intended modular update from the parsed table
law. The complete outer invariant and coherent program outcome
remain open. No new gadget source row or complete gadget implementation is
counted by this continuation.

## Source findings and repair

1. **Unconstrained executed tables.** The old outer row claimed
   `powMod(gpAt(i), dlog, pAt(i))` while placing no condition on the `Tanf` cubes
   actually read by the circuit. Its guard now explicitly binds the initial
   lookup to `lookup3cVal` and every executed `(j,k,address)` lookup to the
   encoding of `lookup3aVal` consumed by the existing adder.
2. **Missing initialized helper.** The old assumes supplied neither the helper
   value nor its adder/flag workspace. The new assumes explicitly owns the full
   zero helper interval. It also owns the full zero residue interval, including
   the arithmetic rails and any high padding.
3. **Missing fresh records and separation.** The new assumes owns all local
   scratch/readout records and persistent wrap slots. The guard puts persistent
   slots after the entire local interval. Each executed step receives a distinct
   local subinterval and its own persistent slot; no callee separation premise
   is silently inherited from a resource-count equality.
4. **Fixed-width windows exceeded declared storage.** A ceiling window can
   extend beyond the logical value width. The `.prog` keeps its existing
   fixed-width copies and now explicitly owns sufficient zero padding, with
   `W3a*w3 ≤ D` and `resBase + 3*(W3b*w3) ≤ helpBase`. This does not restrict the
   residue width to a multiple of the window size. Higher callers must still
   establish this ownership.
5. **Sign convention and zero entry.** The author's local reference
   `Library/2505.15917/software/gidney2025-code/assets/gen/detailed_example_code.py` subtracts
   table3a. Its `_precompute_table3.py` defines that table as the modular negative
   of the positive product. The actual measured adder in this `.prog` adds a
   word, so the guard requires the two's complement of that modular-negative
   word: `(2^(ell+1) - ((modulus - contribution) % modulus)) % 2^(ell+1)`.
   Encoding a zero contribution as `-modulus` instead would change its wrap
   history. The new arithmetic theorem handles zero explicitly.

These are findings about this formal transcription and its proof interface.
They do not establish a defect in the author's paper or reference implementation.
The local reference helped identify the intended padding, initialization and
sign convention.

The checked parser comparison preserves every gadget/program body, parameter
list, declared width, record width and numeric definition. The source change is
confined to the `gLoop3` guard and input writer. Its final ensures, outcomes and
resource columns are unchanged. The exact pre-edit source is backed up under
`C:/Users/yezhu/.codex/scratch/formalrv-loop3-outer/`.

## Proof owners and scope

- `HoareLoop3Layout.layout_of_requires` decodes the actual parsed outer guard.
  `step_records` partitions the real local and persistent record addresses;
  `step_requires` derives the entire parsed child guard at every executed index.
- `HoareLoop3StepCall.call_lower` evaluates all thirteen actual arguments through
  the existing QParam call rule. It reuses existing cascade, lookup, subtraction,
  readout and add-back lowering facts, including placed arithmetic. It introduces
  no new circuit semantics.
- `HoareLoop3StepUse.parsed_contract` extracts the call from the parsed outer
  body, proves its argument values, derives its guard from the outer source row,
  and consumes `HoareLoop3StepContract.blockAt`. Step correctness and child guard
  are not hypotheses of this endpoint. Operand bounds are explicit. Its Hoare
  precondition is the actual child assumes; the outer invariant still has to
  supply that precondition and carry the result onward.
- `HoareLoop3ModularValue.positive_contribution` proves that the already verified
  add-back arithmetic, applied to the required table encoding, yields
  `(b + contribution) % modulus` for bounded residues.
- `HoareLoop3TableAgreement.table_agreement` extracts the actual quantified
  source clause, evaluates both sides using the maintained ANF and lookup3a
  proofs, and proves the executed table encoding. `intended_result` identifies
  the computed value. `parsed_modular_step` consumes the actual call's proved
  source Block via the shared `cellStep_of_blockAt` interface and the existing
  source-writer membership proofs. It proves the complete fixed-operand step
  state update with the intended modular contribution. No table-agreement,
  step-correctness or step-admission hypothesis remains in that endpoint.

## Remaining work and design notes

1. Establish the complete outer input writer, initial lookup and copied-address
   handoffs. Build inner and outer invariants retaining all arithmetic rails,
   high padding, and future local/persistent records. Apply the existing canonical
   range rule to actual execution, and consume the swap/readout contracts.
2. Use `parsed_modular_step` in those invariants and connect its positive
   contribution to the existing round/outer powering lemmas. The initial
   lookup3c call still needs its state handoff and source table bridge. Then
   discharge the original `gLoop3` ensures.
3. Discharge the repaired ownership and table requirements at higher callers.
   Local admission does not establish the full program chain.
4. Track off-diagonal coherence and measurement-record correlations through the
   prime/tail path. The step support contract at fixed binder values does not
   prove the final coherent Shor outcome.
5. Source-presence coverage still has five missing Gidney rows and twenty-two
   missing CainXu rows. Presence is distinct from implementation closure and
   actual caller use. This checkpoint does not establish the half-gadget target.
6. The old long comment next to `mzDescending` still says neither third-loop
   assumes initializes its helper. That historical statement is now stale for
   `gLoop3`; its suggested whole-chain cleanup is not yet proved. Keep the two
   final reset calls until their removal and higher caller preconditions are
   justified. Resource-count optimization is a separate remaining change.
7. Concrete lowering is now available for both an open gadget body and its
   literal call instantiation. Their short structural traversals share all leaf
   lowerings but still duplicate sequence traversal. A later refactor may factor
   that traversal while preserving existing theorem interfaces. Re-proving
   underlying quantum semantics would be unnecessary.

## Validation

The final aggregate passes **4,557 jobs**, exit 0, in
`loop3-outer-aggregate-check-2.log`. The admission aggregate passed **4,556 jobs**
after refreshing all **36 reachable Gidney source readers**. The complete modular
call endpoint passes **4,018 jobs** in `loop3-outer-table-check-2.log`; its earlier
admission endpoint passes **4,017 jobs** in `loop3-outer-contract-check-7.log`.

All **79** selected frozen proof/source inputs match
`loop3-outer-validation-inputs.json`. The only changed prior frozen inputs are
the canonical Gidney `.prog` and the aggregate import file. The five new proof
modules pass the clean/dependency gates, contain no admitted proofs, custom
axioms or native decision shortcuts, and fit the 100-column style. The shared
semantic backbone and earlier public theorem signatures are preserved.

The fresh checked-parser survey passes and matches the maintained inventory:
GE2021 **33 / 0**, CainXu **50 / 22**, Gidney2025 **50 / 5** (reachable gadgets /
missing source rows). Source preservation was checked in
`loop3-outer-source-preservation.log`; all source text outside `gLoop3` and its
original final guarantee/resource columns was also compared exactly after
newline normalization.

See `loop3-outer-validation-status.json` and `loop3StepUse` in
[FullChainValidation.json](FullChainValidation.json). Earlier dated objects in
that manifest are historical snapshots, not current gap counts.
