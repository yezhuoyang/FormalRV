# CainXu lookup composition — continuation of 2026-09-08

Target: the canonical Audit `.prog` sources. Full CainXu modular exponentiation,
Gidney2025's outcome chain and recursive gadget coverage remain open. This continuation
does not change `.qppm` or introduce a new circuit evaluator.

## Shared proof ownership

`HoareLookupAddCoh.single_piece_lookup_channel` exposes the existing GE lookup-output
calculation. GE's complete lookup/add/unlookup proof now consumes this lemma instead of
retaining a second inline copy. It describes the coherent loaded word together with
all measurement records. The direct proof and the refactored GE consumer pass.

`Semantic.SegCohTransport.segB_elab_eq_of_steps` factors the existing recursive QROM
elaboration induction over a parsed body and its zero/successor equations. The original
GE theorem retains its signature and delegates to this shared proof. CainXu supplies
its own source equations, including its differently named `ctrlIdx` parameter.
No new QROM semantic induction is introduced. The shared proof passes its direct check.

## Intermediate scratch is now explicit

`HoareLookupRunway.replacement_after_lookup` proves the QCLA/ripple equality at the
actual shared lookup output, including the lookup measurement mixture. It derives:

- the complete parsed QCLA runway guard from physical geometry;
- clean QCLA scratch because the lookup target lies strictly below that scratch;
- zero runway carry from the loaded word bound and `W <= n`;
- preservation of both facts through prior record flips.

This proof reuses the previously proved `parsed_replacement_with_records`. It passes
`cx-lookup-runway-check-3.log`; earlier namespace and source-fuel errors are superseded.

## Caller array environment

The old QCLA lowering is specialized to `aenv = []`, although the circuit reads no
arrays. That interface prevented its use inside a table-reading parent. Re-proving
the whole QCLA tree at arbitrary arrays would duplicate the semantic backbone.
`GroundArrays.ground_toBaseCom_arrays` instead proves that existing density lowering
does not depend on arrays after every index is a literal. `HoareRunwayLowering`
combines this with the existing source groundness certificate and the original lowering.
The array congruence passes `ground-arrays-check-4.log`.

## Source prefix binding and remaining work

`HoareLookupLowering` extracts the actual `unaryQROMSegCoh` body and uses the shared
elaboration induction. The intermediate prefix-only proof passed its source and
dependency checks (`cx-lookup-prefix-check-2.log`). After the complete `HoareLookupChain`
proof superseded it, `HoareLookupPrefix.lean` was removed. A source search confirmed
the full-chain module was its only importer; that module now imports the component
owners directly. There is no retained second prefix proof path.

The next CX integration is `cxLaAt`, multiply-add, multiplication and modexp loops
with the QCLA scratch invariant. The complete deferred unlookup is now checked below.
The existing GE unlookup computes power products before its measurement/phase loop;
the CX source measures the lookup word before power-product computation and groups
its conditional phase/reset operations afterwards. Their coherent equivalence must
be proved with disjointness and the existing measurement/fold rules, not assumed from
their intended common purpose. The older deferral results using the measured position
as its own record must not be silently substituted for these explicit physical records.

## Complete deferred channel and actual source calls

`MeasuredOrder` derives disjoint-wire commutation from the existing `ComAvoids` frame.
It covers the actual physical `writeCell`, its preceding H, and masked CZ grids. Its
two-sweep rule is a specialization of the existing three-sweep theorem, not a new
measurement semantics. `HoarePowerProductFrame` derives the footprint of the existing
power-product tree and transports the actual CX source call to that tree.

`HoareDeferredUnlookup.phaseFixup_channel` moves both power-product computations before
the measurement sweep, then fuses measurement and correction/reset sweeps. It is an
equality on arbitrary density matrices. The proof uses distinct lookup positions,
disjoint product/address bands, and separate record indices; it makes no coherence or
clean-state assumption. This equality passes the clean and dependency gates.

`HoareDeferredLowering.parsed_unlookup_channel` binds that equality to the complete
parsed `cxUnlookup`, including actual `cxPhaseFixup`, masked-phase, power-product and
both release calls. The proof preserves all explicit records. The direct source-body
equations and existing GE lowerings replace any assumed implementation equality.
The build passes 3,879 jobs (`cx-deferred-lowering-build-3.log`).

`HoareLookupChain.parsed_single_piece_channel` now supplies the complete actual
`cxLaRunwayAt` channel: QROM, QCLA, and deferred unlookup. For `bits = gSep = pieceLen = n`,
`n > 2`, it coherently adds the addressed table value modulo `2^n`, restores every
original wire outside the accumulator (including QCLA scratch), and retains the exact
normalized mixture of fresh records. Its hypotheses are geometry, input values and
T/Tbar packing, not gadget correctness. The full QCLA Block is included in the result.
The theorem passes `cx-lookup-chain-check-2.log`, with five required dependencies and
one forbidden legacy dependency checked.

## Missing source contract made explicit

The canonical `CainXu2026.prog` now contains `spec cxLaRunwayAt`. The source row states
both coherent columns, the lookup table bound, ANF table relation, QCLA scratch,
physical separation, fresh record extent and existing resource formulas. The circuit
body and all existing rows are unchanged. The row retains the intended multiple-piece
operation through `runwayLookupAdd`; the implementation theorem currently proves the
single-piece specialization used by the existing top row. It does not silently replace
that general row with a single-piece claim.

The parsed row's presence and amplitude binder are checked. **The channel theorem is
not yet a `PreparedAt lookupReq`/`SemanticAt` discharge of that general row.** Writer
normalization, interpretation of the parsed guard, and the multiple-piece case remain
to be connected. Adding a source row is counted as source coverage, not as a completed
universal contract. The checked-parser census passes: CainXu has 50 reachable gadgets and 28 missing
source specs (previously 29), Gidney2025 has 50 and 23, and GE2021 has 33 and zero.

## Remaining work and validation

The top CX endpoint still assumes `cxModExp`. The original GE `CellReady` interface
has no QCLA scratch field; instantiating it with a universal cell theorem that ignores
that field would leave a real input obligation unproved.

That interface limitation is now addressed in its existing owner:
`HoareLoadedPass.pass_channel_of_cells_with_scratch` carries an explicit list of clean
scratch wires. They must lie outside the accumulator and below the record base. The
maintained accumulator-frame theorem preserves them through all arithmetic iterations,
and the fresh-record bounds preserve them through every earlier record branch. The old
GE theorem keeps its signature and invokes the shared theorem with an empty list; the
loop induction is not duplicated. The scratch rule and original consumers pass
`loaded-pass-scratch-check-2.log`.

`HoareLoadedArithmetic.copy_sandwich_channel` extracts the existing pair of address
copies and their inverse copies around a middle coherent update with fresh records.
The original GE loaded-cell theorem now invokes this shared proof. Both pass
`loaded-copy-shared-check-2.log`. These are reusable composition proofs, not additional
closed source gadgets.

`CainXu2026.HoareLoadedLookup` now supplies the actual `copyWindowTo` calls,
the complete `cxLaAt` body lowering, and its coherent `loadedAddAction` channel.
It derives the copied input's QCLA scratch and carry conditions and invokes the
shared sandwich theorem. `cx-loaded-lookup-check-2.log` passes, including clean and
dependency gates; the module also passes in aggregate attempt 2. No callee-correctness
assumption is supplied.

`CainXu2026.HoareLoadedPass` builds the actual cell from that lowering and channel,
then instantiates `pass_channel_of_cells_with_scratch` for `cxMultiplyAdd`. The
scratch list is precisely the QCLA ancilla band. The complete cell and pass both
pass, including their clean and dependency gates. No cell-correctness or cell-lowering
premise remains in `parsed_pass_channel`.

The source record count uses left-associated natural subtraction. Its equivalence
to the grouped channel count is a theorem, not a definitional equality: each
power-product count uses `k < 2^k` to justify the regrouping. This was a proof-interface
hazard, not a demonstrated circuit defect. The parsed-loop probe passes in
`cx-pass-lowering-probe-4.log`; the temporary probe module has been removed.

The two-pass multiplication and outer modular-exponentiation loop still need these
implementations connected to the existing source input/output writers. The general
multiple-piece lookup row and standalone recursive contracts are separate open work;
an implementation channel is not counted as a fully discharged source row.

Gidney2025's deferred phase/table defects, coherent prime/tail implementation and final
success estimate remain open. No claim of a paper-author bug follows from these source
translation defects. GE's strongest endpoint and its readout contribution are unchanged.

The new source row requires a fresh source-reader build because Lake does not track
the elaborators' `.prog` IO reads. Attempt 1, launched with
`python scripts/build/build_hoare.py --source-directory FormalRV/Audit/CainXu2026`, refreshed
the source-reader traces and was deliberately restarted after the final shared
interface edits. Attempt 2 checked its scheduled dependencies, including the new
lookup and loaded-cell modules, but failed at the aggregate import because
`HoareLoadedPass` was added after that build graph was loaded. This is not recorded
as a passing aggregate. The final recheck is `lake --no-cache build FormalRV.Audit.Hoare`,
logged in `cx-lookup-final-aggregate-3.log`: **4,448 jobs, exit 0**, with all final
proof edits included and all clean/dependency gates passing. No `sorry`, custom axiom
or `native_decide` was added. The obsolete prefix-only module was removed after the
complete lookup chain took over its sole import.
The two final shared-interface edits also require a subsequent ordinary aggregate check
if the first build had already consumed their earlier versions.

Source-byte verification: removing only the added `cxLaRunwayAt` row reconstructs
the previous SHA-256 `89068D8E0ABF8B15AEAE430AC69A73CA380C4D5005EC3042E6AF14A1F4D1B02F`
exactly. No previous circuit, definition, or spec bytes changed. The new source hash is
`8F81FBC262BA45DAF7E99568185CDD7DE98EAD1FCA5F023F51A524557EFD4262`.
