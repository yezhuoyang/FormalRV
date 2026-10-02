# Fourth-loop residue window and recursive copy use

Status: both actual fourth-step copy handoffs are proved; **Audit.Hoare passes
4,580 jobs**. The full fourth-step implementation and coherent outcome remain open.
The earlier 4,579-job admission checkpoint retains its earlier source hash.

## Source defects and repair

`gLoop4Step` copies `w4` cells from residue data offset `j*w4`, twice. Its old
quantum assertion described only `ell+1` residue bits. The guard required
`ell+1 ≤ W4*w4`, so the last copy could read undeclared bits. Even with a clean
address and a zero logical residue, an unconstrained padding bit changes the
lookup address. At the existing nine-window layout, the last two-bit copy reads
wires 212 and 215; wire 215 lies beyond the old seventeen-bit residue assertion.

The old layout also did not bound the complete copied region. For example, with
residue base 163, address base 271, `ell=16`, `w4=2`, and `j=18 < W4=20`, the
first control is wire 272, which is the second address target. This example
refutes sufficiency of the old geometric clauses; it does not claim satisfaction
of every arithmetic/table requirement or demonstrate a paper-level failure.

The `.prog` now states `resBase + 3*(W4*w4) ≤ addrBase` in `gidney2025`,
`gApproxModexp`, `gPrimes`, `gOnePrime`, `gLoop4`, and `gLoop4Step`. The fourth-loop
and step assertions describe the whole padded residue register of `W4*w4` bits,
both before and after execution. Their existing `res < 2^(ell+1)` binders force
the high bits to zero. This retains the fixed-width circuit and its resource
expressions; configurations need enough physical padding for the declared calls.

These changes fix underspecification in this formal source. They are not
evidence that the author's algorithm is incorrect.

## Proof path

`HoareLoop4Admission` propagates the added storage obligation through the actual
parent calls, retaining the previous source-sum budget and record-allocation
proofs. `HoareLoop4Window` extracts the first and last statements of the parsed
`gLoop4Step` body and pins both to their actual `cxCascade` call expressions.

The window proof reuses `HoareCascadeContract.block`, `call_lower`, and
`HoareCascadeCells.source_cells`. The caller guard supplies the full cross-index
separation condition. `HoareLoop1CopyCells.extend_cells` retains the rest of the
residue, accumulator and product workspace. The parsed source `assumes` writer
is interpreted into those cells, rather than accepted as a caller-supplied
state equation. The resulting copy assertion sets the address to the exact
`(res >> j*w4) % 2^w4` expression; the suffix clears that address.

The reused cascade row is coherent. The complete source-writer handoffs in this
module are basis-support statements. They do not by themselves prove coherent
transport across the accumulator/residue binders through the intervening
arithmetic and measurement branches.

`source_input_has_witness` jointly proves the complete step guard and its actual
parsed input assertion on a nonzero all-zero pure state at the existing
4096-wire example. This supplements the scalar admission witness. It does not
certify semantic table data or the execution of the full fourth step.
`source_input_rejects_padding` proves that this same parsed input assertion
rejects the corrupted padding-bit state from the regression.

## Remaining work and review findings

1. `gLoop4Step` still lacks explicit accumulator work-rail, modular-fixup flag,
   and fresh-record assumptions. The lookup and phase tables still need their
   actual semantic equations. Its complete implementation remains unproved.
2. The full `gLoop4` loop invariant must retain the padded residue and correctly
   initialize/consume each iteration's workspace and record band.
3. `gLoop3` currently exposes the logical residue and selected helper zeros in
   its postcondition, not every cell needed by the new padded fourth-loop
   assertion. The parent starts with the entire residue/helper region zero;
   preservation and cleanup must be proved and exposed through its contract.
4. A copy/uncopy pair having proved contracts does not prove the intervening
   arithmetic restores the required uncopy input. This module does not assume
   that intervening result or count the full step as discharged.
5. Source-row presence remains distinct from implementation and recursive use.
   This change adds no new source rows and closes no complete fourth-loop row.
6. Generic cell helpers are currently owned by first-loop audit modules,
   increasing import coupling for later loops. They are reused here; moving
   their existing implementations into the shared Hoare interface is future
   refactoring, not a reason to duplicate them.

For the next arithmetic handoff, reuse `HoareLookupContract` and
`HoareAdderReadoutChain`; the third-loop integration in `HoareLoop3LookupArithmetic`
and `HoareLoop3AddBackHandoff` shows how their operand/work/record cells connect.
The fourth step's add-back is inlined, so its measured flag must be related to
the actual following conditional branch. The two later phase-correction loops
must consume their own lookup-release records and matching cubes through the
existing vent/cancellation proofs. Do not infer a table encoding or phase
equation from the fact that its resource column checks.

## Source-sensitive regression repairs

The top resource-admission shape check now counts 53 conjuncts rather than 52.
The actual admissibility witness continues to be checked against the parsed row.
The outcome counterexample previously extracted its four layout requirements
by dropping exactly 48 conjuncts and demanding that no requirements followed.
It now derives those same four bounds from the complete parsed requirement with
propositional reasoning. This preserves the public layout-bounds theorem and
the substantive empty-circuit rejection, while allowing further requirements.
The unused positional helpers `rtail`, `holds_rtail`, and
`g25_requires_ends_with_the_wire_layout_clauses` were removed after checking
that no other Lean file used them.

## Validation

The final aggregate is `loop4-window-final-aggregate-1.log`: exit 0, 4,580 jobs.
It builds the actual `HoareLoop4Window` module, with 16 clean-proof checks and five
dependency gates, and the updated admission module, with 19 checks and five gates.
Both repaired source-sensitive regression modules pass, including the existing
empty-circuit rejection. No proof placeholders or new axioms were introduced.

The first refresh (`loop4-window-source-refresh-1.log`) invalidated 37 source-reader
traces. It failed on the two outdated regression checks described above. The final
aggregate rebuilt the repaired checks and completed all dependent readers. Every
listed reader now has both an olean and trace newer than the `.prog` edit; the
reader evidence is `loop4-window-reader-validation.json`. The 1,156 inputs frozen
in `loop4-window-validation-inputs.json` still match their recorded hashes.

The Gidney source SHA-256 is
`486CCC8D3CA0A09EFE1445D633CB792B796E8F77427D038669BB2339798530AC`.
Reversing the six recorded guard additions and four band edits restores every
original byte (`loop4-window-source-preservation.json`), confirming that circuit
bodies and resource expressions are unchanged.

The fresh checked-parser survey (`loop4-window-source-survey.json`, exit 0)
matches the maintained recursive inventory: Gidney 50 reachable / 5 missing rows,
CainXu 50 / 22, GE2021 33 / 0. These are source-row counts. This continuation closes
two actual call handoffs and adds zero source rows or complete standalone gadget
implementations. Detailed machine-readable evidence is in
`loop4-window-validation-status.json` and `FullChainValidation.json`.
