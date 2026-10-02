# CainXu coherent constant addition, 2026-09-11

The parent addition handoff and arbitrary-array lowering described as open at
this checkpoint are now closed in the [coset contract-use continuation](CosetConstAddUse_2026_09_11.md).
The dated implementation and validation details below remain historical.

The previously unspecified `addConstInto` gadget now has a parsed coherent source
contract and a universal implementation proof. The exact call from
`cosetPrepFromZero` has its lowering, child guard and child Block supplied.
The complete parent state handoff and recursive consumption remain open.

Validation: the source-refreshed **Audit.Hoare aggregate passes 4,585 jobs**,
exit 0. All 29 affected source readers rebuilt; all 1,160 frozen Lean/source
inputs and the import closure match. The final direct Lean check passes nine
clean-proof checks and two dependency gates. The checked-parser inventory
changed only by the new row. Reproducible details and reader names are in
`tmp/const-add-validation-2026-09-11.json`; the aggregate log is
`tmp/const-add-aggregate-2026-09-11.log`, both relative to the repository root.

## Source contract and meaning

The only program-source change is a new `spec addConstInto` immediately after its
existing gadget in `CainXu2026/CainXu2026.prog`. Existing statements, resource
formulas and other specifications are byte-preserved. Removing the recorded
insertion reproduces the prior source SHA-256 exactly. The source-change record
is `tmp/const-add-source-change-2026-09-11.json`, relative to the repository root.

The source guard requires positive width, a fitting constant, separation of the
accumulator and addend, and enough space for the addend and carry. The assumes
column declares the addend and carry clean. The ensures column adds the constant
modulo the accumulator width and restores that scratch space to zero.

The amplitude binder is arbitrary and complex. Every ambient wire appears in
one of the five source slices, including the gap between the registers. The
output retains the same amplitudes and spectator values. This specifies the
coherent action, including relative phases and correlations, rather than only
the support of individual basis states. The sum may name the same physical
input through multiple binder values; the proof uses linearity and does not
assume that this encoding is injective.

## Proof and reuse

The proof owner is
[`HoareConstAddContract.lean`](../CainXu2026/Semantic/Arithmetic/Adders/HoareConstAddContract.lean).

- `source_shapes` pins the actual parsed binder and state columns.
- `layout_iff` proves that the actual parsed guard is precisely the layout and
  arithmetic condition used by the implementation proof.
- `action` reuses `BasisMulConst.acGateAll_spec` and `acGateAll_off_gen` to prove
  the exact basis action, preserving all spectator bits.
- `writer_basis` interprets the source slices using the existing register-write
  and disjoint-band lemmas. It does not introduce another interpretation.
- `vector_action` lifts the existing unitary basis action through the source sum.
  `blockAt` and `block` then prove the actual guarded source triple for every
  amplitude instance using the existing density-matrix and Hoare meanings.
- `parsed_contract` binds that Block to the existing lowering of `addConstInto`
  from the canonical parsed gadget environment.
- `requires_of_coset` derives the full child guard from the parsed parent guard:
  in particular, `kOff < N < 2^bits` supplies the constant bound.
- `coset_call_contract` pins the actual third statement of the parent body,
  its argument substitution and lowering, then supplies the proved child Block.
- `singleton_input` and `source_input_nonzero` exhibit a nonzero input of the
  actual source family for every admitted layout. The result is not restricted
  to the zero vector.

The clean-proof checks permit only `propext`, `Quot.sound` and `Classical.choice`.
Dependency gates verify that the call results cite the parsed source, maintained
lowering and arithmetic/vector proofs. No new basic semantics, axioms or admitted
proofs were introduced. No compiler or QPPM work is included.

## What is and is not closed

Count one newly declared source row and one newly discharged coherent gadget
contract. The fresh checked-parser survey finds 21 missing CainXu rows, 5 missing
Gidney2025 rows and no missing GE2021 rows. These counts concern row presence;
they do not count implementation discharge or recursive use.

The parent call theorem supplies admission and implementation. It does not yet
identify the complete coherent output of `mulFromLowConst` with the child's
assumes, nor the child's output with the final coset ensures. The existing
`HoarePreparationDischarge.coset_rows` still uses the maintained whole-coset
implementation proof. Complete recursive use requires replacing that route
with actual sequential composition of child source Blocks and proved handoffs.
The new module's parsed-call lowering currently uses an empty array environment;
transport to the arbitrary array environment used by the enclosing canonical
program remains an explicit follow-up.

Gidney2025 is unchanged in this continuation. Its parent modular-accumulator
propagation, lookup/table admission, complete quantum loop, coherent outcome
and other recursive obligations remain open. The local modular arithmetic
checkpoint is described in
[`FourthLoopModular_2026_09_11.md`](FourthLoopModular_2026_09_11.md).

## Design findings and next proof work

This gadget already had circuit lowering and arithmetic correctness but lacked
a `.prog` contract. That gap made its implementation reusable in whole-circuit
proofs without making the intended recursive obligation visible in the source.
The new row closes this specific mismatch.

The wrapper still needs substantial context-evaluation and source-writer
plumbing. Some genuinely shared writer lemmas currently live under the GE2021
audit namespace. Future refactoring should move those existing helpers to a
shared owner when their consumers are migrated, rather than copy them into each
paper or add another semantic layer. This continuation reuses them in place.

The next recursive-use step is the coset multiplication-to-addition handoff:
collect the parent's coherent amplitudes by the complete child basis word,
prove both state equalities using the maintained finite-family machinery, and
apply `Triple.seq` with the discharged child contract. Merely making a dependency
gate cite this row would not establish that composition.
