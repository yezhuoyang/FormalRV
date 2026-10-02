# CainXu coset child-contract use, 2026-09-11

The canonical CainXu preparation proof now consumes the parsed `addConstInto`
Block through its complete coherent input and output handoffs. `Triple.seq`
joins the actual preparation prefix to this child and reaches the parent's
parsed final coset assertion. The final program endpoint has an explicit
dependency check for this path.

Validation: **Audit.Hoare passes 4,587 jobs**, exit 0. All five affected proof
modules rebuilt. They pass 35 clean-proof checks, 11 dependency gates and three
contract-use gates. All 1,162 frozen inputs and the import closure match; all
five canonical paper source files are byte-unchanged. The earlier preparation
target passed 3,995 jobs. Detailed evidence is in
`tmp/coset-add-use-validation-2026-09-11.json` and
`tmp/coset-add-use-aggregate-2026-09-11.log`, relative to the repository root.

## The handoff and its proof owner

[`HoareConstAddUse.lean`](../CainXu2026/Semantic/Arithmetic/Adders/HoareConstAddUse.lean) gives the child a
caller's arbitrary finite coherent family. It uses the existing `bitWord`,
`writeBits`, `Ket.toVec`, `superOf` and `collectAmplitude` operations.

The index supplied to the source binder is the complete physical basis word.
Packing it and evaluating the child's five source slices recovers the caller's
state whenever the child's addend and carry are clean. Every other bit is
retained. Both handoff theorems use the same amplitude instantiation. Colliding
indices add their complex coefficients, so the argument preserves interference
and cancellation without assuming an injective family.

`family_of_block` consumes a supplied universal source Block and proves the
entire resulting density matrix. Its contract-use gate checks that the Block
hypothesis is used. Its dependency gate forbids the adder implementation action
and vector-action theorem; the handoff cannot bypass the supplied contract by
calling those implementation proofs.

## Actual coset composition

[`HoareCosetConstAdd.lean`](../CainXu2026/Semantic/Arithmetic/Adders/HoareCosetConstAdd.lean) proves the
coherent intermediate state of the actual Hadamard/multiplication prefix. The
Hadamard action and the multiplication's arithmetic and spectator frame are
the maintained implementation lemmas. No new arithmetic algorithm or quantum
interpreter is introduced.

For every source spectator word and coset index, the prefix writes
`j*N % 2^bits`, with the shared scratch space clean. The child source guard
follows from the parent's parsed numeric guard: positivity, constant range,
separation and capacity are all supplied. Applying `family_of_block` gives
`(j*N + kOff) % 2^bits`, exactly the parent's stated output after commuting the
addition. The intermediate and final equalities cover the complete coherent
family, rather than only each basis state's support.

`family_from_addition` uses `Triple.seq`. `source_row_from_addition` identifies
the result with the actual parent source row, reusing the maintained source
writer evaluation and spelling transport between `kOff` and `k`.
`source_row` supplies the already-proved child Block.

[`HoarePreparationDischarge.coset_rows`](../CainXu2026/Semantic/Preparation/HoarePreparationDischarge.lean)
now calls this composed source-row proof. Its public signature is preserved.
Its former call to `cosetPrepFromZero_coherent_correct` is removed, and the
preparation dependency gate forbids that former path. Both canonical coset
preparation call sites inherit the change. The existing full-input adapter
still establishes the universal parent Block, and existing parent lowering
binds it to the canonical `.prog` gadget.

[`HoareSemanticDischarge.parsed_program_semantic`](../CainXu2026/Semantic/Composition/HoareSemanticDischarge.lean)
now requires the new composed source-row proof, the parsed child row and its
contract consumer in its dependency gate. This checks the canonical endpoint,
not merely a standalone demonstration.

## Array environment and compatibility

[`HoareConstAddContract.lean`](../CainXu2026/Semantic/Arithmetic/Adders/HoareConstAddContract.lean) now reuses
the shared GE lowering with arbitrary caller arrays. The new
`parsed_contract_arrays` and `coset_call_contract_arrays` cover both the literal
child call and its actual parsed parent call. The former empty-array signatures
remain thin specializations, preserving their callers. This closes the array
transport limitation recorded in the preceding constant-addition review.

## Scope and remaining work

No `.prog`, compiler or QPPM source was changed. No new source row or newly
discharged standalone gadget is counted: the coset implementation was already
proved, and this change improves its recursive use of the child's specification.
One recursive call occurrence inside `cosetPrepFromZero` now has complete
coherent contract consumption; the top program calls that parent twice.

Missing source-row counts remain CainXu 21, Gidney2025 5 and GE2021 0. The
Hadamard/multiplication prefix inside the coset still uses implementation
lemmas. Its complete recursive source-contract chain is unfinished. In
particular, the current `mulFromLowConst` source row quantifies over individual
basis inputs; it must expose coherent amplitudes and spectators before it can
replace the prefix's coherent implementation proof. Such an interface must
reuse the maintained multiplication and frame results.

Gidney2025's source and proofs are unchanged in this continuation. Its parent
modular propagation, table admission, quantum loop, coherent outcome, and
complete recursive coverage/use remain open. The general goal is still active.

## Design findings

Source-row presence, a proved standalone Block, and a caller actually consuming
that Block are separate milestones. The previous child contract was proved but
the canonical parent still used the older whole-circuit implementation theorem.
The new state handoffs and dependency checks close that specific separation.

The coherent family's representation was the main interface work. Its packing
and coefficient collection reuse existing shared helpers, so no injectivity
restriction was added to make composition easier. The generic finite-family
adapter remains independent of the arithmetic implementation. This separation
should be retained when migrating the remaining multiplication contracts.

Several broadly useful writer helpers still live under paper-specific audit
namespaces. Their eventual shared ownership should be handled by moving the
existing declarations and preserving compatibility, rather than cloning them.
