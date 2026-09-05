# Cain–Xu leaf-contract and obsolete-wrapper pass

Integration completed: the source-fresh aggregate passed (3829 jobs, 102 clean gates), and the GE coset/import migration plus all three outcome consumers passed their normal compatibility build (3876 jobs). See [HoareExpansion.md](HoareExpansion.md) for final scope and [HoareExpansionValidation.json](HoareExpansionValidation.json) for evidence. The lane-local validation notes below describe the earlier direct checks.


Date: 2026-09-05. Scope: additional existing Cain–Xu source contracts after the earlier
`qclaComputeInv`, `qclaNotB`, and `cxIQFT` migration. No language, source `.prog`, or basic
semantic definitions changed in this pass.

## New checked contracts

`Audit/CainXu2026/HoareLeaves.lean` provides four actual parsed-call endpoints:

| Source gadget | Public endpoint | Assertion fuel | Lowering fuel |
|---|---|---|---|
| `qclaInitP` | `HoareProof.initP_parsedCall` (line 100) | `F + (n + 1)` | `G + 3` |
| `qclaCarry` | `HoareProof.carry_parsedCall` (line 242) | `F + (n + 2)` | `G + 11` |
| `qclaCarryInv` | `HoareProof.carryInv_parsedCall` (line 256) | `F + (n + 2)` | `G + 11` |
| `qclaInitG` | `HoareProof.initG_parsedCall` (line 353) | `(F + 1) + (n + 1)` | `G + 3` |

Each theorem concludes existence of one command whose lowering is the actual source call and
whose contract is the canonical `Hoare.Block` over that row's parsed `assumes`/`ensures`.
The input matrix is universally quantified. Exterior wires may be correlated with the named
bands. The theorems do not restrict the input to the old all-zero exterior preparation.

The only external premises equate source scalar names in the assertion context with the
natural parameters supplied to lowering. Width, stride, dimension, logarithm, and separation
conditions are derived from the source `requires`, at each admitted binder assignment.
The dynamic fuel offsets reuse the existing proved decoders for `xorN`, `andN`, and `cWordPG`;
there is no arbitrary zero-fuel public contract with empty decoded bands.

These endpoints establish the parsed state contract. They do not add resource or probability
claims, and they do not establish a new Shor outcome theorem.

## How the existing proofs are reused safely

The original `qclaInitP_correct`, `qclaInitG_correct`, `qclaCarry_correct`, and
`qclaCarryInv_correct` remain the mathematical backbones. The old judgment alone does not
establish a universal input-state contract. Each new proof additionally supplies:

1. The existing well-typed gate's `IsPairChannel` theorem.
2. Both decoded writer cell lists lie within the ambient dimension.
3. The input cells are consistent.
4. The gate's existing `WindowLocal` proof covers the input writer's wires.
5. Every output writer wire is included in that same input footprint.

`specTriple_meets` extracts the canonical input's output labels from the old proof. The shared
`Hoare.blockAt_of_basis_meets` adapter then applies the established cell/frame argument to
arbitrary supported matrices. No pair-channel theorem, frame theorem, postcondition, or
desired result is supplied as an unproved caller assumption.

All writer cell decoders, consistency proofs, gate-to-fold equalities, and locality proofs are
reused from `Semantic/ChainQcla.lean`, `Semantic/QclaLocality.lean`, and the existing band/carry
backbones. The forward and inverse carry wrappers share one private directional lifting proof;
their source binders and requires are proved definitionally equal, with pre/post writers swapped.

## Removed obsolete code and restriction

Four old convenience wrappers were removed:

- `QclaBands.qclaInitP_spec_is_about_the_parsed_call`
- `QclaCcx.qclaInitG_spec_is_about_the_parsed_call`
- `QclaCarry.qclaCarry_spec_is_about_the_parsed_call`
- `QclaCarry.qclaCarryInv_spec_is_about_the_parsed_call`

These names are in the `FormalRV.Audit.CainXu2026.SemanticProof` namespace; the prefixes above
identify their former files. Each wrapper only paired an existing lowering equality with an
existing prepared-state proof. Whole-repository caller search found one caller for each: its
local concrete `*_is_satisfiable` witness. Those four witness statements are retained; their
proofs now construct that pair directly from the same lowering and correctness theorems.
No other Lean source still references the removed names.

`ChainQcla.igCells_consistent` previously demanded separation from all `qz + j` with `j ≤ n`.
That included `qz + 0`, which the `qclaInitG` row neither reads nor writes. Its hypotheses now
match the exact parsed target band: separation from `qz + j + 1` for `j < n`. Its conclusion
is unchanged. Both existing callers (`ChainQcla` and `ChainInPlace`) were adapted from their
stronger caller layouts. This removes the obsolete restriction without creating a second
near-duplicate consistency theorem or weakening the source specification.

## Validation and remaining scope

- Direct Lean checking of `HoareLeaves.lean` passed all four `#verify_clean` gates; dependencies
  are only `propext`, `Quot.sound`, and `Classical.choice`.
- Direct checking of the modified `ChainQcla.lean` passed, including existing chain clean gates.
- Root's normal `lake build FormalRV.Audit.CainXu2026.Semantic.ChainInPlace` passed after the
  consistency-signature and caller changes, refreshing both changed chain modules.
- The four wrapper deletions have no remaining Lean callers. Direct checks of all three
  containing modules passed (exit 0), recorded in the root workspace's `leaf-cleanup-QclaBands.log`,
  `leaf-cleanup-QclaCcx.log`, and `leaf-cleanup-QclaCarry.log`.
- Final normal aggregate build is coordinated by the root agent. No manual `.olean` export
  was performed in this pass.

The initial candidate list also included `qclaSumOut` and `qclaSumIn`. They were deferred in
favor of the four rows with complete existing cell decoders, keeping this pass bounded and
avoiding duplicate decoding proofs. No placeholder theorem was added for them. Larger
arithmetic composites and Shor outcome obligations remain outside this leaf pass; no new
basic semantics was introduced to make them appear covered.
