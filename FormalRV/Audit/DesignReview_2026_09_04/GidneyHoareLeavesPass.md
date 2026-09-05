# Gidney leaf-contract migration and obsolete-code removal

Integration completed: the source-fresh aggregate passed (3829 jobs, 102 clean gates), and the GE coset/import migration plus all three outcome consumers passed their normal compatibility build (3876 jobs). See [HoareExpansion.md](HoareExpansion.md) for final scope and [HoareExpansionValidation.json](HoareExpansionValidation.json) for evidence. The lane-local validation notes below describe the earlier direct checks.


This pass implements three further actual parsed call contracts using the common Hoare path:
`scatterBand`, `gGradientPrep`, and `ventCorrectAt`. It changes no `.prog` source, parser,
command semantics, matrix semantics, resource model, or final outcomes statement.

The uniform-superposition and phase-gradient mathematics already existed. This pass reuses
that mathematics while moving the actual loop composition onto `Triple.range` and `Triple.seq`.
It also repairs a vent proof that no longer matched its current parsed source. The result is
not three new paper-level algorithm-correctness theorems.

## New public parsed contracts

| Source gadget | Public theorem | Actual proof path and input domain |
| --- | --- | --- |
| `scatterBand` | `Semantic/ScatterBand.lean:150`, `scatterBand_prepared_parsedCall` | Existing actual call lowering; the H-loop carries its intermediate density matrix through `Triple.range`; the existing H-band action on the zero vector identifies the parsed uniform sum. The input is exactly the parsed preparation, including its legacy zero initialization of unspecified wires. |
| `gGradientPrep` | `Semantic/GradientPrep.lean:207`, `gGradientPrep_prepared_parsedCall` | The H-loop and Rz-loop each use `Triple.range`; `Triple.seq` joins them at the same intermediate density matrix. Existing termwise phase mathematics identifies the parsed gradient coefficients. The input is exactly the parsed preparation. |
| `ventCorrectAt` | `Semantic/VentCorrect.lean:206`, `ventCorrectAt_prepared_parsedCall` | Actual call lowering; the existing per-cell basis-state action feeds `Triple.range`; the current target-only parsed input yields the parsed target output. Both numerical binders remain quantified. The input is exactly the parsed preparation. |

Each endpoint returns one command together with its lowering equation and its parsed
`PreparedAt` contract. It does not accept the desired output state or final row as a hypothesis.
Expression-value pins and per-wire bounds remain explicit numerical obligations. These are
**prepared-input contracts**, not universal `Block` contracts on arbitrary matrices satisfying
a partial writer. In particular, no lifting rule silently inserts clean ancillas or records.

## Shared proof path, with existing semantics retained

`HoarePrepLoops.lean:25` (`hband`) and line 41 (`rotations`) use the existing commands
`hBandComW` and `rzCom` and the existing matrix products `bandMatW` and `rzMat`. Each step uses
the existing `c_eval_embedU` equation. `Triple.exactState` expresses the exact intermediate
state; `Triple.range` composes the steps. The gradient adapter at line 55 uses `Triple.seq`.
No new gate, matrix interpretation, probability rule, or mathematical action theorem is added.

`ScatterBand.scatterBand_correct` now consumes the H-loop equation from this common proof
path instead of delegating the entire row to a separate generic row driver. Its vector action
still uses `bandMatW_on_zeros_norm`. `GradientPrep.gGradientPrep_correct` consumes the joined
Hoare loop equation and retains its existing vector/coefficient argument.

The vent uses the existing `QParam.ExE.comAsc` as its command loop. `vcChain_pure` now invokes
`Triple.range` with the existing `vcCell_pure` action. Its separate vector-phase proof continues
to depend on the resulting loop theorem.

## Confirmed stale-code defects repaired

1. **Vent source/proof mismatch.** The source's `ventCorrectAt.assumes` names only the target
   quantum band; its classical read lives in `requires`. The old `vc_assumes` and
   `vc_assumes_names_both_bands` pinned a deleted classical-ket tensor, and direct Lean checking
   rejected them. The proof now pins the current target-only input and proves its prepared row.
   Obsolete record-input pins and comments asserting that the source prepared both bands were
   removed. No source statement was weakened or changed.

2. **Gradient call omitted its declared arguments.** The former lowering theorem called
   `gGradientPrep` with an empty argument list while obtaining `g` and `gradBase` through its
   environment. It now states the proper call with `[g, gradBase]`, which is also the call
   certified by the public endpoint. Its direct Lean proof passed with this corrected statement.

3. **Gradient helper referenced a removed duplicate declaration.** Its old zero-initialization
   proof referred to `BasisRail.foldl_setAt_false`, which is no longer present. It now uses the
   existing common `QParamSpec.foldl_setAt_false_eq`. No replacement lemma was invented.

## Removed definitions, proofs, and wrappers

Repository-wide Lean caller searches were performed before deletion/migration. A final search
found no references to the removed names.

- The vent's separately recursive `vcChain` definition was replaced by an abbreviation of
  the existing `comAsc` loop. Its bespoke `toBaseCom_vcChain` induction was deleted; the caller
  uses the existing generic `toBaseCom_unrollAsc` and `comAsc_eq_foldl` bridge.
- The old recursive proof body of `vcChain_pure` was replaced by the common range rule.
- The stale `ventCorrectAt_correct` row and false `vc_assumes_names_both_bands` control were
  replaced by the current-source prepared contract and target-only source pin.
- `vcMBand`, `vcIn_eq_vcOut_off`, and `vcIn_ne_vcOut_on_the_record_band` became obsolete after
  the current-source correction and were removed. `vcIn` itself remains because the separate
  vector-phase proof genuinely uses that explicit assignment.
- `scatterBand_spec_is_about_the_parsed_call` was replaced by the explicitly prepared public
  endpoint, so there are not two competing public wrappers for the same parsed call.

The existing uniform-band, diagonal-phase, and controlled-Z mathematics was preserved. The
remaining source-specific row proofs are the mathematical/projection helpers used by the new
endpoints, rather than unused parallel implementations.

## Deliberate claim boundaries

The vent's `requires` expression `c[...] = mr` reads `Ctx.regs`. It does not establish that
the physical density matrix contains that record. The prepared quantum row cannot observe
the global scalar `(-1)^popCount(...)`, because it cancels against its conjugate.
`ventCorrectAt_phase` still proves the scalar for an explicit record/target basis assignment;
it is not presented as a proof of general coherent feed-forward behavior or automatic
context/state agreement.

Likewise, none of these endpoints verifies resource columns, classical assertion columns,
approximation bounds, or final success probabilities. No new basic semantics was introduced
to bypass those remaining obligations.

## Validation

- Direct `lake env lean` checks passed for `HoarePrepLoops.lean`, `Semantic/ScatterBand.lean`,
  `Semantic/GradientPrep.lean`, and `Semantic/VentCorrect.lean`, using `LEAN_NUM_THREADS=2`.
- The integration owner performed the normal dependency build of `HoarePrepLoops`; this
  agent did not write `.olean` files or run concurrent Lake builds.
- `HoareAudit.lean` imports the three leaf modules and adds nine hard `#verify_clean` checks:
  the three loop adapters, three public parsed endpoints, vent loop, current source pin, and
  separate vector-phase theorem. The integration owner runs the final normal/source-fresh
  aggregate build; its result is recorded in the overall implementation report.
- No `.prog` or generated artifact changed during this pass, so no regeneration was needed.
