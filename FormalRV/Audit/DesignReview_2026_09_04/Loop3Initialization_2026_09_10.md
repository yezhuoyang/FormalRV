# Third-loop initialization from the actual source input

This continuation closes the initial copy–lookup–uncopy sequence of
`Gidney2025/Gidney2025.prog`. Its endpoint is
`HoareLoop3Input.parsed_initialization`: the actual parsed `gLoop3.assumes`
establishes the complete initialized cell state through the three executed
calls, using the canonical sequential Hoare rule. The inner/outer invariant
and full Gidney outcome remain open.

## What is now proved

Write `x = dlog` and `a = x % 2^(2*w3)`. Starting with the source input, the
sequence preserves all `D` exponent bits, computes the copied address `a`,
loads `gpAt(i)^a % pAt(i)` into the residue word, and restores the address to
zero. Product workspace is zero afterwards. The first lookup's release records
are consumed and are not asserted to remain zero.

The resulting `ready` state also retains:

- every unused residue rail and all its owned high padding;
- the complete zero helper interval, including arithmetic rails and the flag;
- all future local scratch/readout records, starting after the initial lookup;
- every persistent wrap record.

The argument derives the child guards and table equality from the parsed outer
requires. It assumes no child implementation, copied-address handoff, lookup
result, restoration fact, or frame disjointness. Array/context bindings are
explicit, as in the maintained audit interfaces. The final theorem concludes a
`Triple` whose precondition is `AssertionHolds ... loopRow.assumes`, rather than
requiring the caller to supply a separate asserted initial state.

## Proof owners

| Module | Responsibility |
| --- | --- |
| `HoareLoop3InitCalls` | Extract the actual three statements; evaluate their arguments; derive cascade/lookup admission; consume the maintained source Blocks |
| `HoareLoop3InitValue` | Extract the initial quantified table clause; use the existing `lookupVal` and `lookup3cVal` evaluators; identify the actual initial lookup result |
| `HoareLoop3InitState` | Preserve the full exponent and lookup resources through both copies; preserve the exponent through lookup; use the shared cell frame rule |
| `HoareLoop3Init` | Lower the extracted prefix at its actual environment/depth and compose all three commands with `Triple.seq` |
| `HoareLoop3InitFrame` | Prove all concrete padding/helper/future-record ownership and disjointness; retain these cells through the entire prefix |
| `HoareLoop3Input` | Decode the exact parsed input writer, including record endpoint arithmetic, and connect it directly to the initialization theorem |

All six modules are reachable from `Audit.Hoare`. No existing theorem signature
or basic semantic implementation was changed. The command proofs consume
`HoareCascadeContract.block`, `HoareLookupContract.block`, their existing
fixed-operand adapters, and the maintained locality/frame rules.

## Review findings and limits

1. **Full-word framing matters.** A contract for the copied low window alone
   loses the untouched exponent bits needed by later rounds. The new copy
   handoff explicitly preserves the whole source exponent word.
2. **Released records cannot be recycled by an assertion.** The initial lookup
   drops its consumed records from the postcondition. Only the unconsumed suffix
   is retained as zero, using the actual `cb + firstSize` boundary.
3. **Padding is proof-relevant storage.** Keeping only the residue value and a
   helper value would again omit arithmetic rails and high window padding. The
   concrete frame retains every unused residue cell and the whole helper.
4. **Proof scope remains fixed-operand support.** The child lookup and cascade
   contracts are coherent, but this composition specializes them to the source
   `dlog` binder. It does not prove relative phases across different `dlog`
   values or the final coherent success bound.
5. **Initialization is not the entire loop.** `ready` is an explicit cell list;
   its name does not certify a complete inductive invariant. The inner step must
   still consume the right windows while preserving the remaining caller state,
   and outer swap/readout calls must maintain the next round's state.
6. **No new paper bug is claimed.** No `.prog` file changed here. The earlier
   transcription/interface repairs and stale reset comment are documented in
   [the preceding report](Loop3StepUse_2026_09_10.md).

## Remaining implementation work

Use this initialized state as the base of the actual outer invariant, and use
`HoareLoop3TableAgreement.parsed_modular_step` for each inner iteration. Carry
the complete helper, residue, exponent and unconsumed record ownership through
the sequence. Apply the existing inner/outer arithmetic recurrence lemmas and
canonical range rule, consume the swap and readout contracts, then discharge
the original final `gLoop3.ensures`. Higher callers must establish the repaired
outer storage and table requirements.

The coherent prime/tail/readout implementation and final outcome are still open.
Recursive source presence remains GE2021 **33 / 0**, CainXu **50 / 22**, Gidney
**50 / 5** (reachable gadgets / missing rows). Complete recursive implementation
and actual contract use remain separate requirements. This continuation closes
three actual call occurrences in one composed prefix; it adds **zero source
rows** and **zero complete standalone gadget implementations**. It does not
establish the half-gadget target.

## Validation

The source-bound initialization endpoint passed its direct Lean check,
**4,024 jobs**, exit 0, in `loop3-init-input-check-2.log`.
The final aggregate passed **4,563 jobs**, exit 0, in
`loop3-init-aggregate-check-1.log`. Its clean/dependency gates accept the new
endpoints. All 85 frozen inputs match after the build. These results are recorded in
`loop3-init-validation-status.json` and the `loop3Initialization` entry of
[FullChainValidation.json](FullChainValidation.json).

All **85** selected proof/source inputs were frozen before the aggregate in
`loop3-init-validation-inputs.json`. Only the aggregate import changed among
the preceding 79 frozen inputs. The canonical source bytes remain unchanged
from the previous source-reader refresh, so its 36-reader freshness baseline
continues to apply. New proof modules use existing parsed binding owners.
No `.qppm`, compiler, source row, custom axiom or admitted proof was added.
