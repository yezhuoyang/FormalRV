# GE2021 outer modular-exponentiation source row

Status: the source row and the two scalar definitions were installed on 2026-09-06.
Both actual checked readers passed: `prog_env`/`prog_def` and
`qparmspec_defs`/`qparmspec_def` (`loaded-state-both-readers.log`). The new
definitions occupy the existing header, after geMulW and before the program;
placing them after the final gadget is accepted by QParamSpec but rejected by
the QParam reader. All gadget bodies and the complete outer resource block were
verified unchanged. The scalable evaluator proof in `HoareLoadedStateValue.lean`
passed twelve gates against fresh source reflection, including the exact bound
`F+2*r+4` (`loaded-state-value-fresh3.log`). The actual parsed outer specTriple is
not yet claimed. The design discussion below records the intended proof boundary.

The parent ordinary build then accepted `HoareLoadedStateValue` (3939 jobs,
twelve gates). `HoareLoadedStateAction` directly passed both exact action
endpoints, `multiplicationAction_words` and `modexp_fold_words`, using the existing
`loaded_fold_values` invariant (`loaded-state-action-direct4.log`). Those results
include every bit of the `numWinMul*wMul` source span, preserving high zero padding
used by a partial last window. `HoareLoadedStateSource` directly passed the actual
coherent-binder/post-expression pins and their fuel-scaled evaluator
(`loaded-state-source-direct1.log`, two gates). These close the exact arithmetic
content of the source row. The quantum-writer checkpoint below extends this to
the complete coherent columns; the universal parsed specTriple remains separate.

The shared `QParamSpec/Hoare/FiniteFamilyWriter.lean` now owns the four-sum
envelope proof. The loaded-cell adapter specializes this helper without changing
its public statement; the parent aggregate accepted both (4074 jobs). This removes
the duplicate finite-family induction instead of creating another evaluator.

`HoareLoadedModExpWriters.lean` passed all 21 direct clean gates, exit 0 with no
warnings (`loaded-modexp-writers-direct10.log`). The parent ordinary integration
batch also passed (4079 jobs, exit 0, `hoare-source-caller-writers-build.log`),
including all 21 owner gates and `Audit.Hoare`. Its checked scope is:

- the complete actual parsed four-index coherent input density, for arbitrary
  complex amplitudes and correlated spectator slices;
- evaluation of all actual tensor endpoints with sufficient expression fuel
  `F + 2*numMults + 5` (the extra constant level covers `measLaChain`);
- `parsed_writer_action`, identifying the complete actual output basis writer
  with the maintained arithmetic fold of the actual input basis writer,
  including both physical registers, padding, exponent, and spectator bits;
- exclusion of the fresh arithmetic-record interval from the entire actual
  output ket, across all four bounded sums;
- `post_of_channel`, deriving the source's actual `satisfiesKetStab` postcondition
  from the normalized fresh-record mixture by the existing forgetting theorem.

The last theorem explicitly takes a channel equality as its premise. The new
owner does not yet prove the standalone source `specTriple`: its geometry is
currently a named `Layout` premise, rather than a decoder from this gadget's
parsed `requires`. The remaining assembly must derive that layout and the child
table premises, establish input workspace/control/record readiness, instantiate
the existing parsed outer-loop coherent channel, and connect its family result
to the checked writer/action/forgetting endpoints. No ideal arithmetic or output
distribution law is assumed by the checked action theorem. The whole-program
source success theorem uses the independently assembled actual channel path;
this missing standalone row registration must not be confused with that result.

The previous `gModExpIdealLoaded` source row assumed an all-zero exponent register and only ensured cleanup. The actual caller prepares a coherent exponent, and the maintained `HoareLoadedModExp.multiplicationAction` applies both source-pass folds to two arithmetic registers at each exponent window. The installed source row now states that exact recurrence; the design rationale below records why this was required before deriving an approximation to ideal modular arithmetic.

## Proposed exact source recurrence

Keep `gePassSum`, `geMulP`, and `geMulW` as the arithmetic owners. Pack the two n-bit data words into one natural only inside the specification. Use a separate step define so each recursion level evaluates its recursive state argument once:

```text
define geModStep(bits, wExp, wMul, state, e, m, numWinMul, tSize) = geMulP(bits, wExp, wMul, state%2^bits, state//2^bits, (e >> (m*wExp))%2^wExp, m, numWinMul, tSize) + 2^bits*geMulW(bits, wExp, wMul, state%2^bits, state//2^bits, (e >> (m*wExp))%2^wExp, m, numWinMul, tSize)
define geModState(0, bits, wExp, wMul, x, y, e, numWinMul, tSize) = x + 2^bits*y
define geModState(r+1, bits, wExp, wMul, x, y, e, numWinMul, tSize) = geModStep(bits, wExp, wMul, geModState(r, bits, wExp, wMul, x, y, e, numWinMul, tSize), e, r, numWinMul, tSize)
```

These are proposed expressions in the existing define/case syntax. The positive-case predecessor substitution must be pinned against the actual checked parser before installation. Do not inline four copies of `geModState(r,...)` into the step: that makes evaluation branch exponentially even though the recursion depth is linear.

At step m, unpacking the prior state gives the two input data words. `geMulP` and `geMulW` already express the exact two-pass update with the appropriate even/odd role choice. The exponent window is physical little-endian `(e >> (m*wExp))%2^wExp`; the existing table-factor contract, rather than this recurrence, supplies the per-register bit reversal needed by the ideal algorithm.

## Proposed quantum columns

Use the same four-index coherent family as the loaded cell and multiplication rows, replacing the exponent bound by `2^(numMults*wExp)`:

- indices `z < 2^dim`, `e < 2^(numMults*wExp)`, `x,y < 2^bits`;
- shared amplitude index `z + 2^dim*(e + 2^(numMults*wExp)*(x + 2^bits*y))`;
- input data words x and y on the complete physical pBase/wBase registers, including zero high scratch because x,y are bounded by `2^bits`;
- exponent word e on the entire exponent band, zero workspace on all `numWinMul` zones, control one, and the complete fresh record interval zero;
- all remaining intervals explicitly carry slices of z, including earlier records `[ctrl+1,cb)` and later wires `[cb+measLaChain(...),dim)`.

The output retains the same exponent word, workspace/control, and correlated spectator slices. It writes `geModState(numMults,...)%2^bits` to pBase and `geModState(numMults,...)//2^bits` to wBase, and omits only the newly allocated records. Outcomes remain `none`. Preserve all current resource formulas.

Retain the current geometry guards and explicitly add the already-supported `gSep = bits` and `pieceLen = bits`, the correct tSize, and table-width/packed-phase clauses for every m/pass/window block. This row should require the same local truth-word bounds and constructive phase table relation as its child rows. Its exact recurrence does not need to assume a final ideal arithmetic law. The stronger modular-factor constraints remain the top program’s responsibility.

## Fuel proof obligation and canonical interface

A fixed evaluator fuel 64 must not stand for this unbounded recursion. The
induction now proves `SExpr.evalF` of the actual parsed geModState at fuel
`F + 2*r + 4` equals the natural scalar recurrence. Each recursive level
traverses one geModState application and one geModStep application before its
single recursive argument. The actual geMulP/geMulW application depth is three.
The checked `HoareLoadedStateAction.modexp_fold_words` identifies this scalar
recurrence with the maintained source data fold. This is a separate theorem from
the evaluator-fuel result, and both passed the parent ordinary build.

The induction must also prove packed-state bounds and the exact mod/div unpacking identities. These connect the recurrence to the existing two source-pass folds; they introduce no quantum semantics. The actual source specTriple must expose the proved scalable fuel expression, and its canonical caller must instantiate that fuel. If a registration path insists on fuel 64, the general row cannot be marked discharged through that path until the caller is migrated or a suitable fuel-independence theorem is proved. All nonrecursive layout/table guards already have arbitrary-residual-fuel evaluators and can be instantiated at the larger fuel.

This is an exact finite-register recurrence. It is not an assertion that finite cosets perform exact ideal modular multiplication. The separate coset/overlap/error theorems remain necessary to compare this state with the ideal modular-exponentiation state and obtain the final success bound.
