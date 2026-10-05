# The Gidney2025 forward fourth loop is proved: `gLoop4Step`, `gLoop4` (2026-09-15)

Two rows, four modules, all on the cells rail, every callee row consumed as its parsed `Block`:

| row | lowering (fuel) | cells module | what it consumes |
|---|---|---|---|
| `gLoop4Step` | `HoareLoop4StepLowering.call_lower` (`G + 34`) | `HoareLoop4StepCells` (`parsed_contract`) | the nine-statement arithmetic prefix is the fourth-loop modules' own `HoareLoop4LookupPrefix.parsed_prefix_with_frame` (copy ROW, lookup ROW, subtract, readout ROW, inline add-back), whose accumulator word is shown to be the ensured one (`prefix_value`); the row's own table law — its first `requires` conjunct — is read numerically (`law_numeric`: the ANF word at the step's cube is the encoded two's-complement subtraction operand of the logical contribution, by `AnfFold.lookupVal_value_at` and `HoareContributionValues.lookup4_app_value`); then the conditional comparison block (the second lookup ROW, the comparator ROW read at a Dirac amplitude, the readout ROW; nothing runs on the `0` branch), the two power products (`pp_core`), the two record-conditioned vents (diagonal: `phase_core`), the two releases, the uncopy ROW — each framed by the untouched cells |
| `gLoop4` | `HoareLoop4LoopLowering.call_lower` (`G + 36`) | `HoareLoop4LoopCells` (`parsed_contract`) | the step's ROW once per trip at `stepCtx` (the loop binder, the trip's table offset `tOff + j*2*2^w4` and record base `cb + j*S`, the running accumulator); its `requires` from the loop's own: the arithmetic guard by `HoareLoop4Admission.step_requires_of_loop`, the trip's table law read numerically from the loop's law (`step_law_of_loop`, both laws through one `law_cmp_iff`); `Triple.range` over "address and products clean, the accumulator at the prefix sum, residue and rails kept, the bands of the trips not yet run clean", the later bands riding through a trip by `ComAvoids` of the whole step command (`step_avoids`, the seventeen statements); the accumulator advances by `step_accumulator_at_prefix`, the ensured word is `loop_accumulator_value` — the parsed `(acc0 + Σ_j lookup4Val) % trunc` |

**The accumulator binder is not a formal of the step.** The loop's trip command must not depend on
the binder `acc` (the fold is fixed before the binders are chosen), yet the step's `Block` is stated
at values that carry it. `HoareLoop4LoopLowering.step_cmd_irrelevant` settles this from the
uniqueness of the lowering: the parsed call lowers to `some (command (stepValues v j a))` for every
`a`, so the commands are equal — no unfolding of the seventeen statements through a
string-literal `match`.

## The source repair (in `Gidney2025.prog`, reversible byte-for-byte)

**The fourth-loop rows had no table law** (`scratchpad/fix_gidney_l4law.py`, before-copy
`tmp/Gidney2025.prog.before_l4law`). Both rows ensured the LOGICAL contribution
`lookup4Val(w4, i, j, window)` while nothing in any `requires` related the ANF table `Tanf` — the
word `lookupPP` actually adds — to that value; with an arbitrary table the rows are false.
`gLoop3` states its law in `requires` ("Bind the actual ANF cubes to the author's logical tables");
the fourth loop never did. This is a **spec bug, not a transcription bug**: the paper's tables are
the loaded ones, and the sentence the paper relies on was simply missing from the two rows. The
repair states the same law at the step's cube,

```
∀ addr < 2^w4 . lookupVal(w4, f+1, tOff, addr)
                 = (2^(f+1) - ((trunc - lookup4Val(w4, i, j, addr)) % trunc)) % 2^(f+1)
```

and at every trip's cube for the loop (`∀ j < W4`, at `tOff + j*2*2^w4`). The zero contribution
encodes zero, not `-trunc` (the inner `% trunc`), which is what `HoareModAddBackChain.result_encoded_subtraction_mod`
needs.

**What the repair costs the chain above.** `gOnePrime` (and `gPrimes`, the program) do not carry
this law — nor `gLoop3`'s. The admission `HoareLoop4Admission` therefore now concludes the
ARITHMETIC part of a callee's `requires` (`loop_arith_of_one_prime`, `step_arith_of_loop`,
`step_requires_of_primes`); the full `requires` needs the law as an explicit hypothesis
(`loop_requires_of_one_prime … hlaw`, `step_requires_of_loop … hlaw`). The table laws are the
caller's open obligation: closing `gOnePrime`'s row will have to carry them (a further `.prog`
edit up the chain, the same shape as `gLoop3`'s), exactly as the third loop's law already is.

Refresh: `scripts/build/build_hoare.py --source-directory FormalRV/Audit/Gidney2025` on the four target
modules (`tmp/l4law-build.log`); the other `HoareLoop4*` readers were re-plumbed by hand to the
split `requires` (`step_requires_split`, `loop_requires_split`, `step_guard_iff`, `loop_guard_iff`).

## Two things worth keeping

- **A guard is a `structure`, not a 18-tuple.** `HoareLoop4StepCells.Layout` names every conjunct
  of the step guard and the power facts every window argument needs (`w4 < 2^w4`,
  `half < 2^half`, `rest < 2^rest`, `2^half + 2^rest ≤ 2^w4`, …); every fit and every avoid lemma
  takes `(h : Layout v)` and reads `h.field`. Destructuring with `obtain … := h` clears `h`, which
  had broken every later use in a long proof.
- **`omega` atomizes a ℕ subtraction under a literal product.** `2 * (2^w4 - w4)` becomes `2 * t`
  with `t` opaque, so `twoLk`, `cmpBase`, `mx2Base`, `relBase` are never unfolded in an `omega`
  goal: the `pos_*` lemmas spell them as sums of `lk = 2^w4 - w4 - 1` at the top level.

**What is NOT claimed.** The loaded tables (`Tanf`/`Tbar` through `aenv`; the loop's `Block`
carries `aenv.find? "Tbar" = some ("Tbar", tb)` as a hypothesis, as the step's lowering does);
the table laws above `gLoop4` (see the paragraph above); the phases of the record-conditioned
vents (diagonal, absorbed); no outcomes column.

**Validation.** `lake --no-cache build FormalRV.Audit.Hoare` **4678 jobs, verified**, 1252 frozen inputs, 153 clean checks and 53 dependency gates all found accepting in the build log (`tmp/l4-validation.json`, log `tmp/l4-aggregate.log`); the law repair reverses in 2 edits, byte-exactly. Fresh implementation census afterwards (`tmp/impl-census-report-l4.json`): Gidney2025 49 spec rows, 47 with an implementation theorem, 2 without.

## What this leaves

Gidney2025 rows still without an implementation theorem: `gQftMeasure` (a superposition readout:
the outcomes lane) and `gApproxModexp` (the top unit: `scatterBand ⨾ gPrimes ⨾ tailAfterPrimes` on
the coherent lane). Above them, the table laws of the third and fourth loops must be carried by
`gOnePrime`/`gPrimes`/the program before the chain can discharge every row's `requires` upward.
