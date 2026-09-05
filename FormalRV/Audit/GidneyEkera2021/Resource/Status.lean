/-
  FormalRV.Audit.GidneyEkera2021.Resource.Status — §10″/§10′/§10: **WHAT IS AND IS NOT DONE, AND
  THE TWO SUPERSEDED COUNTS KEPT SO THE CORRECTION IS READABLE.**

  ⚠⚠ §10 AND §10′ ARE SUPERSEDED IN THEIR COUNTS BY §10″ (19 of 19) AND ARE KEPT ANYWAY.  A
  status paragraph that is quietly rewritten loses the evidence that the earlier reading was
  wrong; this lane has retracted two claims (§8 and §14j) and both retractions are only checkable
  because the superseded text is still here.

  It also carries the `#print axioms` block for §1-§13 — the trust base, printed where a reader
  can see all of it at once.

  Split out of `GidneyEkera2021/ResourceProof.lean` on 2026-08-26; content byte-identical.
-/
import FormalRV.Audit.GidneyEkera2021.Resource.Composites
open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- ⚠ `Binding` carries `ctxOf`; without it `geCtx` below elaborates to an `autoImplicit` and the
--   whole file type-checks about nothing.  That is why `autoImplicit` is OFF above.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §10″ ✅✅ **STATUS, 2026-08-25/c — 19 OF 19.  §10′ AND §10 BELOW ARE SUPERSEDED IN THEIR
COUNTS AND IN EVERY "OPEN"/"BLOCKED" SENTENCE THEY CONTAIN.**

⚠ READ THIS FIRST.  §10′ (below) says "13 of 19 welded, 6 open, and they are one chain"; §10 (below
that) says "ten welded / eight remaining".  **Both are the state of an earlier pass.**  The chain
§10′ names — `ge2021Unlookup` → `gLaRunwayAt` → `gLaRwAtLoaded` → `gMultiplyAddRwLoaded` →
`gModExpIdealLoaded` → `ge2021Ideal` — is CLOSED end to end:

**WELDED — 19 of 19:** `hadamards`, `holdCtrl`, `copyWindowTo`, `gExpAllMeasure`, `readout` (§9),
`gRunwayAdd` (§11), `powerProduct` (§12), `maskedPhaseFlips` (§13), `mulInPlaceConst` (§14),
`unaryQROMSegCoh` (§15), `mulFromLowConst` (§16), `cosetPrepFromZero` (§17), `gIdealIQFT` (§18),
`ge2021Unlookup` (§19), `gLaRunwayAt` (§20), `gLaRwAtLoaded` (§21), `gMultiplyAddRwLoaded` (§22),
`gModExpIdealLoaded` (§23), `ge2021Ideal` (§24).

**OPEN — none.**  ⚠⚠ But read what "welded" means before quoting the count:

* `specCostOK` constrains **5 of 9** keys.  `toffoli t clifford rot meas` are proved; `depth`,
  `width`, `ops` and `qubits` read as `True` and **nothing in this file proves them** — including
  `ge2021Ideal`'s own `qubits` line.
* Eighteen of the nineteen columns are `∀`-quantified in their gadget's arguments.  §24's SPEC half
  is `∀` in all fourteen parameters and both tables, but its CIRCUIT half is **at one point**
  (`ge2021Ideal_program_prices_at_fortytwo_peels`), because a `program` block has no
  `elab_call_idM` to peel symbolically.  That point is ADMISSIBLE — §24e — which is the property
  CainXu's whole-program weld lacked.
* This file proves the RESOURCE column only.  The `assumes`/`ensures`/`outcomes` halves are
  `SemanticProof.lean`'s business and are NOT touched here. -/

/-! ## §10′ ✅ **STATUS, 2026-08-25/b — §10 BELOW IS SUPERSEDED IN ITS COUNTS**

⚠⚠ AND §10′ IS ITSELF SUPERSEDED BY §10″ ABOVE (2026-08-25/c): the six columns it calls OPEN are
§§19–24 and all six are closed.  Kept for its MEASUREMENTS, which are still accurate; do not quote
its counts.

⚠ READ THIS BEFORE §10.  §10's "ten welded / eight remaining" is the state of the PREVIOUS pass.
This pass added §16 (`mulFromLowConst`), §17 (`cosetPrepFromZero`, re-closed) and §18
(`gIdealIQFT`), so the true counts are:

**WELDED — 13 of 19:** `hadamards`, `holdCtrl`, `copyWindowTo`, `gExpAllMeasure`, `readout` (§9),
`gRunwayAdd` (§11), `powerProduct` (§12), `maskedPhaseFlips` (§13), `mulInPlaceConst` (§14),
`unaryQROMSegCoh` (§15), `mulFromLowConst` (§16), `cosetPrepFromZero` (§17), `gIdealIQFT` (§18).

**OPEN — 6, AND THEY ARE ONE CHAIN:** `ge2021Unlookup` → `gLaRunwayAt` → `gLaRwAtLoaded` →
`gMultiplyAddRwLoaded` → `gModExpIdealLoaded` → `ge2021Ideal`.  ★ `gIdealIQFT` was the one
INDEPENDENT remainder and it is closed, so **every open column now has exactly one open dependency
below it, and `ge2021Unlookup` is the only open LEAF.**  ⚠ Naming the gadget the top is blocked on,
as the brief demands: **`ge2021Ideal` is blocked on `gModExpIdealLoaded`, which is blocked on
`gMultiplyAddRwLoaded`, which is blocked on `gLaRwAtLoaded`, which is blocked on `gLaRunwayAt`,
which is blocked on `ge2021Unlookup`.**  Nothing in that list is blocked on a RULE.

### ★★ WHAT `ge2021Unlookup` NEEDS — MEASURED OFF THE ARTIFACT ON 2026-08-25, NOT NAMED

Every number below was `#eval`'d off `geGadgets`/`geDefs` this session and is written down so the
next pass does not have to re-measure.

**The body is five calls, right-nested:** `powerProduct(w//2) ⨾ (powerProduct(w − w//2) ⨾
(ge2021UnlookPhaseup ⨾ (powerProductRelease(w//2) ⨾ powerProductRelease(w − w//2))))`.

**`powerProductRelease` — the cell and the Σ.**  `CZ(a, b)` PARSES TO `Circ.ctrl a (Circ.Rz b 0)`,
so its price is `crzCost 0 = { cliff := 3 }` (frozen).  The inner cell is
`H ⨾ (measure ⨾ cif (ctrl-Rz ⨾ X))` = `{ cliff := 5, meas := 1 }` — CONSTANT, so
`cost_unrollAsc_const` suffices and no varying-cell rule is wanted.  Inner trips `2^(k−1−i) − 1`,
outer trips `k`, and `Σ_{i<k} (2^(k−1−i) − 1) = Σ_{j<k}(2^j − 1) = 2^k − k − 1` (reflect, then the
same induction `sum_two_pow_sub_one` already does).  Adding the trailing `k` `CX`s and one `X`
gives `{ cliff := 5·(2^k − k − 1) + k + 1, meas := 2^k − k − 1 }` — **exactly `cliffPPRelease(k)`
and `measPPRelease(k)` as shipped.**

**`ge2021UnlookPhaseup` — the varying cell.**  Cell `H ⨾ (measure ⨾ cif (call maskedPhaseFlips(kL,
kH, ppLow, ppHigh, tOff·(W·2^kL) + i·2^kL) ⨾ X))` = `{ cliff := 2 + 3·czMaskedN kL kH tOffᵢ tb,
meas := 1 }`.  §13's `maskedPhaseFlips_elab_cost` is already stated at TWO environments, so
`cost_call_forRange_sum` instantiates it directly and `costN?_env_congr` is NOT on this path.
Σ over `i < W` gives `{ cliff := 2·W + 3·czUnlookup(W, w, tOff), meas := W }`.

**THE FUEL, COMPUTED FROM THE PARSED BODIES:**
  * `powerProductRelease_elab_cost` at `f + 10` (innermost `Rz` at `f + 1`, six `seq`/`cif`/`ctrl`
    levels, two `forRange`s, one `call`);
  * `ge2021UnlookPhaseup_elab_cost` at `f + 12` (`maskedPhaseFlips` at `f + 6`, then
    `seq`/`cif`/`seq`/`seq`, then `cost_call_forRange_sum`'s `+2`);
  * `ge2021Unlookup_elab_cost` at `f + 16`, with the five sub-calls at
    `powerProduct(f + 7)`, `powerProduct(f + 6)`, `phaseup(f)`, `release(f + 1)`, `release(f + 1)`.

**⚠⚠ ONE HYPOTHESIS IS NEEDED BY ONE HALF ONLY, AND IT IS NOT THE BLOCK'S `requires`.**
`powerProduct_elab_cost` carries `1 ≤ k` for a reason §12 already records: at `k = 0` the CIRCUIT
costs `{ cliff := 2 }` (the seed `X` and `CX`, empty loop) while `cliffPP(0) = 1`.  So
`ge2021Unlookup`'s CIRCUIT half needs `2 ≤ w` (to give both `w//2 ≥ 1` and `w − w//2 ≥ 1`), while
`spec ge2021Unlookup` requires only `0 < w` and its SPEC half holds at every `w`.  **State which
half; do not blur them, and do not narrow the `requires` to match — that would make it
unsatisfiable at `w = 1` while proving nothing.**

**⚠ THE ONE REAL TRANSCRIPTION COST.**  `toffPP_value` and `cliffPP_value` (§12) are stated at
`geCtxK`, a ONE-NAME context, rather than at a generic `Ctx` plus a sub-expression with its ℕ value
as a hypothesis.  `ge2021Unlookup`'s `resource` line reaches them through `toffPhaseup`,
`cliffUnlookup` and `measUnlookup` at the ARGUMENT `halfLo(w)`, not at a bare `.var "k"`, so the
`geCtxK` versions are unusable there and `*_gen` re-derivations are required.  That is the ONLY
reason §19 is not a mechanical copy of §13 + §12, and it is a transcription cost, not a rail hole.
★ The generic shape already exists twice in this file — `cliffCtrlAdd_shape_value` and
`relocAdder_coef_value` are exactly it.

### ✅⚠⚠ THE COSET-PREP FACTOR, **RE-DERIVED FROM A PROVED COST** — IT IS `1.96×`, NOT `53×`

§10.7's second bullet quoted `53×` for hours and then said the figure was "not merely stale, it is
DISPUTED", because the fixing commit's own message said `1.96×` and this lane had derived neither.
**§16 and §17 make the derivation possible for the first time**: `cosetPrepCost` and
`cosetPrepLowCost` are now PROVED to be the two circuits' costs, so the ratio is a fact about
proved quantities rather than about two commit messages.

  * before (`50b5e466`): `2·toffCosetPrep(bits) = 2·(2·(bits·2·bits) + 2·bits) = 4·bits² + 4·bits`
  * after:  `2·toffCosetPrep(bits, cm) = 2·(cm·2·bits + bits·2·bits + 2·bits)`

At `bits = 2048, cm = 38`: `33,562,624` → `17,096,704`, **ratio `1.963105`**.

**⚠⚠ AND THE TWO-PARAMETER SWEEP SETTLES WHAT KIND OF NUMBER IT IS** — the house rule is FLAT =
agreement, DRIFTING = our exponent is wrong, and a one-parameter sweep would have made this look
like neither:
  * sweeping `n` at `cm = 38`: `1024 → 1.927563`, `2048 → 1.963105`, `3072 → 1.975249`,
    `4096 → 1.981378`, `8192 → 1.990645` — **CONVERGES TO 2**;
  * sweeping `cm` at `n = 2048`: `19 → 1.981141`, `38 → 1.963105`, `57 → 1.945394`,
    `76 → 1.928000` — moves `2.7 %` across a `4×` sweep and stays under 2.
**The factor is exactly 2 in the leading term and bounded by 2 everywhere.**  ★ WHERE `53` CAME
FROM: `bits/cm = 2048/38 = 53.89` is the ratio of the two LOOP LENGTHS of the FIRST
multiply-accumulate.  Only that loop narrows — after the `accYSwapG` the source register holds
`cst·x mod 2^bits`, which is full width — so the gadget has `2·bits²` of full-width work left and
the whole-gadget factor can never exceed 2 no matter how small `cm` is.  **A ratio of loop lengths
was quoted as a ratio of gadget costs; that is the defect, and `mulFromLowConst_defines` is where
the artifact says only one loop narrows.**

⚠ CONSEQUENCE FOR THE FAITHFULNESS LEDGER: coset preparation is `0.6336 %` of the paper's own
`ec.eh_rsa(2048, 1e-3)` Toffoli total (`2,698,295,529.73`), down from `1.2438 %`.  The paper
EXCLUDES it as negligible (`main.tex:1008`), so the divergence SURVIVES the fix — it is halved, not
removed.  ⚠ §10.7's further claim that this term is "LARGER than the unlookup term the same script
keeps" is from a previous pass and was **NOT re-measured here**; treat it as unverified.

### ⚠ TWO RAIL BRIDGES ARE MISSING, AND THIS PASS COULD NOT ADD THEM

`evalF_min_nat` and a `max (A − 1) 0` bridge belong in `FormalRV/QParamSpec/QParamEval.lean` §5
beside `evalF_add_nat`/`evalF_sub_nat`.  Neither mentions any lane.  §18a states both LOCALLY,
`private`, because this pass owns exactly one file and a sibling agent owns the other paper's
column; adding them to the shared rail behind that agent's back is what the brief forbids.
**Reported rather than done.**  ★ The `max` one is not cosmetic: `evalF_sub_nat` genuinely does not
apply to `max(L − 1, 0)` (at `L = 0` the ℂ side is `−1`), so without it the `rot` key of
`gIdealIQFT` has no route to ℕ at all. -/

/-! ## §10 ⚠⚠ WHAT IS **NOT** DONE, SAID PLAINLY (⚠ COUNTS SUPERSEDED BY §10′ ABOVE)

1. **TEN COLUMNS ARE WELDED; EIGHT OF THE EIGHTEEN `resource` BLOCKS ARE NOT.**  The ten are
   `hadamards`, `holdCtrl`, `copyWindowTo`, `gExpAllMeasure`, `readout` (§9), `gRunwayAdd` (§11),
   `powerProduct` (§12), `maskedPhaseFlips` (§13), `mulInPlaceConst` (§14) and
   `unaryQROMSegCoh` (§15, 2026-08-25).  ⚠ The eight remaining are named in (5).
   ⚠⚠⚠ **`cosetPrepFromZero` WAS ON THIS LIST AND CAME BACK OFF IT ON 2026-08-25 — SEE §14j.**  It
   was not disproved: its subject CIRCUIT ceased to exist.  Commit `50b5e466` replaced
   `mulInPlaceConst` by `mulFromLowConst` inside `cosetPrepFromZero` (and took the file from 33
   gadgets to 35), and because a `.prog` edit does not invalidate the olean that parses it, FIVE
   `rfl` pins stayed green in the cache while being false against the artifact.  The next edit to
   THIS file — §15's, which had nothing to do with coset prep — forced the re-parse and all five
   failed at once.  ★ **THAT IS THE ARGUMENT FOR PINNING WITH `rfl` AGAINST THE PARSE**: the pins
   are what eventually said it.  ⚠ It is also the argument for the REBUILD MARKER at the top of this
   file, which was not bumped by the commit that moved the artifact.
2. **THE DIVISION RAIL HOLE IS CLOSED, AND IT WAS THE ONE NAMED.**  The previous pass recorded
   `readout` as blocked because its `meas` entry unfolds through `pieceCount` to `ceilDiv`, i.e. to
   `//` inside `SExpr.evalF`, with no ℂ→ℕ bridge for integer division.  `QParamEval.lean` §5 now
   ships `evalF_fdiv_nat` (plus `add`/`sub`/`mul`/`mod`), §9 is the first column through it and §11
   the second (through TWO `.app` levels).  The same lemmas are what `gLaRunwayAt`,
   `gModExpIdealLoaded` and `ge2021Ideal` will need.
3. ✅ **THE NON-CONSTANT-CELL HOLE IS CLOSED TOO, AND THIS SECTION USED TO SAY OTHERWISE.**  It read
   *"`gRunwayAdd`, `unaryQROMSegCoh`, `ge2021Unlookup`, `powerProduct` need a NON-CONSTANT cell
   rule … No such rule exists in the tree."*  `Grover.cost_unrollAsc_sum` and
   `Meaning.SpecCost.unrollAscSum` were re-derived on 2026-08-24 as the general form of the constant
   rule; §12 is this lane's first use.  ⚠ AND `gRunwayAdd` NEVER NEEDED IT — its cell is a constant
   `relocAdder` call and the real blocker was the four-level call descent (§11).  A blocker list
   that groups by SYMPTOM rather than by cause mis-attributes.
4. ✅ **THE ARRAY-Σ HOLE IS CLOSED, AND THIS ITEM USED TO SAY IT WAS "A REAL GAP, NOT EFFORT".**
   It read: *"`ge2021Unlookup`, `maskedPhaseFlips` and `cliffQROM`'s entries evaluate a `Σ` over an
   ARRAY read (`T`/`Tbar`), which needs the `.idx` arm of `evalF_sum_nat` bridged to
   `GPred.testBit` on the circuit side — a real gap, not effort."*  **THERE WAS NO MISSING RULE.**
   `evalF_idx_any` and `GExpr.eval`'s `.idx` arm both already existed, `FormalRV/QParamSpec/FormalRV.Examples.Lookup.Parsed.lean`
   already spends exactly this bridge, and what was actually missing was a CONTEXT carrying `arrs`
   — one `def`.  §13 closes `maskedPhaseFlips` through it.  ⚠ RETRACTED, and the lesson is the one
   `a-tally-is-not-a-text` records: a blocker asserted by name is not a blocker measured.
   ⚠⚠ **THIS ITEM USED TO END BY SAYING `unaryQROMSegCoh` WAS STILL BLOCKED — RETRACTED 2026-08-25.**
   It read: *"It is genuinely RECURSIVE, so it is fuel-bounded: a `∀ d` claim at a FIXED fuel is
   FALSE past that fuel, and no loop rule applies because there is no loop."*  Every clause of that
   is true and the verdict drawn from it is not: **THE FUEL DOES NOT HAVE TO BE FIXED.**  §15 states
   the column at `f + 6·d + 14` and proves it by induction on `d` with `f` generalised — the
   induction IS the recursion, and no loop rule is wanted.  The `clifford` key went through §13's
   bridge exactly as this item predicted; what was wrong was the word "blocked".
   ★ THE LESSON IS THE SAME ONE AS THE ARRAY-Σ RETRACTION DIRECTLY ABOVE: a blocker stated as a
   property of the OBJECT ("it is recursive") is not a blocker measured against the RAIL.  Two
   consecutive retractions in one item is a pattern, not an accident.
5. **THE REMAINING EIGHT, AS OF 2026-08-25.**  `ge2021Unlookup`, `gLaRunwayAt`, `gLaRwAtLoaded`,
   `gMultiplyAddRwLoaded`, `gModExpIdealLoaded`, `ge2021Ideal`, `gIdealIQFT`, and
   `cosetPrepFromZero` (re-opened, see (1) and §14j).
   ⚠⚠⚠ **AND NONE OF THE FIRST SEVEN IS A DIVERGENCE — ALL THREE THAT WERE TESTED AGREE EXACTLY.**
   Measured 2026-08-25 with `T[j] = (7j+3) mod 8` and `Tbar[j] = (5j+2) mod 4`, circuit cost against
   `Σ` of the block's own `resource` entries:
   * `ge2021Unlookup` at `(W,w,tOff) = (3,2,0)`: circuit `{t := 0, toff := 0, cliff := 35, meas := 3}`
     against `toffPhaseup(2) = 0`, `measUnlookup(3,2) = 3`,
     `cliffUnlookup(3,2,0) = 2·3 + 2 + 2 + 2 + 2 + 3·7 = 35`.  At `(5,4,1)`:
     `{t := 14, toff := 2, cliff := 92, meas := 7}` against `toffPhaseup(4) = 2`,
     `measUnlookup(5,4) = 7`, `cliffUnlookup(5,4,1) = 10+3+3+8+8+3·20 = 92`.  **BOTH EXACT.**
   * `gLaRunwayAt` at `(w,W,bits,gSep,pieceLen,tOff) = (2,3,4,2,2,0)`: circuit
     `{t := 77, toff := 11, cliff := 76, meas := 6}` against `toffLookupAdd = 3+8+0 = 11`,
     `measLookupAdd = 3+3 = 6`, `cliffLookupAdd = cliffQROM(2,3,0,0) + cliffRunwayAdd(4,2,2) +
     cliffUnlookup(3,2,0) = 25 + 16 + 35 = 76`.  **EXACT.**
   * `gIdealIQFT` — see the note at the end of this item; two widths, both exact.
   So the whole spine is EFFORT, not a rail hole and not a faithfulness gap.  ⚠ Saying that is not
   the same as proving it, and the columns stay OPEN until they are welded.
   ✅ **`mulInPlaceConst` AND `cosetPrepFromZero` CAME OFF THIS LIST ON 2026-08-25** (§14), and the
   reason is worth recording: this item called them "composite", which named the SYMPTOM.  The
   cause was a six-level call descent plus a cell whose cost moves with the trip index through a
   POPCOUNT — two shapes the rail already had (`cost_call_forRange_sum`, `Grover.sum_bitmask`), and
   NO missing rule.  ⚠⚠ Note what did NOT change: item (7)'s `53×` coset-prep divergence is
   UNTOUCHED by this.  The column proves the artifact is INTERNALLY CONSISTENT — its `resource`
   line is exactly what its circuit costs — and says nothing about whether that circuit is the
   PAPER's.  It is not: `mulAccConst` still runs `for 0 ≤ i < bits`.  A green column and a
   faithfulness gap are ORTHOGONAL, and this is the file's clearest instance of that.
   ⚠ **AND FIVE OF THOSE EIGHT ARE BLOCKED ON EACH OTHER, NOT ON A RULE.**  `ge2021Ideal` →
   `gModExpIdealLoaded` → `gMultiplyAddRwLoaded` → `gLaRwAtLoaded` → `gLaRunwayAt` →
   {`unaryQROMSegCoh` ✅ (§15), `gRunwayAdd` ✅ (§11), `ge2021Unlookup`} is ONE chain: every
   composite in it prices as a loop over the next, so the whole spine falls the moment
   `ge2021Unlookup` does — and as of 2026-08-25 `ge2021Unlookup` is the ONLY unproved leaf of it.
   ★ WHAT `ge2021Unlookup` NEEDS, MEASURED RATHER THAN NAMED: three sub-columns, none of them a new
   rule.  `powerProduct` ✅ (§12) twice; `ge2021UnlookPhaseup`, a `for i < W` whose cell is
   `H ; measure ; when(maskedPhaseFlips(…, tOff·(W·2^kL) + i·2^kL) ; X)` — a varying cell whose
   variation is the `tOff` ARGUMENT of an already-proved callee (`cost_call_forRange_sum`, and the
   `2·W` in `cliffUnlookup` is exactly the `H` and the `X`); and `powerProductRelease`, a
   `for i < k: for 1 ≤ S < 2^(k−1−i)` whose cell is `H ; measure ; when(CZ ; X)` at `{cliff := 5,
   meas := 1}` over `Σ_{i<k}(2^(k−1−i) − 1) = 2^k − k − 1 = toffPP(k)` trips — which is why
   `cliffPPRelease(k) = 5·toffPP(k) + k + 1` and `measPPRelease(k) = toffPP(k)` are the lines they
   are.  `gIdealIQFT` is the one INDEPENDENT remainder left.  ⚠ ITS CIRCUIT AND ITS SPEC WERE
   MEASURED TO AGREE ON 2026-08-25 at two widths — `(wExp,expWire,numMults,nA) = (2,0,3,2)` gives
   `{t := 6, cliff := 12, rot := 0}` and `(4,0,2,4)` gives `{t := 12, cliff := 32, rot := 12}`,
   both exactly `Σ_m {tIdealRead, cliffIdealRead, rotIdealRead}` — so it is NOT a divergence.  The
   blocker is SHAPE: its inner loop is `for (m·wExp//nA)·nA ≤ u < m·wExp + i`, a `forRange` whose
   LOWER bound is non-zero AND depends on the outer binder, and whose CELL (`ctrl u: Rz(t, d)`)
   costs `{cliff := 2, t := 2}` at `d = 1` and `{cliff := 2, rot := 2}` at `d ≥ 2`.  Two nested
   varying-cell loops with a case split inside the inner one; `cost_call_forRange_sum` applies at
   each level but the arithmetic reconciliation (a one-hot split of the inner range against
   `Σ_i min(len,1)` and `Σ_i max(len−1,0)`) is the work, and it was not attempted in this pass.
6. **`depth` / `width` / `ops` / `qubits` ARE NOT PROVED BY ANY OF IT** — `specCostOK` reads them as
   `True`.  §11's `gRunwayAdd` declares a `qubits` key and it is a `trivial`.
7. **THE IMPLEMENTATION DEFECTS FOUND ARE RECORDED, NOT FIXED.**  Three, all at the `.prog`, and
   all RE-MEASURED against `Library/1905.09749/source/anc/estimate_costs.py` on 2026-08-24 at
   `ec.eh_rsa(2048, 1e-3)` (`n = 2048`, `runway_sep = 1024`, `deviation_padding = 38`,
   `exp_window = mul_window = 5`, `n_e = 3029`, `toffoli_count = 2,698,295,529.73`) rather than
   quoted from a previous lane:
   * **the `+1 per piece` adder Toffoli** (§8/§8c).  `adder_depth = 2·1062 − 1 = 2123`, ours `2124`;
     per runway addition `4246` vs `4248`.  FLAT: `+pieceCount`.
   * **the `53×` coset-prep control loop.**  `mulAccConst` runs `for 0 ≤ i < bits`, charging `bits`
     controlled adders when only the low `cm` wires are non-|0⟩ — the factor is exactly
     `bits/cm = 2048/38 = 53.89`.  ⚠ NOT fixable in a resource pass: `toffMulAccConst` is SHARED
     with `spec mulInPlaceConst`, where the full-width loop is REQUIRED and correct.  It needs a
     second `cm`-wide gadget and a re-derived `ensures`.  ⚠⚠ AND BOTH SIDES ARE WRONG HERE: the
     paper EXCLUDES coset preparation as negligible (`main.tex:1008`), but at RSA-2048
     `2 · toffCosetPrep(2048) = 2 · (4·2048² + 2·2048) = 33,562,624` is **1.244 %** of the paper's
     own total — LARGER than the unlookup term the same script keeps.
     ⚠ **RETRACTED DIGITS, 2026-08-25.**  This line read `33,570,816`, which is not what its own
     expression evaluates to: `2·(4·2048² + 2·2048) = 2·16,781,312 = 33,562,624`, an excess of
     exactly `8,192 = 4·2048`.  The CONCLUSION is unchanged — `1.244 %` against `1.24 %` to three
     significant figures — which is precisely why a mistyped absolute is the kind of thing that
     survives a review: the sentence around it stayed true.  Re-derived from `cosetPrepCost`, which
     §14 then proved IS the circuit's cost, rather than re-quoted.
     ✅⚠ **THE ARTIFACT HAS SINCE BEEN CHANGED — AND EVERY NUMBER IN THIS BULLET IS NOW ABOUT A
     CIRCUIT THAT NO LONGER EXISTS.**  Commit `50b5e466` ("coset prep charged `bits` controlled
     adders where `cm` act — and it is 1.96x, NOT 53x") added the second `cm`-wide gadget this
     bullet said was needed: `cosetPrepFromZero` now calls `mulFromLowConst`, which runs
     `mulAccConstLow` over the low `cm` wires before the `accYSwapG` and the full-width
     `mulAccConst`.  RE-MEASURED 2026-08-25 at `(bits, cm, N, Ninv, k) = (3, 2, 5, 5, 1)`: the same
     call now costs `{ t := 252, toff := 36, cliff := 101 }` where it cost
     `{ t := 294, toff := 42, cliff := 115 }`.  ⚠ **THE `53×` FIGURE IS NOT MERELY STALE, IT IS
     DISPUTED**: the fixing commit's own message says the factor was `1.96×`, not `53×`.  This lane
     has NOT re-derived either number against `estimate_costs.py`, and until it does, neither the
     old `1.244 %` nor the new ratio should be quoted as this file's measurement.  ⚠⚠ And the
     `resource` line's own claim about the new circuit is UNPROVED — see §14j.
   * **the drifting lookup-addition COUNT** (`toffLaChain`).  Ours is
     `2·⌈n_e/wExp⌉·⌈reg_len/wMul⌉` with `reg_len = n + pad·pieceCount`; the script merges runways and
     windows `mul_in_bits = n + pad + 2` ONCE (`:168-170`), giving
     `⌈n_e·2·mul_in_bits/(wExp·wMul)⌉`.  Measured: `515,100` vs `505,965`, **ratio 1.018055** at
     `pieceCount = 2`; `1.053986` at `pieceCount = 4`; **`1.001287` at `pieceCount = 1`** — the
     positive control, which isolates the cause as the PER-PIECE padding rather than the nested
     ceiling.  Re-measured 2026-08-25 against the script itself; all three reproduce, and
     `pieceCount = 8` extends the family to **`1.128244`**.
     ✅ **AND THE WIDTH SWEEP THE PREVIOUS PASS NEVER RAN SETTLES WHICH KIND OF DEFECT THIS IS.**
     The house rule is *FLAT across widths = agreement, DRIFTING = OUR exponent is wrong*, and this
     gap DRIFTS across `pieceCount`, which is what made it look like an exponent error.  Holding
     `pieceCount = 2` and sweeping `n` instead (with `n_e ≈ 1.479·n`, `runway_sep = n/2`):
     `n = 1024 → 1.034515`, `2048 → 1.018055`, `3072 → 1.012656`, `4096 → 1.009762`,
     `8192 → 1.004948`.  It CONVERGES TO 1.  **Our exponent is RIGHT.**  The entire residual is the
     ADDITIVE `pad·pieceCount` against the script's `pad + 2` merged once — an `O(1/n)` term — so
     rung 4 (our transcription) and rung 3 (a different cost MODEL) are both excluded and the
     divergence is rung 2, the wrong VARIANT: we pad every piece, the script MERGES RUNWAYS.
     ⚠ That is a claim about which quantity is being counted, not about how it scales.  ⚠ A previous lane recorded that control as `6e−4`; the measured residual is `1.3e−3`,
     twice that, and the remainder is the double-ceiling plus the script's `+2`.
   ⚠⚠ The `toffLaChain` gap must NOT be "fixed" by rewriting `requires`: a previous lane established
   that this makes the `ensures` FALSE and contradicts a sibling conjunct, i.e. produces an
   UNSATISFIABLE `requires`, which passes every gate while proving nothing. -/

#print axioms geGadgets_count
#print axioms hadamards_defines
#print axioms holdCtrl_defines
#print axioms copyWindowTo_defines
#print axioms gExpAllMeasure_defines
#print axioms hadamards_elab_cost
#print axioms holdCtrl_elab_cost
#print axioms copyWindowTo_elab_cost
#print axioms gExpAllMeasure_elab_cost
#print axioms hadamards_R_count_parsed_holds
#print axioms holdCtrl_R_count_parsed_holds
#print axioms copyWindowTo_R_count_parsed_holds
#print axioms gExpAllMeasure_R_count_parsed_holds
#print axioms hadamards_column_is_satisfiable
#print axioms holdCtrl_column_is_satisfiable
#print axioms copyWindowTo_column_is_satisfiable
#print axioms gExpAllMeasure_column_is_satisfiable
#print axioms hadamards_unelaborated_call_refuses_to_price
#print axioms copyWindowTo_unelaborated_call_refuses_to_price
#print axioms gExpAllMeasure_unelaborated_call_refuses_to_price
#print axioms gRunwayAdd_circuit_costs_two_pieceLen_per_piece
#print axioms relocAdder_circuit_costs_two_n
#print axioms gRunwayAdd_resource_toffoli_is_the_parse
#print axioms regWidth_value
#print axioms readout_defines
#print axioms readout_elab_cost
#print axioms readout_R_count_parsed
#print axioms readout_R_count_parsed_holds
#print axioms readout_column_is_satisfiable
#print axioms readout_circuit_costs_twenty_one_measurements
#print axioms readout_unelaborated_call_refuses_to_price
-- §11 — the four-level composite
#print axioms toffRelocAdder_lookup
#print axioms cliffRelocAdder_lookup
#print axioms cuccaroMAJ_defines
#print axioms relocMajChain_defines
#print axioms relocUmaChainRev_defines
#print axioms relocAdder_defines
#print axioms gRunwayAdd_defines
#print axioms relocAdder_elab_cost
#print axioms gRunwayAdd_elab_cost
#print axioms runwayAdd_value
#print axioms gRunwayAdd_R_count_parsed
#print axioms gRunwayAdd_R_count_parsed_holds
#print axioms gRunwayAdd_column_is_satisfiable
#print axioms gRunwayAdd_circuit_costs_eighteen_toffoli
#print axioms gRunwayAdd_unelaborated_call_refuses_to_price
-- §12 — the non-constant cell
#print axioms sum_two_pow_sub_one
#print axioms powerProduct_defines
#print axioms powerProduct_elab_cost
#print axioms toffPP_value
#print axioms cliffPP_value
#print axioms powerProduct_R_count_parsed
#print axioms powerProduct_R_count_parsed_holds
#print axioms powerProduct_column_is_satisfiable
#print axioms powerProduct_circuit_costs_eleven_toffoli
-- §13 — the array-Σ cell
#print axioms czMasked_lookup
#print axioms bit_lookup
#print axioms maskedPhaseFlips_defines
#print axioms maskedPhaseFlips_elab_cost
#print axioms czMasked_value
#print axioms maskedPhaseFlips_R_count_parsed
#print axioms maskedPhaseFlips_R_count_parsed_holds
#print axioms maskedPhaseFlips_column_is_satisfiable
#print axioms maskedPhaseFlips_circuit_costs_twentyfour_clifford
#print axioms maskedPhaseFlips_unelaborated_call_refuses_to_price
#print axioms maskedPhaseFlips_refutes_a_table_blind_cost

end FormalRV.Audit.GidneyEkera2021.ResourceProof
