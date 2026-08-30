# HANDOFF — SOUNDNESS OF THE SPEC COLUMNS, AND THE ROAD TO SHOR

Written 2026-08-30. Everything below is measured or compiled, not remembered. Numbers come from
`python scripts/survey_basis_rows.py` (re-run it first; it takes ~1 min).

---

## 0. WHERE THINGS STAND

```
basis rows    : 70 of 70 proved, 0 OPEN
phase/sum/meas: 54 of 75 proved, 21 OPEN
outcomes col  :  2 of 14 proved, 12 OPEN     <-- where each paper's ALGORITHMIC claim lives
CORPUS TOTAL  : 124 of 146 blocks proved     <-- this is the STATE column only
```

Closed this session: `gLoop2` and `gUnloop2` (both rows, end to end, at the artifact's own lowered
call). Both are `<name>_row_at_the_lowered_call` in
`FormalRV/Audit/Gidney2025/Semantic/{Loop2,Unloop2}RowCorrect.lean`.

**Build with `LEAN_NUM_THREADS=2 lake build …`** — the lakefile says so, and the default
parallelism crashes workers with `0xC0000142`. Lake 5.0 has no `-j`.

---

## 1. ⚠⚠⚠ THE ONE THING TO UNDERSTAND BEFORE PLANNING ANYTHING

**Closing all 21 open `specTriple` rows would NOT prove Shor.**

`specTriple` reads `assumes`/`ensures`. Each paper's actual claim — the success probability — is in
`outcomes`, a *different column*. The proof that this matters is already compiled:

> `FormalRV/Audit/SemanticEnforcement.lean:133` — `cskip_satisfies_the_gidney2025_row` :
> **`Com.cskip`, the empty circuit, satisfies `specTriple` of Gidney-2025's top-level block.**

Because that block's `ensures` is ancilla cleanliness. So a green state column is compatible with a
program that computes nothing. Plan both columns, or plan the wrong thing.

---

## TASK 1 — SOUNDNESS: "IF IT CHECKS, THE NUMBER IS RIGHT, AND IT ISN'T VACUOUS"

Two independent halves. Neither needs full PL machinery; both need one theorem each.

### 1a. RESOURCE SOUNDNESS — the cost model vs the circuit that runs

**The defect class.** `Circ.costN?` (`FormalRV/QParam/GateLang.lean:2077`) is a **purely syntactic
walk over the `Circ` AST**. I searched for any theorem relating it to `toBaseCom`, `c_eval`, gate
content or denotation: **there is none.** So all 77 proved resource columns say only

> the AST-walk's tally equals the number written in the `.prog`

and *nothing* says that number is the gate count of the circuit that runs.

**It is already known to be wrong somewhere.** `crzCost` prices `.ctrl q (.Rz t k)` as 2 rotations
+ 2 CNOTs; the lowering arm for that same node emits a 5-leaf term — **3 `app1` + 2 `app2`**.
`01_primer.prog`'s `rungCell` declares `rot: 3` and the `.prog` is the one that is right (a
controlled phase puts a rotation on the control too). See memory
`crzcost-prices-two-rotations-where-the-lowering-emits-three`.

**The theorem to prove.**

```lean
c.toBaseCom aenv dim env off = some C  ∧  c.cost? env aenv = some k
  ⟹  Rcount C = fR k  ∧  CNOTcount C = fCNOT k
```

⚠ **It cannot be a five-field equality, and this is the wrinkle that will bite you if you don't
read it here.** `BaseUnitary` (`FormalRV/Core/QuantumGate.lean:39`) has exactly two constructors —
`R : ℝ→ℝ→ℝ→ BaseUnitary 1` and `CNOT : BaseUnitary 2`. The lowered circuit **cannot distinguish a
T from an H from a Toffoli**; they are all compiled to `R`/`CNOT`. So the semantic side supports a
*leaf census only*, and `fR`/`fCNOT` are the gate model's own lowering ratios (read them off the
lowering arms — do not invent them).

Both counters are easy: `Com` is `cskip | useq | embedU | meas`, `UCom` is
`seq | app1 | app2 | app3`.

**Expected outcome, and it is the point:** the induction will **fail at the `.ctrl` family**. That
failure is the `crzCost` defect, surfacing as a proof obligation instead of as a human noticing a
row. Fix `crzCost` to match its own lowering's `(3,2)` census, then close the arm. Afterwards any
cost-model edit that drifts from the lowering stops compiling.

### 1b. SEMANTIC NON-VACUITY — "proved, and not vacuous"

For `specTriple`/`specOutcomesOf` there is no correctness gap: they are *defined* by `c_eval`, the
channel semantics. The only gap is **vacuity**, and it has bitten repeatedly:

- `ehGoodPair(m,l,d,0,0)` is TRUE, so all three papers' `Pr[…] ≥ 1/8` held with probability ONE for
  a zeros-output circuit (repaired `4070f5ab`, and now a theorem — see below);
- a `requires` band overlap zeroes the `ensures` projector, making it FALSE not merely unproved;
- a floored `toI` turned `Pr = ½ ≥ 0` into `0 = 0`.

**The theorem to prove:** a *generic* one, instantiated per block — not 146 bespoke ones:

```lean
-- if a block's outcomes bound is positive and its event excludes the all-zero record,
-- then the trivial circuit cannot satisfy the block
theorem trivial_circuit_cannot_satisfy (b : SpecBlock) … : ¬ specSat b de fuel genv aenv Com.cskip efuel
```

The ingredients already exist and are proved, in
`FormalRV/Audit/ShorSucceedsWithBoundedProbability.lean`:

- `zeros_record_fails_the_event` — an all-zero register does not satisfy the artifact's event;
- `bandRead_zero_regs`, `wordRev_of_zero`, `event_forces_nonzero_first_word`;
- `evalF_one_eighth` — the bound really is `1/8`, not an uninterpreted `SExpr`.

⚠ **OWNER'S ARCHITECTURAL RULE, LEARNED THE HARD WAY THIS SESSION.** I started adding a `refutes`
COLUMN to the `.prog` for this. It was **rejected and reverted**, correctly:

> "If it is really necessary to prove something else, except for what already exists in QParamSpec
> (ensure/assume/outcome), then it should ALSO be included in one of them and explicitly written in
> QParamSpec. Everything you prove must directly come from Parsed QParamSpec, written in QParamSpec
> syntax, directly exposed in the `.prog` file and easily reviewed by a human."

So: **do not add spec syntax.** Non-degeneracy goes *inside* `ensures`/`assumes`/`outcomes`, exactly
as the 2026-08-29 zeros repair did it (`∧ wordRev(mx, c[cb,cb+mx)) ≠ 0`). A theorem *about* the
parsed columns (like `¬ specSat … cskip`) is fine — it invents no obligation, it derives a property.

---

## TASK 2 — THE SEMANTIC SPECS, AND THE ROAD TO SHOR

### 2a. The 21 open `specTriple` rows

```
80_CainXu2026 : cainxu2026
70_Gidney2025 : gidney2025 · gApproxModexp · gOnePrime · gLoop1 · gLoop3Step · gLoop3
                gLoop4Step · gLoop4 · gUnloop3Step · gUnloop3 · lookupPP
                gidneyCompare · tailAfterPrimes
60_GE2021     : ge2021Ideal · gModExpIdealLoaded · gMultiplyAddRwLoaded · gLaRwAtLoaded
                gLaRunwayAt · ge2021Unlookup · gIdealIQFT
```

**Start with `lookupPP`** — it gates four of the others. Then `gLoop3Step`→`gLoop3` and
`gLoop4Step`→`gLoop4`, which are the same shape as the `gLoop2` lane just closed.

**THE LOOP-ROW RECIPE (four files, reusable verbatim).** See memory
`the-loop-row-recipe-three-columns`, and `Loop2Row`/`Loop2LoopValue`/`Loop2FoldState`/
`Loop2RowCorrect` as the worked example:

1. **STATE** — `MxLC_foldl` at the artifact's layout, plus the lowering (`elab_call_idM` →
   `elab_forRange_at` → `toBaseCom_unrollAsc_lt`).
2. **VALUE** — the `ensures`' function evaluated. ⚠ a recursive `define` is FUEL-BOUNDED and past
   the fuel reads `= 0`; cost is **2 per level** on top of the step's own — hence `2*k + F + 5`,
   never a numeral.
3. **JOIN** — the ledger's bit-action, read at every band wire, IS that fold.
4. **ROW** — `specTriple_of_basis_mixture` + `writer_proj_support`.

⚠ Traps that each cost a build cycle, all recorded in that memory: bound every per-trip hypothesis
by the trip count (bit **three** times, once fatally); write the trip index as `(D-3-u)+2` not
`D-1-u`; a 3-factor `ensures` is free *if* the step lemma is a whole-basis-function equality; a loop
can never cite its step's ROW (the binder is the step's own register width) — compose through the
width-generic MAP lemma.

⚠ `gQftMeasure` declares **no `ensures`**, so `specTriple` reads it as **False**. It is
*unstatable*, not open. Adding an `ensures` is a decision about the artifact — ask, don't invent.

### 2b. The road to Shor — this is the part that actually matters

Already proved, in `FormalRV/Audit/ShorSucceedsWithBoundedProbability.lean`:

- `<paper>_succeeds_with_probability_at_least_one_eighth` for all three papers — given the
  artifact's own `outcomes` row, the **lowered** program assigns Born probability **≥ 1/8** to the
  event the artifact names;
- `<paper>_factors_N_with_probability_at_least_one_eighth` — plus Ekerå–Håstad (assumed as the
  papers assume it), any satisfying record yields a proper nontrivial divisor of `N`;
- `zeros_record_fails_the_event` — the bound is unreachable by a circuit that computes nothing.

**The single remaining hypothesis is `hMeasuredOutcomesRow : specOutcomesOf gTopReq …`** — the
top-level block's *outcomes* column. Discharging it is the paper's own quantum analysis (QFT peak +
the Ekerå–Håstad distribution). It is **not** implied by any number of `specTriple` rows.

Two proved outcomes columns exist as models of how it is done at all: `dj_outcomes` and
`Gidney2025/Semantic/MzOutcomes.mzDescending_outcomes`.

---

## 3. STATE OF `specSat` — READ THIS BEFORE TOUCHING THE OBLIGATION

`Meaning.specSat` now lives in **`FormalRV/QParamSpec/ProgramSatisfiesItsSpec.lean`**, deliberately
downstream of every column checker, and conjoins six things: lowers, `specTriple`, `specCostOK`,
`specLayeringOK`, `resourceIsFullyMeant`, `specOutcomesOf`.

It was moved because a meaning file cannot conjoin a checker it cannot see — that file-order defect
is why 321 written `.prog` lines bound nothing. **Rule now encoded: the whole obligation sits
downstream of every checker.** Put a new checker anywhere; conjoin it there.

Three `specSat` defects were found and fixed this session, all by *welding* it rather than reading
it:
1. it never set `rbase`, so every `c`-space band was read at wires `[0,…)` — the *padding* band;
2. it quantified the semantic env `e` and the elaboration env `env` **independently**;
3. it could not see two of its own checkers.

`blockCtx_is_djCtx : blockCtx djReq djDefs 64 dim env = djCtx dim env := rfl` is the evidence (1)
and (2) were corrections and not preferences: DJ, the only lane with all four columns, had been
building the right context all along.

### Live, recorded, NOT done

- **`ops` (122 `.prog` lines).** Meaning is *measured*, not chosen: `ops = toffoli + clifford + rot
  + meas`, **38/38** literal blocks (rivals 16/38, so the test discriminates). The arm and the
  `SpecCost.unrollAscSum` branch it needs (three `← Finset.sum_add_distrib`) are written out in
  `FormalRV/Audit/SpecLinesThatBindNothing.lean` §3. **Cost: 64 proof sites**; the literal lanes are
  one-line `exact`s, the `Arithmetic/Corpus/*` lanes are symbolic and need per-site arithmetic.
- **`width` / `qubits` (96 lines).** Of the 17 blocks writing both as literals they AGREE in only 7,
  so they are two DIFFERENT quantities. **Do not guess** — this needs a semantics decision, then a
  wire-footprint function.
- **The `pevalAt` / `elabAt` entry-point mismatch.** The resource column *and* the layering column
  are proved over `Circ.pevalAt`; `specSat` walks `elabAt`. Only a `#guard` connects them for DJ.
  Named as `hCostEntryPoint` / `hLayeringEntryPoint` in
  `FormalRV/Audit/SpecSatWeld.lean`. **One bridge discharges both.**
- **Staleness.** 123 `.lean` files parse a `.prog` at elaboration time; CI force-re-elaborates
  **7**. Lake's module trace is source-hash + imports, and the `.prog` is neither — so 116 files can
  hold a *stale* parse while a human reviews new text. Design fix: make the `.prog` a Lake build
  input. (No round-trip parser property exists either.)

---

## 4. HOUSE RULES THAT ACTUALLY EARNED THEIR KEEP

- **Nothing counts as done until something downstream consumes it.** Every defect this session was
  found by *using* a definition, never by reading it. `specSat` was wrong in three ways for exactly
  as long as it had zero consumers.
- **Numerical test first.** Every arithmetic claim here was swept in Python before being stated in
  Lean, and it caught a false anti-vacuity control (`gUnloop2`'s domain is `2^D`, not the forward
  block's `modulus·2^(D-cl)`; there IS one fixed point).
- **A control must discriminate.** Ship the witness where the two readings disagree, not a restated
  claim. I shipped an `X = X` control this session and had to replace it.
- **Names must say what they do** (owner's rule) — including hypothesis binders. `hprog` was
  rejected; it is `hMeasuredOutcomesRow`. Terse lane names `l2F`/`u2M`/`l2Cell` are flagged for the
  same treatment when next touched.
- **Every theorem: `#print axioms` clean, no `sorry`, no `native_decide`, plus a control that FAILS
  if the hypothesis is dropped.**
- **A proof about a spec that does not come from a file has no standing.** Take a parsed block and
  modify it (`{ b with resource := … }`); never build a `SpecBlock` by hand.
