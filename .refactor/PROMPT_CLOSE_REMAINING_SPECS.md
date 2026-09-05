# CLOSE THE REMAINING CORPUS SPECS

**Read this file, then `MEMORY.md`'s standing rules. Do not quote a number you have not run.**

```
python scripts/survey_basis_rows.py          # the ONLY number you may quote
python scripts/check_record_slot_disjoint.py # measuring blocks whose spec cannot be true
```

---

# §0. CORRECTIONS OF 2026-08-24 (pm) — **THIS SECTION SUPERSEDES §1 AND §4 BELOW**

Both ledger scripts were **broken in scope**, and the bucket table below was **wrong in three
places**. Everything in this section is either a compiled `#eval`/`rfl` against a clean
3724-job build, or a citation to source; nothing here is argued from prose. What did NOT compile
is labelled as such.

## §0.1 Both ledgers were lying, in opposite directions — FIXED, `d6a3212a` + `63a53da7`

* `check_record_slot_disjoint.py` globbed `Corpus/*/*.prog`. The paper lanes moved to
  `FormalRV/Audit/<Paper>/` and the guard **silently stopped scanning them**: measuring units
  `42 → 10`, refusals `10 → 1`, **exit code 1 in both cases**. §5's "10 real refusals" had
  vanished from the output. Now walks `FormalRV/` + `Exercise/` whole.
  ⚠ The script already said *"GLOB, never a hand-written file list"*. **A glob rooted at one
  subtree is a hardcoded path with extra steps.**
  ⚠ §5's composition was also wrong: the 10 are **not** all in GE2021/Gidney2025 (that is 8).
  The others are `cxExpMeasure` (`80_CainXu2026`, never guarded) and `measurePhase` (`50_Shor`).
* `survey_basis_rows.py` printed *"OPEN basis rows"* only, and basis has been 34/34 since the
  morning — so that cell read `-` on every line while 13 rows were open. It now names them.

## §0.2 ★★★★ **SEVEN OF THE 13 OPEN ROWS CANNOT BE *STATED*** — this re-prices §4b

`specTriple <Req> …` needs a `Req`, i.e. a `qparmspec_def`. Seven open blocks have none anywhere
in the tree (`grep 'for "<block>"'` → 0; my first grep said `groverIterate` was bound and that was
a **`qppm_spec_def` from a `.qppm`**, a different rail). Two grades, very different cost:

| grade | rows | cost |
|---|---|---|
| lane bound, block lacks its `Req` line | `groverStep`, `groverIterate`, `groverProgram`, `gadgetPaper` | ONE line each — **and all four `qparmspec_def`s ELABORATE (compiled)** |
| **no binder file for the lane at all** | `lookup`, `unaryQROMCoh`, `unaryQROMSegCoh` | a whole `Corpus/Lookup/Proof.lean` is owed |

`40_Lookup.prog` is the one corpus `.prog` with no `qparmspec_defs` table; `Corpus/Lookup/` has
no `Proof.lean`.

⇒ **§4b's "one arm unblocks FOUR rows" is wrong. It unblocks ONE statable row (`gadgetPaper`).**
⇒ ⚠ **AND IT UNDERMINES §4b's CITED REFUTATION.** `lookup` is recorded as "genuinely refuted (a
compiled `¬ specTriple`)". With no `qparmspec_def` for it, any such proof is necessarily over a
HAND-BUILT sibling env (`LookupParsed.lean` uses `lookupGenv`) — so by this file's own rule 5 it
is **not about the corpus**. Do not cite it as settled until the lane exists.

## §0.3 The bucket table, CORRECTED — by `Assertion.asWriter`, compiled

`specTriple` dispatches on `Assertion.asWriter ensures`: `some w` → band STABILISATION (a
measurement on unnamed wires is harmless); `none` → full `dim`-wire RANK-ONE density equality.
That single `#eval` decides bucket B membership. Measured:

| row | `binders` | `asWriter ensures` | arm | measures? | bucket |
|---|---|---|---|---|---|
| `groverStep` | `[("α",none)]` | **none** | equality | no | **A** |
| `groverIterate` | `[("α",none)]` | **none** | equality | no | **A** |
| `groverProgram` | `[]` | **some** | **stabilisation** | yes | **A** |
| `gadgetPaper` | `[("α",none)]` | **none** | equality | **yes** | **B** |

★ `groverProgram` was listed as bucket A on a guess; it IS A, and now for a compiled reason —
its `ensures` is the bare writer `|0⟩_q[0,rec+n)`, so the stabilisation arm ignores the record
band. ★ `groverStep`/`groverIterate` sit on the *equality* arm but never measure, so it is sound
for them — **and an equality composes by transitivity**, which is the proof route.

## §0.4 ★★★ THE GROVER LANE'S GATING FACT IS SETTLED — the olean holds the FIXED `l1Update`

`prog-edit-does-not-invalidate-the-olean` made §4a's repair unverified. `#eval` on **`grDefs`**,
the exact constant the proved rows are stated over, printed:

```
(SExpr.appFun "grvMark" [s, α] x).sub
  (((lit 2).mul (sum "y" (2^n) (appFun "grvMark" [s, α] y))).div (2^n))
```

That is the written-out form of `e4bb41dc`. **No stale-olean problem; the lane is safe to prove.**

## §0.5 ⚠ `groverStep` and `groverIterate` are **NOT** "field-for-field equal"

Compiled: `pStepReq.assumes/.ensures/.requires/.binders = pIterReq.…` all four `rfl` **PASS**.
But `pStepReq = pIterReq` **FAILS** — *"not definitionally equal"*. Some other field differs (the
`name`, at minimum). So do **not** state the transfer as block equality.
The right statement is at the obligation level, because `specTriple` reads only
`binders`/`assumes`/`ensures`:

```lean
theorem specTriple_step_iff_iter … : specTriple pStepReq … C = specTriple pIterReq … C := rfl
```

⚠ **THAT ONE IS NOT YET COMPILED** — a concurrent session's `Parser.lean` edit destroyed the
oleans mid-probe (see §0.8). It is the first thing to run next session.

## §0.6 `gadgetPaper` is CLEAN bucket B — and `Rz(q,0)` is `Z`, not the identity

`Parser.lean:1272` parses `Z(q)` as literally `Circ.Rz q (.lit 0)`; the proved `rzLadder` row
fixes the convention (`n` × `Rz(q0,j)` ⟶ `ω(-n, 2^(j+1))`; at `j=0` that is `-1`). So
`when c[cb]: Rz(d+i,0)` is a **Z-mask on every data qubit, and it is load-bearing**:

* after the CX fan-in `a` holds the parity `p(x)`; after `H(a)`, `Σ_x α(x)|x⟩(|0⟩+(-1)^{p(x)}|1⟩)/√2`
* outcome `m` ⟶ `Σ_x α(x)(-1)^{m·p(x)}|x⟩|m⟩_a`
* on `m=1` the Z-mask contributes a second `(-1)^{p(x)}`, cancelling it; `X(a)` resets `a`

Both branches return `Σ_x α(x)|x⟩⊗|0⟩_a`. **The spec is TRUE on the data band and the ancilla.**
Only the record wire `cb` carries the 50/50 mixture the `ensures` grammar cannot name. So
`gadgetPaper` has exactly one defect (the missing marginal arm) and no second one — and anyone
who "simplifies" `Rz(d+i,0)` to a no-op **breaks the `m=1` branch**.

## §0.7 `shor` does NOT inherit `measurePhase`'s slot defect — the mechanism, at source

`resolveRecArgs` → `Circ.rebaseRecArgs` (`Parser.lean:2396`) rewrites `.call` args **only in
PROGRAM bodies** ("⚠ Gadget bodies are NOT touched: a gadget's base is its own `cb` parameter"),
and `.lit 0` is special-cased to the program's declared `q:` width **exactly**. The argument
position comes from `recBaseRoundL`, which extracts the record-base **variable name** from the
slot expressions (`c[cb+i]` ⟶ `cb`) and finds *that name's* index in `d.params`.
⇒ for `measurePhase(n, base, rec, cb)` the index is **3, not 1** — the two literal zeros in
`shor`'s `measurePhase(m, 0, rec, 0)` cannot be confused. `cb` becomes `rec + m`, putting records
at `rec+m … rec+2m`, which is exactly what `shor`'s `requires rec + m + m ≤ dim` accommodates.
**The gadget row's own `cb` is un-rebased and unconstrained — that is where the defect lives.**

⚠⚠ **CORRECTION (same session): the conjunct I first named here, `rec + n ≤ cb`, IS WRONG — it is
both over-strong and INSUFFICIENT.** Over-strong because `base + n ≤ rec` is already a conjunct, so
the lower bound only needs `base + n ≤ cb`. Insufficient because **nothing bounds the record band
from ABOVE**: at `cb = rec + n` you need `rec + 2n ≤ dim`, and the existing `rec + n ≤ dim` does not
give it. A row proved with my conjunct alone would be **false at `cb ≥ dim`**.

★ The repair is the pair `mz` was given on 2026-08-24, conjunct for conjunct:

```
base + n ≤ cb        -- record band strictly above the data band   (mz's `q0 + 1 ≤ cb`)
cb + n ≤ dim         -- record band inside the machine             (mz's `cb + 1 ≤ dim`)
```

★★ **AND `measurePhase` IS BUCKET E, NOT C.** `#eval` says
`(shMeasurePhaseReq.ensures.bind Assertion.asWriter).isSome = TRUE`, so it takes the
`satisfiesWriter` **stabilisation** arm — it is the `mz` shape and is *not* false-by-construction.
Its whole proof route is already built and compiled (`ez_mzInto` → `ez_unrollAsc_release` →
`kz_unrollAsc`/`kz_X` → `satisfiesWriter_ketConst_of_support`). **Two `requires` conjuncts are all
that stand between it and a green row.** The SPEC half is the defective one; the circuit is `n`
copies of the blessed `Circ.mzInto` cell.

⚠ Compiled: `mp_pre_admits_collision` shows the parsed precondition admits
`{dim↦4, n↦2, base↦0, rec↦2, cb↦1}`, and `mp_lower_collide` (`rfl`) shows the lowering there is
`meas 0 (X 1) ⨾ meas 1 (X 0) ⨾ meas 1 (X 2) ⨾ meas 2 (X 1)` — the record wire of cell 0 **is** data
wire `base+1`. ⚠ The last step (that this makes the block FALSE at `x = 3`) is **argued, not
compiled** — `c_eval` is noncomputable so `decide` is unavailable. It is the identical failure the
`mz` docstring records for the pre-2026-08-24 `q0 = 0` case.

⚠ **AND THE PATH IN §4c IS WRONG.** It is `FormalRV/Core/ControlCompile.lean`, **not**
`FormalRV/QParamSpec/Core/…`. That file says adequacy is open in terms, and adds that the file it
used to cite — `FormalRV/QParam/CtrlRewire.lean` — **has never existed**. `shor` stays bucket C,
and the confirmation is sharper than §4c: the lowering SUCCEEDS, so the hole is *adequacy*, not
compilation. No theorem anywhere says `Com.control? c C` MEANS the controlled channel of `C`.

## §0.8 ⚠⚠ ENVIRONMENT: THE TREE WAS NOT QUIESCENT, AND THE PARSER ITSELF WAS MOVING

Another session committed **4 times** under this one and left `FormalRV/QParamSpec/Parser.lean`
**modified and rebuilding** — the module that parses every `.prog`. Oleans were deleted mid-probe
**four separate times** (`QParamSpec.DJ`, `Corpus.Rail`, `GroverBandSpan`, `QParamSpec.Parser`).
Each looked exactly like a real failure (`object file … does not exist`) and none was.
★ It also **moved the CainXu2026 lane out from under a build**: `Corpus/CainXu2026/Proof.lean`
no longer exists (untracked, so `git status` shows no deletion); it is now
`FormalRV/Audit/CainXu2026/ProgramProof.lean`. A `lake build` naming the old path fails with
`no such file or directory` — **not a broken proof.**
⇒ **Before trusting ANY "does not compile" this session or next, re-run it against a settled
build.** Clean baseline for the five in-scope lanes: `LAKE_EXIT=0`, 0 errors, 3724 jobs.
⇒ **`lake … | tail` still masks the exit code** — a background task reported "exit code 0" for a
build whose `LAKE_EXIT` was `1`. Capture `${PIPESTATUS[0]}` and read *that*.

## §0.9 Both remaining bucket-A chains are DEFINITIONALLY the composition (source-verified)

* **MeasAdder.** `vAll(j,x) = vMFirst(vRevSeg(j,j, vMLast(j+1, vCas(j+2, vLast(j+1, vFwd(j,x))))))`.
  At `j = n-2` that is *exactly* the composite of the three sub-gadget `ensures` in
  `gidneyAddMeasured`'s body. And `gidneyMeasReverse`'s loop `gidneyMeasInteriorRev(n-2-k, cb+1+k)`
  walks `n-2, n-3, …, 1`, which is precisely `vRevSeg(m+1,j,x) = vMInt(j-m, vRevSeg(m,j,x))`.
  Its three sub-rows are already proved. ⚠ One real obligation: `finalCxCascade` is declared
  `q: 3*n-1` with binder `∀ x < 2^(3*n-1)`, but is used inside a `3*n`-wide chain — the widening
  is true (`vCas` touches only wires `< 3n-1`) but is not free.
* **Grover.** `grvNegDiffuse(n, β)(x) = β(x) − 2(Σ_y β(y))/2^n`; at `β = grvMark(s,α)` that is
  `l1Update(n,s,α)(x)` character for character. So `groverOracle ⨾ groverDiffusion` IS the step.

## §0.10 ★ The `∀α` binder is NOT an expressibility trap

`QParamAst.lean:222` — `underBinders`' amplitude arm is
`| (a, none) :: bs, c, k => ∀ g : ℕ → ℂ, underBinders … { c with amps := (a,g) :: c.amps } k`.
It quantifies over an **arbitrary Lean function**, not an `SExpr`. So instantiating
`groverDiffusion_correct`'s `∀α` at the derived family `grvMark(s,α)` is directly available. The
`SExpr`-level failure that caused §4a's defect **does not recur at the proof level**.

## §0.12 ★★★★★ **`measurePhase` IS THE NEXT ROW, AND ITS ROUTE IS NOW FULLY DE-RISKED**

Its spec is repaired (`32aff9d7`) and every ingredient is COMPILED and NAMED. **Start here.**

**(a) The lowering is exactly the shape the release rule wants — `#eval`'d, not assumed.**
At `n=2, base=0, rec=2, cb=4, dim=8` (non-degenerate: all five `requires` conjuncts hold) it is

```
(skip ⨾ [measure 0 → c4 ⨾ cif c4 (X 0)]) ⨾ [measure 1 → c5 ⨾ cif c5 (X 1)]
```

i.e. `unrollAsc (fun i => Circ.mzInto (base+i) (cb+i)) n` — `mzInto` unfolded, the exact cell
`MeasAdderAncilla.zeroAt_mzInto_cell` is stated about.

**(b) The five ingredients, all existing:**

| step | lemma | file |
|---|---|---|
| loop rule | `ez_unrollAsc_release` | `GroverAncilla.lean:258` |
| cell RELEASES | `zeroAt_mzInto_cell` / `ez_mzInto_at` | `MeasAdderAncilla` / `GroverReadout.lean:59` |
| cells PRESERVE | `kz_seq (kz_measure …) (kz_cif … (kz_X …))` | pattern at `GroverAncilla.lean:576` |
| band → writer | `satisfiesWriter_ketConst_of_support` | as used by `mz_correct` |
| loop unfold | `FormalRV.QParam.elab_forRange` | Rail §10 |

**(c) ★★ THE TEMPLATE TO COPY IS `GroverReadout.ez_recordBand` (`GroverReadout.lean:74`)** — "the
readout band releases wire `off + i`", stated for
`Circ.forRange "i" 0 nE (Circ.mzInto (.var "i") (recE.add (.var "i")))`. `measurePhase` is the
SAME shape with a base offset: wire `base+i`, slot `cb+i`.
⚠ **`ez_recordBand` is stated over `groverGenv`, a HAND-BUILT sibling** — so it cannot be cited
for a corpus row (rule 5). The KZ/EZ lemmas it uses are genv-FREE; restate the argument over
`shGadgets`. That is the whole job, and it is bounded.

**(d) ★★★ WHY THE REPAIRED CONJUNCT IS EXACTLY WHAT THE PROOF NEEDS** — this is the check that
says the repair was the right one. For wire `base+k`:
* cells `j > k` must preserve it: they touch `base+j` (fine, `j ≠ k`) and slot `cb+j`, and
  `cb+j ≥ cb ≥ rec+n > base+k` **only because of the new `rec + n ≤ cb`**;
* cells `j < k` must preserve slot `cb+k`: same bound gives `cb+k ≠ base+j`, and `j ≠ k` gives
  `cb+k ≠ cb+j`.
Without `rec + n ≤ cb` neither side-condition is derivable — the row is not merely unproved, it is
false, which is what the slot guard was saying.

⚠ Owed with it: a `measurePhase_lower` pin (absent — no lowering pin exists for this block) and a
`measurePhase_row_is_satisfiable` that SUPPLIES the lowering at a non-degenerate point. `n = 2`
qualifies: the loop has two trips so a preserver cell really is exercised, and `n = 1` would make
every `∀ j` side-condition vacuous.

## §0.11 The two "claimed by no block" `_correct` theorems are benign

`condAdd_shape_correct` and `revSwap_shape_correct` (`Audit/Vanilla/Proof.lean`) both take
`b : SpecBlock` **abstractly**, with hypotheses pinning its fields, and have 4 call sites each.
They are the parametric-shape-driver case the survey warns is "fine". No action.

---

**State at 2026-08-24: `50` rows proved** — 34 basis + 16 phase/measuring.

⚠ **THE DENOMINATOR IS NOT STABLE, SO QUOTE THE SURVEY, NEVER A REMEMBERED NUMBER.** It read
`50 of 63` for most of 2026-08-24 and now reads `50 of 95`: another session added an untracked
32-block lane (`Corpus/CainXu2026/80_CainXu2026.prog`) with no `Proof.lean`. Nothing was proved or
unproved by that — but a handoff that hardcodes "63" starts lying the moment the corpus grows,
which is why this file does not. **The 13 rows §1 sorts are the 13 open rows of the SIX design
files**; `CainXu2026` is a separate lane with its own owner and is out of scope here.

---

## 1. THE ONE THING TO UNDERSTAND BEFORE PLANNING

**The remaining 13 are not 13 rows of glue.** Four of them are blocked on machinery that does not
exist, and no amount of proving effort moves them. Sort every row into a bucket before you start:

| bucket | rows | what it needs |
|---|---|---|
| **A. reachable through the existing rail** | `measAdder`, `gidneyAddMeasured`, `qftInv`, `groverProgram` | glue; use the worked examples in §3 |
| **B. blocked on ONE `.prog` fix** | `groverStep`, `groverIterate` | see §4a — one edit unblocks both |
| **C. blocked on a `specTriple` extension** | `gadgetPaper`, **`lookup`, `unaryQROMCoh`, `unaryQROMSegCoh`**, and every future measuring block | see §4b — **HIGHEST LEVERAGE: this is now FOUR rows, not one** |
| **D. blocked on missing semantics** | `shor` | see §4c — a construction job in the QPE layer |

Plus `mz`'s `outcomes` column (§4d). **Say which bucket a row is in when you report on it.**

---

## 2. NON-NEGOTIABLES (each was paid for in this codebase)

1. **The obligation must BE the parse.** Never hand-write a Lean `def` for something a `.prog`
   states. And *the SHAPE of an obligation is the parse too* — `#eval` a block's `assumes` before
   believing any prose about it, including your own. This cost a whole turn: I read a `.prog` line
   plus my own docstring, concluded `mcz` needed a new `Ket` arm, and was wrong. One `#eval`
   settled it. See `alpha-of-x-is-an-sexpr-not-the-ampAt-ket-arm`.
2. **Name the theorem after the block.** `<blockName>_correct`. An abbreviated stem is invisible to
   the ledger and **silently cost a row twice in one session** (`gmfr_`, `gdiff_`). Both times the
   only tell was the printed total coming in one below hand arithmetic.
3. **Ship a `_row_is_satisfiable` witness that SUPPLIES the lowering**, at a NON-DEGENERATE point.
   A witness at an empty loop range, a zero-width band, `k = 0`, or an all-zero secret proves the
   row about nothing — and looks like diligence. This has been caught twice: an `n = 3` witness
   whose `(List.range m0).foldl` was the empty fold, and `a = 0` making a DJ oracle all-`cskip`.
4. **`#print axioms` against the BUILT oleans.** Expect `[propext, Classical.choice, Quot.sound]`.
   ⚠ `lean_verify` has reported a *stale* `sorryAx`; a fast "N jobs" green is a REPLAY, not a build
   (a verifier caught exactly that this session — "0 built, 166 replayed" — and re-elaborated from
   source instead).
5. **Fix a defective spec rather than widening the language** — but check WHICH half is wrong
   first. Seven specs were found false this session; one of them (`mz`) looked like a missing
   `requires` conjunct and was actually a missing *parameter*.
6. **This worktree is SHARED.** Commit to defend your work — uncommitted changes have been swept
   into another session's commit here. `git log -3` before blaming yourself for a break.

---

## 3. THE WORKED EXAMPLES — read these before writing anything

| example | file | what it demonstrates |
|---|---|---|
| `mcz_correct` | `Corpus/Grover/Proof.lean` | Σ-with-amplitudes, the `∀α` binder, a `define` applied in the `ensures`, BOTH arms of a compile-time `if`, and `ConjBy`/`PermAct` — which build the conjugating matrix compositionally out of the lowering's own shape, so nothing is ever re-associated |
| `groverOracle_correct` | same | an X-mask conjugation around `mcz`; how to reuse the above |
| `mz_correct` | `Corpus/Primer/Proof.lean` §15 | a MEASURING row through the release calculus |
| `djC_correct` + `djC_outcomes` | `Corpus/DJ/Proof.lean` | a whole PROGRAM, and the only proved Born column |

★ **Rail §11 is COMPLETE for the corpus** — `w`/`smul`/`sum`/`add` span every `assumes`/`ensures`
looked at. `Ket.ampAt` is uncovered and has **no known consumer**; do not build a lemma for it "to
finish the section". (Rail's own §11 docstring still claims `gadgetPaper` needs it — **that is
wrong**, verified by `#eval`; fixing that docstring is an owed item.)

★ **The release calculus is BUILT** (`MeasAdderAncilla.zeroAt_mzInto_cell`, `ez_mzInto`,
`Meaning.satisfiesWriter_ketConst_of_support`, `outer_conjTranspose`). Do not re-derive it. Measure
an import before refusing one: `ZeroAt` is already in scope via `Grover.lean`.

---

## 4. THE FOUR CONSTRUCTION JOBS

### 4a. `l1Update` — ✅ **FIXED 2026-08-24 (`e4bb41dc`)**, rows still open

The defect below is repaired; `groverStep`/`groverIterate` are now provable against a spec that
means what it says. They are bucket **A**. What follows is kept because it is the diagnosis.

### 4a-was. `l1Update` — a function-valued `define` applied to a function-valued `define`

`20_Grover.prog:27`: `define l1Update(n, s, α)(x) = grvNegDiffuse(n, grvMark(s, α))(x)`. `SExpr`
cannot express this: the inner `grvMark(s, α)` parses as a plain `SExpr.app` bound into
`Ctx.vars`, while every `α(y)` reads `Ctx.amps`. **The oracle is silently discarded and `s` is
ignored.** Two agents independently compiled `gr_l1Update_ignores_s`. `groverStep` and
`groverIterate` are field-for-field identical blocks (`grStepReq_is_grIterReq`), so **one fix
unblocks both**. A compiled replacement bridging to `GroverL2.l1Update` exists in scratch
(`l1UpdateFixed_value`). ⚠ After editing that `.prog`, REBUILD `Corpus/Grover/Proof.lean` — three
proved rows pin their parses by `rfl` and a `.prog` edit can turn a green row red.

### 4b. `specTriple` needs a RECORD-MARGINAL reading — **highest leverage**

`gadgetPaper` is FALSE as stated, and the refutation compiles. `QParamMeaning.lean:711-719`: an
`ensures` whose `Assertion.asWriter` is `none` lands in a **full `dim`-wire density equality**. But
the gadget measures, so the outcome stands on a record wire — and the grammar forbids naming it
(`|x⟩_c[…]` is not legal). No `ensures` ket can describe the post-state, so the equality cannot
hold. **This is not specific to `gadgetPaper`: it blocks every measuring block whose `ensures` is a
`sum`/`add` ket.** The fix is a marginal (trace-out the record band) arm in `specTriple`, and it is
worth more than any single row.

★★ **CONFIRMED AND WIDENED 2026-08-24: this blocks ALL THREE `40_Lookup.prog` ROWS TOO.** Three
agents converged on it independently. A `Σ`-ket `ensures` makes `asWriter = none`, so `specTriple`
compares against `toVec * toVecᴴ` — **rank one by construction** — while the measured X-basis
AND-uncompute yields a `2^(2^d−1)`-term MIXTURE on record wires the `ensures` never names. Every
other measuring row escapes only because its `ensures` is a bare WRITER, whose stabilisation arm
ignores the record band; a `Σ` cannot. ⚠ `lookup` is *refuted* (a compiled `¬ specTriple`);
`unaryQROMCoh`/`unaryQROMSegCoh` are strongly evidenced but **NOT** refuted — do not cite them as
proved-false. **Do not spend a session on these three before this arm exists.**
◻ Two further spec defects found and left unfixed: `unaryQROMCoh`/`unaryQROMSegCoh` need a LOWER
bound on `cb` (`qWidth ≤ cb`) — the current `cb + 2^d − 1 ≤ dim` bounds the record COUNT, never the
BASE, and a `cb = 0` collision compiles that every conjunct admits; `lookup` needs
`ctlW + 2^d ≤ dim`. Neither rescues a row.

### 4c. `shor` has no semantics to reason about

Its `m` controlled multipliers compile through `Com.control?`, which has **no adequacy theorem**
(`Core/ControlCompile.lean:242-249` says so in terms). `SQIRPort.control_compile_adequate` is
per-leaf; what is missing is the `Com`-level lift through `Com.control?`'s `useq`/`cskip` arms.
Until that exists the row has nothing to stand on. ★ The `outcomes` mathematics is already done and
axiom-free — `BQAlgo.Shor_correct_with_sqir_verified_modmult_usable`, at the same multiplier family
`modMulMCP` is proved to be. ⚠ A recon claimed `shor`'s outcomes line is FALSE because
`measurePhase` is called with `cb = 0`; **that is refuted** — `resolveRecArgs` (`Parser.lean:2543`,
inside `parseChecked`) rewrites a surface `0` to the program's `q:` width. `shor` is a PROGRAM and
the gadget base defect does not touch it.

### 4d. The placement fix — `mz`'s `outcomes`, and the owner's convention

**Owner's convention:** classical bits are 0-based **per unit**, consecutive, start at 0, and are
**NEVER REUSED**; PPM carries a **second** such set; ancillas always start `|0⟩`. A record write
lowers to an **XOR into a 0 slot**, so a second write ERASES the value — no-reuse is load-bearing,
not stylistic. `Parser.checkFile` enforces slot-vs-slot but **nothing compares a slot against the
`q:` band**; `scripts/check_record_slot_disjoint.py` now fills that gap.

The two halves disagree for GADGETS: `dropRecBase` (`Parser.lean:956`) DELETES a gadget's `#rec`,
while `ctxOf` (`QParamBinding.lean:140`) adds the declared `q:` width for every block. ⚠ **An
earlier note in this repo recommends fixing the SPEC side (`rbase := 0`). Under the owner's
convention that is BACKWARDS** — a record can never legitimately sit on a data qubit, so the
CIRCUIT half is the wrong one. Scope it fresh; it was never costed.

---

## 5. WHAT ELSE IS OWED

* **10 real refusals** from `check_record_slot_disjoint.py`, all in `60_GE2021.prog` /
  `70_Gidney2025.prog` — the same false-spec class, in lanes never examined. Seven further gadgets
  are reported separately as having *no spec block at all* (they are cross-file duplicates; that is
  `check_prog_no_dup_gadget.py`'s baseline of 21, not this guard's business).
* **Move `mcz`'s `ConjBy`/`PermAct`** to `Corpus/Rail.lean` §13. They are marked `⚠ RAIL MATERIAL`
  in place; move them the moment a second row wants them, so a third copy is never written.
* **Fix Rail §11's `ampAt` docstring** (see §3). Text-only, but needs a `Rail` rebuild.
* `mz`'s `outcomes` and `dj`'s are the only Born columns in play; `djC_outcomes` is the worked
  example (six borrowed steps: channel → `recBandAssign_rec` → `proj_minusAt_eq` →
  `bandProj_recWires_support` → `bandReadsProb_of_support` → `trace_minusAt`).

---

## 6. HOW THIS SESSION ACTUALLY MADE PROGRESS — the method, not the trivia

Nearly every real finding came from **running something**, not from reasoning about it. A `#eval`
beat two pieces of my own prose. A verifier found a fifth false spec in output I had already been
given and skimmed. A merge caught a pin that had gone *false* mid-flight because another commit
landed underneath it. A guard I wrote was wrong in a way only running it revealed — twice.

Four of my own claims needed correcting; **none was caught by thinking harder about them.**

So: when you delegate, make the verifier **recompile rather than trust**, and make it **count
survivors rather than successes** (a merge that keeps three copies of a deduped lemma still
compiles). Of roughly twenty ingredient lists agents produced this session, **exactly one survived
adversarial checking** — a lemma that exists but is stated over a different `genv`, or at one
witness where the row needs `∀`, is the norm rather than the exception. Never plan a row off an
unverified list.
