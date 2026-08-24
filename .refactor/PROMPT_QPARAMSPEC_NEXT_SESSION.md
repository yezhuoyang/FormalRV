# NEXT SESSION — close the remaining corpus specs

**Read this file first, then `MEMORY.md`'s standing rules, then `Corpus/Rail.lean`'s section
headers. Do not start proving until you have run the survey.**

```
python scripts/survey_basis_rows.py       # the ONLY number you may quote
```

---

## 0″. ⛔ DO THIS FIRST — THE OWNER HAS DECIDED, AND IT IS ONE ATOMIC CHANGE (2026-08-24)

**The owner's convention** (recorded in memory as `classical-bits-are-single-assignment-zero-based-
per-unit`): classical bits are 0-based **per unit**, consecutive, start at 0, and are **NEVER
REUSED**; PPM carries a **second** such set; ancillas always start `|0⟩`.

⚠⚠ **THIS REVERSES THE FIX §0′ BELOW PROPOSES.** §0′(A) says to make the SPEC reader agree with the
circuit (gadget base `:= 0`). Under the convention a record can never legitimately sit on a data
qubit, so where the halves disagree **the CIRCUIT half is wrong** and pinning the spec to wire 0
would CEMENT the bug. Read §0′(A) for the mechanism, then ignore its recommendation.

**The owner approved doing these two together** (they share a root cause):
  (i)  give `mz` and `gadgetPaper` a record-base parameter `cb`, like the other ten corpus gadgets;
  (ii) make a gadget's records actually placeable, so `c[cb+k]` lands above the caller's data.

★ **WHY `cb` IS THE FIX AND A `requires` CONJUNCT IS NOT.** `mz` writes a bare `c[0]` with no base
parameter, so (a) it can never be placed by a caller, and (b) EVERY instantiation targets slot 0 —
two uses in one program collide, which is **reuse by construction**, violating rule (3). No
conjunct can rescue an unplaceable slot. Precedent to copy: `70_Gidney2025.prog:215` records this
exact repair for `gApproxModexp`, applied as a SPEC fix.

### ⚠ THE ORDER MATTERS — `mz` HAS A COMMITTED PROOF, SO THIS IS ATOMIC

`CorpusPrimer.mz_correct` (§15) pins `mz_binders`/`mz_assumes`/`mz_ensures`/`mz_lower` by `rfl`
against the CURRENT spec shape. **The moment `01_primer.prog` changes, `Primer/Proof.lean` stops
compiling**, and `Corpus/DJ/Proof.lean` imports it. Do not land a partial edit — HEAD is shared.

  1. **`gadgetPaper` FIRST — it is the free one.** It has NO proof (still an open row), so editing
     it breaks nothing. Add `cb` to its formals, declare `c: cb + 1`, write `c[cb]` in the body,
     and add `max(d+n, a+1) ≤ cb` to its `requires`. Verify with
     `python scripts/check_record_slot_disjoint.py` — it must flip from FLAG to clean.
  2. **Then `mz`**, same shape: formals `(q0, cb)`, `c: cb + 1`, body `measure q0 ↦ c[cb]` /
     `when c[cb]:`, `requires … ∧ q0 + 1 ≤ cb`. ⚠ Its `outcomes` line must become
     `Pr[ c[cb] = 0 ] = (cos(theta))^2 ∧ Pr[ c[cb] = 1 ] = (sin(theta))^2`.
  3. **Immediately** update `Primer/Proof.lean` §15 in the same working tree: re-`#eval` the parse
     (do NOT guess the new shape — see `alpha-of-x-is-an-sexpr-not-the-ampAt-ket-arm`), fix the four
     `rfl` pins, and add the `cb` hypothesis to `mz_correct`. ★ The PROOF BODY should survive almost
     unchanged: it never evaluates the amplitudes, and its release step wants `Q ≠ R`, which now
     follows from `q0 + 1 ≤ cb` instead of from `hQ0 : Q ≠ 0`. **`hQ0` should disappear** — that
     hypothesis existed only because the slot was unplaceable.
  4. `lake build FormalRV.QParamSpec.Corpus.Primer.Proof FormalRV.QParamSpec.Corpus.DJ.Proof`,
     `#print axioms` against the BUILT oleans, then commit (1)–(4) as ONE commit.
  5. Only then (ii): the placement fix. Scope it fresh — it was never costed, and it is where
     `dropRecBase` / `rebaseRecArgs` / `toBaseCom`'s unshifted record index all meet.

⚠ `mz`'s `outcomes` is STILL not provable after this — the spec-reader half of §0′(A) remains. But
`mz_correct` (the state half) stays proved, and the survey keeps flagging the outcomes gap by name.

---

## 0′. STATE AT 2026-08-23, AND TWO DECISIONS WAITING ON THE OWNER

**`PROVING 43/63`** — 34/34 basis, 9/29 phase. Closed this session: `kickbackCX`, `djOracle`,
`nparH` (primer), `nparH` (Shor), `dj`, `hLayerCollapsed`, `rzLadder`, `rungCell`, `mz`.

### ⛔ TWO FIXES ARE DRAFTED AND NOT APPLIED — BOTH CHANGE WHAT A SHIPPED SPEC MEANS

Do not apply either without asking. Both are fully diagnosed; neither is a research question.

**(A) `ctxOf` adds a gadget's slot base twice — a READER defect.** `Parser.parseSlot` builds `c[k]`
as `#rec + k`; `parseFile` substitutes the declared `q:` width for a PROGRAM and `dropRecBase`
(`Parser.lean:956`/`:1701`) **deletes** it for a GADGET. The spec half has no counterpart —
`ctxOf` (`QParamBinding.lean:140`), the only `SpecBlock → Ctx` function in the tree, sets
`rbase :=` that width for *every* block. So a gadget's spec-side `c[e]` names wire `qWidth + e`
while its body writes wire `e`. **The right gadget value is `0`.** Minimal fix: add `isGadget` to
`SpecBlock` (`QParamAst.lean:196`), set from the branch `parseQWidth` (`QParamParser.lean:915`)
already takes and discards, and use it in `ctxOf`.
★ **This is NOT a "fix the defective spec" case** — `mz`'s `c[0]` is exactly what `00_GRAMMAR.md`
§9.6 prescribes for a gadget, and the fix adds no syntax.
⚠ **LATENT, verified not assumed:** no proved theorem reads a `Space.c` band of a GADGET block.
Every proved `Space.c` reader is a PROGRAM block (`djC_outcomes`, `DJParsed:267`,
`GroverParsed:562`), where the two rules coincide. Nothing needs retracting.
⚠ Found en route: **`specSat` has ZERO consumers and omits `rbase`** entirely, so its `Ctx` would
put `dj`'s `c[0,n)` on wires `[0,n)`. It is the repo's only whole program-⊨-spec predicate.

**(B) Four measuring blocks are FALSE as written** — their `requires` never separates the record
slot from the data band:

| block | file | missing conjunct |
|---|---|---|
| `mz` | `01_primer.prog:139` | `0 < q0` |
| `measANDNRelease` | `30_MeasAdder.prog:370` | `anc < s` — counterexample `s=0, r=0, tgt=1, anc=2, dim=3` |
| `gidneyMeasFirstRev` | `30_MeasAdder.prog` | `5 ≤ cb` |
| `gidneyMeasLastRev` | `30_MeasAdder.prog` | `3*i+3 ≤ cb` |

These ARE defective specs and the edit is one conjunct each. ⚠ Mirror any `30_MeasAdder.prog` edit
into `FormalRV/PPM/Examples/30_MeasAdder.qppm` — the round-trip gate reads it.
⚠⚠ **`checkFile` cannot catch this class**: 29 `Err` constructors and none compares a slot
expression against the `q:` band. `wireExprsB` excludes the record index and `WireCensus` excludes
records by design, so the two index spaces are never compared anywhere. A 30th `Err` kind, or a
`scripts/check_*.py`, would have caught all four.

### THE RANKED QUEUE (from a 24-agent recon, every ingredient list attacked by a skeptic)

1. ~~`mz`~~ — **DONE** (§15, commit `10c553a2`). The corpus's first MEASURING row.
2. **`measANDNRelease`** — the cheapest place to build the MIXTURE column, and it unblocks six
   more MeasAdder rows. Its channel lemma `mxInto_chan_mixture` is `BaseCom`-level and genv-free,
   so it dodges the `maGadgets`/`gidneyGadgets` transplant that sank most other ingredients.
   Needs fix (B) first. Two things every surveyor missed: `bandMix` **Hermiticity** (rank-1
   `outer_conjTranspose` cannot discharge `satisfiesWriter_of_support`'s `hσ`), and that
   `parseBlock` right-folds so the body is `X ⨾ (CZ ⨾ (X ⨾ X))`, *not* `mxIntoCell`'s association.
3. `gidneyMeasFirstRev`, then `gidneyMeasLastRev` (the **only** `CONFIRMED` verdict in the whole
   recon), then `gidneyMeasInteriorRev` — all after 2.
4. `mcz` — **A COMPLETE, COMPILING PROOF IS STAGED AT `.refactor/staging/mcz_row.lean.txt`
   (882 lines).** NOT merged: it is staged outside the build graph (`.txt`, so `lake` ignores it).
   **Paste into `Corpus/Grover/Proof.lean`, build, `#print axioms`, commit.**
   ★ **THE STATEMENT REVIEW IS DONE — do not redo it.** For Lean, the kernel checks the PROOFS and
   the axiom list was clean, so the only unchecked risk is whether the row STATES the right thing.
   Checked and correct: `mcz_binders = [("α", none)]` matches an independent `#eval` of the parse;
   `assumes`/`ensures` are `rfl`-pinned against `grMczReq` (ensures carries
   `SExpr.appFun "grvMcz" [n, α] x`); `mcz_correct`'s hypotheses are exactly the block's own
   `requires` (`2 ≤ n` as `n = m0+3`, `n ≤ anc`, `anc + n ≤ dim`), parametric in `F c dim m0 anc`
   over `grDefs`. What remains unread is the ~800 lines of tactic script the kernel already
   accepted.
   Provenance: three independent agents attempted the row from different angles; all three
   compiled; a judge re-compiled each itself rather than trusting the reports and picked this one.
   I then re-compiled it independently: `lake env lean` EXIT=0, 0 errors, 0 `sorryAx`, axioms
   `[propext, Classical.choice, Quot.sound]`.
   * Uses `grGadgets` (the corpus `prog_env`), **not** `groverGenv` — the trap that would make the
     row true of the wrong circuit. Proves the lowering rather than assuming it. States the row
     `∀ F c dim m0 anc`. Lands in `specTriple`'s state-EQUALITY arm (the `rfl` discharges the
     driver's `hpost : Assertion.asWriter … = none`).
   * **BOTH arms of the gadget's compile-time `if n - 2 ≠ 0` are proved** — `mcz_correct` at
     `n = m0+3` (AND-chain) and `mcz_correct_n2` at `n = 2` (bare `CZ(0,1)`), together covering the
     parsed `requires 2 ≤ n ∧ n ≤ anc ∧ anc + n ≤ dim`.
   * ⚠⚠ **A VACUITY THE JUDGE CAUGHT AND FIXED — the reusable part.** The winning attempt's
     original witness sat at `n = 3`, i.e. `m0 = 0`, where the AND-chain's `(List.range m0).foldl`
     is the EMPTY fold: no chain cell is ever exercised. Moved to `n = 4` (`m0 = 1`, one real loop
     cell). **A satisfiability witness at the degenerate parameter proves the row about nothing** —
     same shape as `djC_outcomes_is_satisfiable` needing `a = 1` rather than `a = 0`.
   * ⚠ **Why this attempt and not the other two:** both others re-derived
     `SQIRPort.controlled_Rz_acts_on_basis_correct` (`FormalRV/QPE/ControlledGates.lean:154`) from
     scratch, ~50 lines each — a SECOND RAIL for a lemma already in the import closure. This one
     cites it. `one-canonical-proof-path-no-second-rail`.
   * ◻ OWED on merge: `ConjBy` / `PermAct` / `conjBy_*` / `permAct_*` (its §M2–§M3) are RAIL
     material, not `mcz` material — move them beside `Corpus/Rail.lean` §13 as soon as a second row
     wants them, rather than letting a third copy appear.
   * Not proved, and the file says so: only the S/A/E column. `mcz`'s `resource` block is untouched.
     `outcomes` is `none` here, so nothing is owed on that column.
5. Blocked on missing semantics: `groverIterate`, `groverStep`, `groverProgram`, `measAdder`,
   `gidneyAddMeasured`, `lookup`, `unaryQROMCoh`, `unaryQROMSegCoh`, `gadgetPaper`.

⚠ The Shor lane (`shor`, `qftInv`, `measurePhase`) was re-run 2026-08-23, but **two of its three
skeptics died** (500 / 529), so the `shor` and `qftInv` ingredient lists are UNVERIFIED. Given that
only 1 of ~20 verified lists survived last time, treat them as unreliable until re-checked.

⚠⚠ **AND THE `shor` SURVEYOR'S HEADLINE CLAIM IS ALREADY REFUTED — by evidence from a different
run, because its own skeptic died.** It claimed `shor` calls `measurePhase(m, 0, rec, 0)` with
`cb = 0`, so every `measure base+i ↦ c[cb+i]` lowers to `Com.meas i (X i)` (record wire = the
measured qubit), making the `outcomes` line false. **It missed `Circ.rebaseRecArgs`.**
`resolveRecArgs` (`Parser.lean:2264`) is applied at `Parser.lean:2543` inside `parseChecked`, and
`prog_env`/`prog_def` both go through `parseChecked` (`FromProg.lean:162`/`:196`) — the only door
into the tree. It special-cases a surface `0` to the PROGRAM's declared `q:` width, so `shor`'s
argument is rewritten `0 ↦ rec + m` and the record wires are `[rec+m, rec+2m)`, which is exactly
what the spec band `c[0,m)` names. A separate run confirmed this by running Lean on `parseChecked`.
★ **`shor` is a PROGRAM, so defect (A) does not touch it** — (A) is a GADGET-only defect.

### ⚠⚠ THE PROCESS LESSON, WHICH IS WORTH MORE THAN THE RANKING

**Of ~20 adversarially-checked ingredient lists, exactly ONE came back `CONFIRMED`.** The rest
named lemmas that exist but are stated over a different `genv`, at one witness where the row needs
`∀`, or about a different construction. **Never plan a row off an unverified ingredient list.** The
recurring lie is *"this lemma is the Lean-side statement of exactly this row"* when it is a
statement about hand-built gadgets — the same shape as `composed-columns-were-about-hand-built-circuits`.

### AND TWO MISTAKES THIS SESSION MADE, SO YOU DO NOT REPEAT THEM

* **A stale negative search is not a licence to build.** I searched for a band Born read-off early,
  correctly found none, and wrote `CorpusRail.bandOutcomeProb` hours later — by which time another
  session had landed the whole column (`Meaning.bandReadsProb`/`outcomesHolds`/`specOutcomes`).
  Deleted in `37d90049`. **Re-check HEAD immediately before writing, not once per session.**
* **Measure an import before refusing it.** A recon agent advised lifting `zeroAt_mzInto_cell` into
  `Rail` to avoid importing `MeasAdderAncilla`. `ZeroAt` was already in scope via `Grover.lean`, so
  the import cost `MeasAdderClassical` and nothing more — and lifting would have re-derived the
  release calculus, which is forbidden.

---

## 0. WHERE THINGS ARE (reorganised 2026-08-23)

**One example, one folder. The `.prog` and its proof live together.**

```
FormalRV/QParamSpec/Corpus/
  Rail.lean               ← THE ONE PROOF PATH.  shared by every example.  NOT an example.
  Primer/      01_primer.prog      Proof.lean
  DJ/          10_DJ.prog          (no proof yet — 0 basis rows)
  Grover/      20_Grover.prog      Proof.lean
  MeasAdder/   30_MeasAdder.prog   Proof.lean
  Lookup/      40_Lookup.prog      (no proof yet — 0 basis rows)
  Shor/        50_Shor.prog        Proof.lean
  GE2021/      60_GE2021.prog      (not in the survey)
  Gidney2025/  70_Gidney2025.prog  (not in the survey)
```

Module name = file path: `Corpus/Shor/Proof.lean` is `FormalRV.QParamSpec.Corpus.Shor.Proof`.
⚠ **The NAMESPACES inside were deliberately NOT renamed** — `Proof.lean` still opens
`namespace FormalRV.QParamSpec.CorpusShor`. Only `import` lines changed, so every downstream
`open FormalRV.QParamSpec.CorpusShor` still resolves. Do not "fix" this; renaming the namespaces
would touch hundreds of references for no gain.
⚠ Folders cannot be `50_Shor/` — a Lean module component may not start with a digit. The **file**
keeps its number (`50_Shor.prog`); the folder does not.

**Two stragglers, deliberately left in place:** `CorpusArithCuccaro.lean` /
`CorpusArithGidney.lean` and their `FormalRV/Arithmetic/Adder/*.prog`. `CorpusArithGidney.lean` and
`gidney.prog` had **uncommitted edits from another session** when the move happened; moving a file
somebody is editing breaks their next save. Move them the same way once that work lands.

---

## 1. STATE: 42 / 63 BLOCKS PROVED — 34/34 basis, 8/29 phase

```
file             blocks  basis proved  phase  ph.pr
01_primer.prog       12      4      4      8      6
10_DJ.prog            1      0      0      1      1
20_Grover.prog        8      2      2      6      0
30_MeasAdder.prog    13      6      6      7      0
40_Lookup.prog        3      0      0      3      0
50_Shor.prog         26     22     22      4      1
TOTAL                63     34     34     29      8

  basis rows    : 34 of 34 proved, 0 OPEN
  phase/sum/meas: 8 of 29 proved, 21 OPEN
  CORPUS TOTAL  : 42 of 63 blocks proved
```

Closed: `kickbackCX`, `djOracle`, `nparH` (primer + Shor), `dj` (the first whole PROGRAM),
`hLayerCollapsed`, `rzLadder`, `rungCell`.

**`01_primer` now has only `mz` and `gadgetPaper` open, and BOTH need the MEASUREMENT layer.**
Every phase row reachable without measurement is closed.

⚠⚠ **THE SURVEY MATCHES A BLOCK TO A `_correct` STEM BY NAME, GLOBALLY ACROSS FILES.** `ALIAS`
fixes both directions. **If a number moves by more than the work you did that is the bug — and if
it does not move at all, check `ALIAS` before re-proving anything.**

⚠⚠⚠ **AND "PROVED" DOES NOT INCLUDE `outcomes` — NOTHING CHECKS THAT LINE.** `specTriple` covers
`requires`/`assumes`/`ensures`; `specCostOK` covers 5 of the 10 `resource` keys; `outcomes` has no
checker, and `QParamMeaning.lean` says so outright. FIVE blocks carry a real `outcomes` line —
`dj`, `groverProgram`, `mz`, `shor`, `measurePhase` — and for every one of them the measurement
statistics ARE the point of the block. `dj` is proved today, so the column already overstates for
it: `djC_correct` gives the STATE half, not "the record band reads the secret with probability 1".
**The survey now prints this warning by name on every run.** Do not close another `outcomes` block
without saying which half you proved.

★★ **THE `Rz` ANGLE CONVENTION IS `-(π / 2^k)`** (`GateLangLower.lean:77`) — NEGATIVE, and nothing
in the shapes reveals it. Two rows now run on it (`rzLadder`, `rungCell`) and both match their
`ω(…)` scalars only because of the sign. **Look it up; do not guess.**

---

## 2. HOW A BASIS ROW GETS CLOSED (the pattern, now proven 34 times)

A row owes **four** things. None of them is mathematics — the mathematics is already in
`FormalRV/Arithmetic/`.

| obligation | what discharges it |
|---|---|
| CIRCUIT   | a `_lower_G` pin: the parse IS some `Gate` from `FormalRV/Arithmetic/` |
| SEMANTICS | `Rail.lean` §12 `c_eval_gateCom`, or §12c's transplant driver |
| ASSUMES   | a `_basisOf`: the parsed writer IS the prior design's encoding, wire for wire |
| ENSURES   | the prior design's own correctness theorem, verbatim |

Then `_correct` (via `Rail.lean` §4 `specTriple_of_basis_relabel` or §12c
`specTriple_of_gate_transplant`) and a `_row_is_satisfiable` anti-vacuity witness.

### ⚠⚠ THE SINGLE HIGHEST-VALUE HABIT: SEARCH `FormalRV/Arithmetic/` FIRST

Four times this session I began deriving something that already existed, and deleted the work:
`modmult_acc_spec_from` (the whole mod-mult accumulator), `CuccaroCompare`, `BitReverseVal`, and a
Com-level wire transport that `straightLine_c_eval_pureOf` already provided.

**The tell:** when a `.prog` expression looks oddly un-simplified, it was transcribed from a Lean
definition. `modMulConst`'s control is written `2+(2*bits+1)+w`; `mult_control_idx bits j` is
`2 + (2*bits+1) + j`. Character for character. Grep the corpus expression **verbatim** before
proving anything.

---

## 3. THE TWO ARROWS — know which one you need

`Circ` reaches semantics two ways, and they are NOT interchangeable:

* **`Circ.toBaseCom aenv dim env off`** → `BaseCom`. Carries a wire **offset**. All the `_lower_G`
  pins are on this arrow, and every one is stated at `off = 0`.
* **`Circ.toGate?  env aenv`** → `Gate`. **Offset-free**, and it applies `gateShift` at its own
  `.embed` arm (`QParam/GateLang.lean:1530`).

**Use `toGate?` whenever a `@ shift(k)` placement is involved.** `@ shift(k):` parses to
`Circ.embed`, whose lowering recurses at `off + k`, and the rail has no `toBaseCom` transport to a
non-zero offset. `straightLine_c_eval_pureOf`
(`Shor/ProgramAdapters/Semantics/Gate/CircTwoRailBridge.lean:88`) **takes `off` directly** and hands
you the channel. Do not build a transport; I did, and deleted it.

The full `toGate?` tower for `50_Shor` is already built (`Corpus/Shor/Proof.lean`, section
`GateArrow`): three loop shapes, the Cuccaro chain, the prep folds, and every gadget up to
`modMulMCP`. Copy its shape for other files — **a gadget pin is its `toBaseCom` twin with `dim`,
`venv` and `off` deleted**, and the leaf pins are `rfl`.

⚠ `straightLine` and `slFwd` both EXCLUDE `.embed`. A body containing one cannot go to
`straightLine_c_eval_pureOf` whole — split with Rail §13's `c_eval_useq_basis` and give the embedded
statement to `embed_c_eval_pureOf`. (Extending `straightLine` with an `.embed` arm would make this a
one-liner; see §5.)

---

## 4. THE PHASE LAYER — **BUILT.** What is left is per-row work, not a missing rail

### 4.0 ★★★★★★ WHAT LANDED 2026-08-23 — READ BEFORE WRITING ANYTHING PHASE-SHAPED

**`Corpus/Rail.lean` §14: A PHASE ROW IS AN EIGENVALUE CLAIM, NOTHING MORE.**
`ensures {{ e * ket }}` is not a writer, so `Assertion.asWriter` gives `none` and the obligation is
`specTriple`'s state-EQUALITY arm. Both sides carry the same `λ * conj λ` factor, so it cancels
**formally** — there is no `|λ| = 1` side condition anywhere. The row supplies ONE fact:

    uc_eval U * toVec pre  =  λ • toVec pre

Two arms, and **picking the wrong one is the first mistake to avoid**:

| driver | takes | use it when |
|---|---|---|
| `specTriple_of_conjugation`     | `∀ ρ, c_eval C ρ = M * ρ * Mᴴ` | **the general one — prefer it** |
| `specTriple_of_state_map`       | `comUnitary C = some U`        | you have the extracted unitary |
| `specTriple_of_phase_eigen_com` | any measurement-free `BaseCom` | a LOOP whose `ensures` is `.smul` |
| `specTriple_of_phase_eigen`     | `Com.embedU U`                 | ONE gate (`kickbackCX`) |

★ **`specTriple_of_conjugation` SUBSUMES ALL THREE BELOW IT.** The obligation is one equation
between VECTORS — `M * toVec pre = toVec post` — and at `post = .smul e pre` that IS the
eigenvector equation. The phase drivers are kept because they are what a phase row wants to cite,
but they no longer carry their own proofs. Taking the CONJUGATION rather than `comUnitary` is what
lets a row cite `Ex1.c_eval_hBandCom` with no extraction lemma in between.

Every corpus loop lowers to a `foldl` of `useq` over `cskip`, so `djOracle`, `dj`, `mcz` and
`groverOracle` all need the `_com` arm. It goes through `FormalRV.QParam.comUnitary` +
`c_eval_of_comUnitary` and needs `0 < dim` (because `cskip ↦ SKIP`).

**§14b: the `|−⟩` arm of `toVec`.** `toVec_tensor_minus` — a basis writer tensored with `|−⟩_q[e]`
IS `DJ.minusAt`. ⚠ `DJParsed.lean:619` had this recorded as **OWED, NOT PROVED**; it is proved now.
The shape mismatch that stalled the previous attempt: `simp` normalises `1 / ↑√2` to `(↑√2)⁻¹`
while `minusAt` is written `↑√2 / 2`. `inv_sqrt2_C` is that form and the whole normalisation then
closes in ONE `simp`. `cx_minus_eigen` is the workhorse built on it.

**§14c: the CNOT CASCADE.** `cnotCascade_minusAt` collapses a whole `foldl`-of-`useq` loop to ONE
eigenvalue and hands back the extracted unitary with it. `maskParity` mirrors `djF`'s recursion;
`maskParity_congr` lets a row hand it the parsed band assignment.

**§14d also ships `specTriple_of_hband`** — the WHOLE H-band row over an arbitrary block,
parametric in the binder name and both band expressions. `01_primer` and `50_Shor` each declare
`nparH` and each instantiate it in one line; neither carries a proof. **When two `.prog` files
declare the same block, lift the row to Rail rather than copying it** — and note that lifting
`nparH` removed two hypotheses no step used (`|0⟩_band` writes `false` over an all-`false`
assignment, so the `assumes` side never evaluates the band at the outer `c`).

**§14d: the Σ ARM.** `toVec_uniform_band` — the parsed `Σ x < 2^n . (1/sqrt(2^n)) * |x⟩_q[b,b+n)`
IS `FormalRV.QParam.Ex1.uniformBand`, whose `bandMat_on_zeros_norm` already proves `H^⊗n |0…0⟩` at
abstract `dim`/`base`/`n`. ⚠ TWO TRAPS: `toVec_sum`'s `(j : ℂ)` coerces the LIST, not the element,
so its RHS is a `List.flatMap (fun a => [↑a])` — use `map_flatMap_singleton`, and apply it with
`simp`, not `rw` (the `do`-notation form is not syntactically a `flatMap`). And the band
hypotheses must be stated under `c.withVar xv z` for arbitrary `z`, because `toVec_sum` re-reads
the band expressions once per branch.

### 4.1 ⚠⚠ WHAT THE OBLIGATION DOES **NOT** CHECK

**A global phase is invisible to `specTriple`.** `toVec (.smul e k) * (…)ᴴ = (e * conj e) • ρ`, so
`ensures {{ (-1)^v * (…) }}` and `ensures {{ 1 * (…) }}` are **the same obligation** —
`toVec_outer_phase_blind` proves it. That is not a defect to fix (a global phase is genuinely
unobservable) but it IS why the driver demands the EIGENVECTOR equation rather than the density
equality it could have got away with. **Do not "simplify" the driver to take the density
equality** — every phase row would go vacuous in its most interesting coordinate.

### 4.2 `djOracle` IS CLOSED — what it cost, and what it left behind

`CorpusPrimer` §10/§10b/§10c. **Measured**: the corpus writes the guard as `(a >> i) % 2 = 1` and
the parser turns it into `GPred.testBit`, so the parsed body is *character-identical* to
`DJ.djOracle_defines`; `djOracle_lower` is `DJ.djOracle_lower_eq` transplanted. The eigenvalue is
Rail §14c `cnotCascade_minusAt`, the band read is Rail §9 `basisOf_range_eval`, and the value step
is `djF_eq_maskParity`.

⚠⚠ **THE FUEL BOUND IS IN THE STATEMENT AND IT IS REAL.** `djF` is a recursive `define`, `.app` is
the only fuel-consuming arm of `SExpr.evalF`, so `djF(N,a,x)` needs `N < F`. Past the fuel it
bottoms out at `0` silently. `djF_eq_maskParity_needs_the_fuel` **refutes** the theorem at
`N = F = 1` — the parse gives `0` where the parity is `1`. Copy that pattern: when a row cites a
recursive `define`, ship the refutation alongside the bound, or the bound reads as defensive
boilerplate nobody trusts.

★ REUSABLE, ALREADY BUILT: `CorpusRail.maskParity` (+ `maskParity_congr`, which is what lets a row
hand the parsed band assignment to a `Nat.testBit` statement), `cnotCascade_minusAt`,
`djF_unfold` / `djctx_*` (the `maj3_unfold` idiom at a RECURSIVE define).

### 4.3 THE REST

Run the survey for the live list. The remaining blocks fail `basis-reachable` because their
`assumes`/`ensures` contain something the basis rail cannot express:

* `|+⟩` / `|−⟩` writers, `Σ`, `ω(...)`, `sqrt`, `cos`/`sin`, `(-1)^…`, `α` — the `NONBASIS_KET`
  pattern in `scripts/survey_basis_rows.py:38`;
* `H`, `Rz`, `Rx`, `Ry`, `S`, `T`, `Z`, `CZ`, `SWAP`, `measure`, `when`, `ctrl`, `uncompute` gates —
  `NONBASIS_GATE`, same file line 35.

**What exists already and must be reused, not rebuilt:**

* Rail §11 — `toVec_smul`, `toVec_sum`: the PHASE and Σ arms of the writer→vector map.
* Rail §8b — `valN_sum`, `foldl_add_castC`: the Σ arm of the value calculus.
* `Rail.lean` §1 `c_eval_pure_of_basis_action` is basis-only **by construction**. A phase row needs
  a genuinely different driver; do not try to force it through §4. **That driver is §14 — it
  exists now, §4.0 above.**
* `kickback-must-be-an-operator-identity` (memory) — DJ's 9/9 closed by making kickback an
  **operator** identity rather than a state calculation. That is the shape to copy.
* `grover_S_parsed` is the one obligation in the tree that is STATED but not PROVED (needs
  de Moivre). It is the natural first target for the phase layer.

**Suggested order — REVISED, the driver is built.**

1. ~~`djOracle`~~, ~~`nparH`~~ (both files) — **CLOSED**.
2. ~~`10_DJ`'s `dj`~~ — **CLOSED.** See `Corpus/DJ/Proof.lean`; §2 is the measurement, §4 the
   lowering, §5 the channel, §6 the row. Three things there are worth reusing:
   * **`djGenv` was never a real dependency of `DJ.lean`'s band lemmas or of `dj_channel`.** The
     band proofs never read it; `dj_channel`'s use was ONE rewrite. `hBand_lower_gen`,
     `recordBand_lower_gen` and `dj_channel_lowered` are the generalised forms and the old names
     are one-line instances. **Check for this pattern before copying anything out of a lane file.**
   * **`djGadgets_eq_primer` is `rfl`** — a file that `use`s the primer and declares no gadget has
     `primerGadgets` as its gadget environment, so every `CorpusPrimer` gadget fact applies.
   * ⚠ `dj`'s `ensures` is a bare WRITER: the row goes through `satisfiesWriter_of_support`, NOT a
     §14 driver. State the per-band support facts with `Writer.proj` ALREADY UNFOLDED, or the
     final `rw` has nothing to match.

3. **`20_Grover`** — needs `mcz`, and ⚠ `mcz` has **no matrix semantics** yet (memory
   `mcz-has-no-matrix-semantics-blocks-two-obligations`). That is a real gap, not effort.
4. ~~`hLayerCollapsed`~~ — **CLOSED** (Primer §12/§12b/§12c). The template for a
   relative-phase Σ row: Rail §14e for the channel, a `*_value` theorem for the parsed
   coefficients stated with NO case analysis of its own, and the row doing the split.

5. ~~`rzLadder`~~ — **CLOSED** (Primer §13). The angle convention was the whole arithmetic
   content and it checked out: `Circ.Rz q j` lowers to `-(π/2^j)` (`GateLangLower.lean:77`), `n`
   copies give `-nπ/2^j`, and `ω(-n, 2^(j+1)) = exp(-iπn/2^j)`. **Look the sign up; the shapes
   cannot tell you.**
   ⚠ Its `assumes` is a SUPERPOSITION on purpose — `ExB_HPhase`'s defect **D6** (which is
   `toVec_outer_phase_blind` found independently in another lane) says a phase claim on a BASIS
   input is content-free. Do not "simplify" such a row's `assumes`.

6. ~~`rungCell`~~ — **CLOSED** (Primer §14). `Circ.ctrl q (.Rz t k)` has its OWN lowering arm
   (`GateLangLower.lean:133`) whose emitted term is DEFINITIONALLY `BaseUCom.controlled_Rz`, so
   `SQIRPort.controlled_Rz_acts_on_basis_correct` is the eigenvector fact and the row is a join.
   ⚠ That arm exists because without it every controlled phase lowered to `none`, and
   `toBaseCom!` is `.getD Com.cskip` — a weld through it over a `CZ` was a theorem about the
   IDENTITY. Worth remembering when adding any new gate.

7. **WHAT IS LEFT IN `01_primer`: `mz` and `gadgetPaper` — BOTH NEED THE MEASUREMENT LAYER.**
   * `mz` — `measure q ↦ c[0]` then `when c[0]: X`. Its `ensures` is `|0⟩_q[q0]` (a WRITER, so
     `satisfiesWriter`, like `dj`), and its real content is the `outcomes` line, which
     `specTriple` does NOT yet cover at all (`QParamMeaning.lean` says so outright).
   * `gadgetPaper` — `assumes` and `ensures` are IDENTICAL (a frame condition), but it needs
     `ampAt` (`α(x)`), which §11 still does not cover, AND an `∀α` amplitude binder.
   The remaining `20_Grover` / `40_Lookup` / `50_Shor` phase rows are a separate matter; `mcz`
   still has no matrix semantics.

7. `grover_S_parsed` is still the one obligation in the tree STATED but not PROVED (needs
   de Moivre).

---

## 5. KNOWN DEFECTS AND CLEANUPS (none blocking, all real)

1. **⚠⚠ The `Gate` wire shift is defined THREE times** — `gateShift` (`QParam/GateLang.lean:567`),
   `Gate.shift` (`Arithmetic/ModMult/ModMultDef.lean:84`), and `shiftGate`
   (`Arithmetic/GateShift.lean:28`) — plus `relabelGate` which subsumes all three. The first two are
   character-identical; `shiftGate` puts the offset on the **right**, so it is NOT defeq to them.
   ~1100 references. `gateShift_eq_shift` (in `Corpus/Shor/Proof.lean`) joins the first two.
   **Do not add a fourth.**
2. **⚠⚠ Borrowed `WellTyped` lemmas conclude at the wrong dimension.** Twice this session a row
   silently required more than its own `requires` gave: `modmult_prefix_gate_wellTyped` concludes at
   `3*bits+11`, `encode_to_mult_adapter_wellTyped` at `4*bits+11`, and neither follows from the
   corpus's `(4*bits)+3 ≤ dim`. Both needed tight re-derivations from the sub-gates.
   `gate_wellTyped_mono` only ever RAISES a dimension — it cannot rescue you.
   **Check what dimension a borrowed `WellTyped` concludes at before building on it.**
3. `straightLine` / `slFwd` exclude `.embed` although both consuming arrows handle it. Extending the
   predicate (plus the ~4 inductions over it) would turn every future placed row into a one-liner.
4. `check_spec_one_home.py` is **permanently RED** and that is an owner decision, not a bug: the
   corpus rows run on `SExpr`/`SpecBlock`, which that gate bans. ℂ-valued `SExpr` and Nat-valued
   `GExpr` cannot merge without giving `GExpr` a ℂ semantics.
5. **`setAt_eq_update` now exists TWICE** — `DJParsed.lean:615` and `Rail.lean`'s private
   `setAt_eq_update'`. Rail could not import `DJParsed` (another session had it open, and Rail is
   the shared path — a dependency there costs every corpus proof). Re-point `DJParsed`'s to Rail's
   when that module is next touched, and delete one.
6. `modMulMCP_correct` is the one `_correct` that takes its lowering as a hypothesis instead of
   naming a `gateCom` — the embedded statement has no `Com` name on this rail. `modMulMCP_lowers`
   witnesses that the hypothesis is inhabited. Documented at the theorem.

---

## 6. TRAPS THAT COST REAL TIME (all paid for already)

* **`0 + k` and `1 * j` do not reduce at a symbolic `k`/`j`.** `elab_forRange` emits `("w", lo+k)`
  with `lo` the literal `0`, so cell pins must be **stated** at `0+k` and normalised afterwards
  (`simpa using …`). A contiguous band is `strideWires a 1 n`, so its reads are at `a + 1*j`.
* **A leaf pin needs a literal successor in its fuel.** `elabAt` matches on fuel first; at a bare
  `F` it is stuck. State leaves at `F+1`.
* **Fuel budgets differ between a standalone call and an inlined one.** `adder`'s cells sit at `F+4`
  from an outer `F+8`, but a standalone `majChain` at `F+8` has its cells at `F+6`. Keep both an
  unroll-level and a gadget-level pin.
* **Two envs.** A loop cell is elaborated under `("w", 0+k) :: env1` but its `toGate?` runs at the
  outer `env2`. Gadget-level `toGate?` pins take both. `straightLine` pins take one (the predicate
  has no env).
* **`refine ⟨?_, ?_⟩` before `simp`** when using Rail §4 — the driver's `act` arrives as an
  unreduced beta-redex `(fun c' => …) cc` and `simp only` will not rewrite under it.
* **`rw [toBaseCom_seq]` cannot fire** — it takes the sub-lowerings as arguments, and the goal's
  `MapExpr.gen (GExpr.var "#i")` / `F+1+21` / literal-vs-expression spellings are defeq but not
  syntactic. Normalise with `show` first.
* `cond` is a `match`, not an `if` — rewrite with the Bool equation, not the `¬` form `by_cases`
  hands you.
* **After `intro`-ing a block's binders there is a RESIDUAL `underBinders … []`.** It is
  *definitionally* the body — `refine`/`exact` see through it — but **`rw` is syntactic and does
  not**, and its error names the whole `underBinders` term, which reads like the driver failed.
  `show <the body>` is what strips it. Cost an entire debug cycle on `kickbackCX`.
* **A `.pow` in a spec is an INTEGER `zpow`, not a complex `cpow`** (`QParamExpr.lean:394`:
  `(evalF a) ^ toI (evalF b)`). So `(-1)^v` has no branch cut and needs no `Complex.cpow` lemma.
  ⚠ But it elaborates as `(-↑1)`, not `(-1)` — `Nat.cast_one` in the `simp only` set, or the final
  `exact` will not match.
* **`(-1)^v = ±1` matching `Nat.testBit v 0` is a fact about the BINDER, not an identity.** It
  needs `v < 2`. Carry the hypothesis explicitly (`neg_one_pow_eq_testBit`); a `decide` that
  happens to work at the sampled values is how this goes silently wrong.
* **⚠⚠ NEITHER `.pow`, `.sqrt`, `.add`, `.mul`, `.sub` NOR `.div` REDUCES FOR `show`.** Every one
  needs `rw [show <lhs> = <unfolded> from by conv_lhs => rw [SExpr.evalF]]`. Only `.var`, `.lit`
  and the `valN_*` family go through directly. Four `show`s failed on `hIter_value` before the
  switch; the idiom is now throughout `Primer/Proof.lean` and `Rail.lean`.
* **⚠⚠ A HYPOTHESIS ABOUT A `define`'s ARGUMENTS MUST HOLD AT *EVERY* FUEL.** A nested call is
  evaluated one level down, so a fuel-specific fact does not reach it. Var lookups consume no
  fuel, so `∀ G, evalF … G … = v` costs nothing to state and is always the right shape. Hit three
  times: Rail §14c, §14d, and `hIter_value`.
* **⚠⚠ `lean_verify` (the MCP tool) CAN REPORT A STALE `sorryAx`.** If the file held a `sorry`
  earlier in the SAME session, the LSP's cached environment keeps it and every theorem in the file
  reports `sorryAx` — while the individual lemmas it depends on all report clean, which is the
  tell. Settle it against the built olean:
  `lake env lean` a scratch file that imports the module and does `#print axioms`. Cost a real
  scare on `nparH_correct`, which was clean all along.
* **A trailing `grep -c "error:" log` MAKES A GREEN BUILD LOOK FAILED** — `grep -c` exits 1 on zero
  matches, and that becomes the command's exit code. Same family as
  `piping-lake-through-tail-masks-the-exit-code`: read `EXIT=` from the log, not the shell.
* **`scripts/*.py` PRINTED strings must be ASCII.** The console here is cp1252: a `Σ`/`§` in a
  `print` raises `UnicodeEncodeError` *after* the table has printed, so the script looks like it
  ran and exits 1. Comments may use any character; prints may not. (This is why the survey's
  summary line says "PHASE/SUM/MEASUREMENT".)

---

## 7. WORKING RULES (non-negotiable — these are the owner's)

* **The obligation must BE the parse.** Never hand-write a Lean `def` for something the `.prog`
  states. Run `python scripts/check_specs_parsed.py`.
* **Commit after every row**, and `#print axioms` it. Expect `[propext, Classical.choice,
  Quot.sound]` and nothing else.
* **Report `PROVING X/75` every turn**, from the survey, never from memory.
* **Every parametric rule ships a `*_is_satisfiable` witness that computes.** An unsatisfiable
  hypothesis passes every gate.
* **Fix a defective spec rather than widening the language** — but ask before changing what a
  shipped number means.

### ⚠⚠⚠ THIS WORKTREE IS SHARED WITH OTHER LIVE SESSIONS

This bit me **four** times in one session. Two files were clobbered and recovered; one commit had to
be reverted.

* **Base every write on `git show HEAD:<path>`, never on a read taken before a build.** A read
  taken minutes earlier will silently revert whatever landed in between.
* **After every commit, verify HEAD** — `git show HEAD:<file> | grep -c "theorem <name>"` should be
  `1`. A concurrent `commit -a` can sweep your working tree in and duplicate a section; a duplicate
  builds green in the working tree while HEAD does not.
* `lake build` succeeding proves the **working tree** compiles, not HEAD.
* Oleans disappear and reappear under you. If `lake env lean` reports a missing olean for a module
  you did not touch, rebuild and retry rather than diagnosing.
