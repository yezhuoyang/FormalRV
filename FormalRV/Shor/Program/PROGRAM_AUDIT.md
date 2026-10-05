# Independent audit — `gidney2025FullShor` and `ge2021FullShor`

**Scope.** The three artifacts `Gidney2025Paper.lean`, `Gidney2025PaperCost.lean`, `GE2021Paper.lean`,
their two reviewer notes, and the two `PROGRAM_*_EXACT.txt` dumps — audited against (a) the language
in `GateLang.lean`, (b) the two papers' LaTeX **and shipped reference code**, and (c) the repo's own
formalized gadgets.

**Method.** Ten independent audit dimensions, each finding adversarially re-verified by a second pass
instructed to refute it; then a completeness critic. 112 findings raised, 1 refuted, 111 surviving
(16 critical / 23 high / 33 medium / 39 low). Every finding below carries a `file:line` citation that
was reproduced by the verifier, not just by the finder.

**Not done here.** `lake build` was not run (~20 min). Build *reachability* was established statically:
`FormalRV.lean:86` imports `GidneyChain.lean`, which imports all three artifacts, so the `#guard`s do run.

**Moving target.** The artifacts were edited *during* this audit (`GateLang.lean` 18:32,
`GidneyPrograms.lean` 18:32, `scripts/emitters/EmitGidneyPrograms.lean` created 18:34, `GE2021Paper.lean` 19:29,
`Gidney2025Paper.lean` 19:38), and the author published `AUDIT_RESPONSE.md` confirming 13 findings and
withdrawing both notes. Findings below are stated **as audited**; see *Status* for what has since changed
and for three places where the author's rebuttal is correct and this report was wrong.

---

## Status at time of writing

Both notes now carry `⚠ WITHDRAWN` headers. Already remediated: the BNF terminals, the
"two inductives" and "26 gadgets" miscounts, `classicalOK`'s missing `.call` arm (now `false`, with all
program-level guards moved onto the *instantiated* program — `GE2021Paper.lean:281`,
`Gidney2025Paper.lean:361, :405`), the per-op-cost disclosure, the GE2021 comparison to 2.7e9 /
`estimate_costs.py`, the `numWinOf` disclosure, deletion of `THE_TWO_PROGRAMS.md` (H14), and an emitter
script. Still outstanding: **C1, C2, C3, C5, C6, C7, H1, H2, H5, H6, H7, H9, H10, H11, H13** — none of
which is fixable by editing a note.

### Three corrections to this report

**(i) The dumps *are* machine-generated — retracting part of item 2 below.** The narrow claim holds:
`Circ.prettyG` renders only the top-level circuit, so it alone cannot produce these files. But the
inference from "no emitter in the repo" to "hand-assembled, unreproducible" was an over-reach. The top
level is `prettyG`, each gadget body is `Circ.renderG` — both the repo's own renderers — composed by a
script that existed and had been deleted. `scripts/emitters/EmitGidneyPrograms.lean` now regenerates both files
byte-identically below the header. The defect was that the claim was *unbacked at review time*, not that
the content was hand-written. **The stronger finding survives and is the author's own:** the rendering is
**non-injective on the AST** — `prim` and `call` print identically (`GateLang.lean:321` vs `:322`), as do
`forRange` and `forRangeH` — so no dump determines the term that produced it.

**(ii) H8's "always in the favourable direction" over-reached.** `2,578,993,152` is
`WindowedComposedAt.modExpAt`'s own count, not a selected figure, and the gap to the paper's model is
pinned by a pre-existing `WorkloadAssembly` decision (charge the rounding and runway terms to the model,
not the circuit) that predates this work. The sound criticism is **non-disclosure of the comparison**,
not selection bias. The numbers in the H8 table stand; read them without the imputation of motive.

**(iii) C4 needs to distinguish two arguments.** The author is right that the specific wire ranges
(prep 300–345, modexp 0–22, QFT 400–403) are a property of the supplied `fullEnvG`, and the program is
parametric in all three bases — so "the layout is unfixable" would be wrong. What survives is narrower
and still decisive: (a) prep↔modexp cannot be aligned *for any bases* because the strides differ
(contiguous `regBase+k` vs interleaved `qStart+2i+1`), and (b) `gModExp` has **no exponent-register
parameter at all** (`GE2021Paper.lean:91`), so `eBase` is unwritable by it under every environment.
The defect is that nothing *forces* connection, and for (a)/(b) nothing *can*.

---

## Verdict

The programs are well-formed `Circ` terms and the *schedules* are genuinely the papers'. Three things
are not as claimed:

1. **The Gidney-2025 provenance claim names an object that does not exist.** There is no
   `gidney2025RealModexp` anywhere in the repo, and no theorem proves any object's Toffoli count is
   736,656,750.
2. **The per-operation costs are not the papers'.** Additions are charged 2.1×, phaseups 5.25×, and
   lookups 1.1× the papers' own stated CCZ figures.
3. **Neither program is a connected circuit.** In Gidney-2025 no lookup output reaches an adder; in
   GE2021 the three top-level stages occupy provably disjoint wires and no address register is ever
   written.

The honest description of these artifacts is: **the papers' cost ledgers, transcribed into a
circuit-shaped syntax, priced with the repo's gadget costs rather than the papers' own.** That is a
defensible object to have. It is not "the program extracted from the paper", and it does not match the
papers' resource counts except through compensating deviations.

### What is genuinely sound

These survived every attempt to break them and should not be relitigated:

- The eight-row schedule and all eight iteration counts match `tbl:subroutine-tallies` exactly,
  including the `·2·` factor on unloop3 and the `+1` loop1 uncompute.
- GE2021's `503,808` is **exactly** the paper's `2n·nₑ/(g_exp·g_mul)·(g_sep+1)/g_sep` (main.tex:697),
  and the 87-per-lookup gap decomposes into exactly the paper's own two terms (main.tex:712).
- The seven row-body welds and four level welds are **real gate-list equalities**, not cost-only
  comparisons — at single parameter points, but genuine.
- `scIQFT`/`scStage` is a correct Griffiths–Niu semi-classical inverse QFT: stage order (`k` descending),
  rung angle (`−π/2^(j−k)` = `−2π/2^(j−k+1)`), and the fact that every `c[cb+j]` read at stage `k` was
  measured in an earlier stage all check out.
- The `Cost.toff` field is sound for the constructors actually in use; it cannot be inflated, and the
  three-or-more-control case correctly returns `none` rather than a number.
- No `sorry`, no `axiom`, no `native_decide`, no `unsafe` anywhere in `FormalRV/Shor/Program/`.

---

## CRITICAL

### C1. The Gidney-2025 anchor object does not exist

`gidney2025RealModexp`, `realModexpPerShotToffoli`, `toffoli_gidney2025RealModexp`,
`gidney2025RealModexpConnected` and `…ConnectedV` are **declared nowhere in the repo**. Every one of
the 25 occurrences is inside a docstring or comment. A definition-pattern grep returns zero hits, and
`lean_local_search` returns `{"items":[]}` for both while a control query returns hits — the index is live.

`RealModexpCircuit.lean` is 408 lines and defines only the eight per-row objects `rowLoop1 … rowUnloop2`
(:246–:376); it never composes them. Worse, an adjacent file records the composed object as *removed*:

> `RealModexpConnected.lean:266-269` — "(The value-FALSE composed `gidney2025RealModexpConnected` object
> and its connected-topology support lemmas were removed in the audit consolidation…)"

**No theorem anywhere proves `EGate.toffoli _ = 736656750`.** The number exists in code only as:

- `Gidney2025PaperCost.lean:148` — `def repoPaperFaithfulPerShot : Nat := 736656750` (a hand-typed literal)
- `Gidney2025Paper.lean:412` — `(totalToffoli == 736656750)` (a comparand)

So these three claims are false as written:

| Location | Claim |
|---|---|
| `NOTE_GIDNEY2025.md:82-85` | "the repo's paper-faithful object … whose `EGate.toffoli` is *proven* at 736,656,750 per shot" |
| `Gidney2025PaperCost.lean:140-141` | "Its `EGate.toffoli` is PROVEN — a tree-walk over its own AST, no formula and no value-bridged proxy — at `736656750`" |
| `Gidney2025Paper.lean:11-12`, `:411`, `GidneyChain.lean:47` | "every row body welded to the repo's paper-faithful `gidney2025RealModexp`" |

**In fairness:** the eight per-row `tcount_row*` theorems *do* exist and are kernel-proven on real `EGate`
ASTs, and their eight right-hand sides sum symbolically to exactly `7 × 736,656,750`. The defect is a
missing composed object plus a missing summation theorem — not an absence of all circuit-level counting.
None of the eight is `#verify_clean`'d, so no axiom check covers them.

### C2. Gidney-2025: the lookup output never reaches the adder

`gidneyAddMeasured` has `params := ["n","cb"]` — **no base offset** (`GidneyPrograms.lean:129-132`) — and
bottoms out at absolute indices: `gidneyFirst` = `CCX(0,1,2)` (`:84`), `gidneyInterior i` =
`CCX(3i, 3i+1, 3i+2)` (`:87-90`). Meanwhile `pLoop1Body` writes the QROM output at
`posBase = qStart+2, posStride = 2` with the top level supplying `qStart = k·256+128`
(`Gidney2025Paper.lean:67-70, :273`).

The repo object **does** thread a per-window adder base — `loop1BodyPlain … (gidneyAdderMeasured reg qadd)`
(`ToffoliReproduction.lean:347-350`) with `qadd = k*256+192` (`RealModexpCircuit.lean:248-249`) — but
`gidneyAdderMeasured (n _q_start)` **discards it** (`MeasuredAdderDef.lean:368`). So the placement argument
is *absent* from the program and *inert* in the repo. Every one of the 4,452,698 loop1 windows runs its
adder on the same ~100 wires.

Two aggravating details from verification:

- The lookup targets are the **stride-2 Cuccaro** layout `q_start+2j+2` (`WindowedCircuit.lean:42`) while
  the Gidney adder's operands are on **stride 3** — the looked-up word is never the word added. Where they
  do intersect (ROW 5, `pLoop4Pair` at `i=0`), the 11 overlapping bits land on the adder's **carry** wires
  `3i+2`, corrupting carries rather than being inert.
- In rows 3/5/6 the QROM writes onto its **own address and ancilla registers**
  (`addrBase = base`, `ancBase = base+w4`, `posBase = base+2`). Measured: a single instantiated `unaryQROM`
  at the `pLoop4Pair` frame is the **identity** on the tested input — the lookup is a no-op there.

Consequently the object spans ~1.19e9 wire indices while performing all arithmetic on a fixed ~100-wire
block. The `Gidney2025Paper.lean:263-264` claim of "same per-window layouts" is false in both directions.

The §2 welds are taken at `qadd = 0`, `qStart = 0` — exactly the point where the lost degree of freedom
is invisible.

### C3. Gidney-2025: the top-level registers collide, in the instance that is guarded

Row 1 gives window `k` the block `addrBase = k·256`, `ancBase = k·256+64`, `qStart = k·256+128`
(`Gidney2025Paper.lean:270-274`), and `fullEnv` sets `expBase = 4096`, `dlogBase = 8192`, `yBase = 9216`
(`:362`). Therefore `k=16 ⇒ 4096`, `k=32 ⇒ 8192`, `k=36 ⇒ 9216` — the wrapper's three named registers are
loop1 windows 16, 32 and 36.

Measured at `fullEnv 1 6`, the environment of the guards at `:374-388`: `hadamards(expBase, m)` occupies
exactly `[4096..4101]`, and the instantiated `gidney2025PaperProgram` footprint **contains all six of them**,
plus 8192 and 9216. Max wire 109,448 over 392,503 instructions at `|P| = 1`.

The Hadamard'd exponent register that the semi-classical QFT later reads is overwritten by the modexp,
in the very instance the file `#guard`s.

### C4. GE2021: `ge2021FullShor` is three disjoint circuits, not an algorithm

`ge2021FullShor` (`GE2021Paper.lean:220-228`) sequences `cosetPrepFromZero ⨾ gModExp ⨾ scIQFT` with **no
variable in common** and no stated aliasing constraint. Measured footprints at `fullEnvG`, the only
supplied environment:

| stage | wires |
|---|---|
| coset prep | 300 … 345 (16 wires) |
| modexp | 0 … 22 (23 wires) |
| semi-classical QFT | 400 … 403 |

All three pairwise intersections are empty, and there is no `embed` anywhere, so the top-level `⨾` is
concatenation rather than composition.

**The disjointness is structural, not an artifact of `fullEnvG`.** The prep's accumulator is contiguous
(`relocAdder`/`addConstInto` write `regBase+k`, `GidneyPrograms.lean:607-611`) while the modexp's Cuccaro
accumulator is interleaved at `qStart+2i+1` (`:264-289`) — for `bits ≥ 2` **no** choice of
`regBase`/`qStart` can align them. And `gModExp` has no exponent-register parameter at all
(`GE2021Paper.lean:91`), so `eBase` is unwritable by it under any environment.

The `full.toff = modexp + prep` guard (`:263-273`) is not evidence: `Circ.costN?` is *definitionally*
additive over `.seq` (`GateLang.lean:910-913`), so the identity holds for any two circuits whatsoever.

### C5. GE2021: no address register is ever written — every lookup is a no-op from |0…0⟩

`unaryQROM` uses `addrBase` only as a **CCX control** (`GidneyPrograms.lean:140-141`), never as a target,
and there is no `copyWindowTo` in the 27-gadget reachable set. Sibling gadgets in the same file
(`ehWindowStepAdHoc` :239-242, `contigWindowAddStep` :372-378) *do* load their address registers; the
one on the audited path does not.

So from |0…0⟩ the unary-iteration AND-tree controls are all zero and **no word-CNOT fires** — the lookups
write nothing. The repo object concedes the precondition: `WindowedComposedAt.lean:31-33` says the value
theorem holds "on the clean family with the windows of `y` **pre-loaded** in the per-window address registers".

Taking `modExpAt` as a *subroutine* with a pre-loaded address is legitimate. The defect is at the level
actually claimed — `GE2021Paper.lean:218` "The prep is an explicit circuit from |0…0⟩" and §6's heading
"THE ENTIRE ALGORITHM" — where nothing establishes the precondition.

Relatedly, the exponent register `eBase` that `scIQFT` measures is never Hadamarded before the modexp: the
only `H` on it is inside `scStage` immediately preceding its own measurement (`GidneyPrograms.lean:170-171`).
Stage 3 samples uniform random bits independent of everything else. The stated justification for removing
`ctrl` — "the exponent qubits are used as address qubits" (`NOTE_GE2021.md:27-29`, accurately quoting
main.tex:590/:1015) — is not implemented.

### C6. GE2021: `w = 10` is inconsistent with the repo's own address semantics

In the repo's semantics the whole `w`-bit address is `window w y k` — a window of the **multiplicand**
(`WindowedComposedAt.lean:428-429`) — so `w` plays the role of `g_mul` alone. The `2^10` charge is
justified in the note by "`w = g_exp + g_mul`", which is the *paper's* address, containing exponent
qubits the repo's object does not have.

At the counted parameters this is internally inconsistent: `numWin · w = 10240 ≠ 2048 = bits`, which is
the sizing hypothesis of every downstream residue/adapter theorem (e.g.
`ModExpAtResidueInstance.lean:123-124`). In the one theorem that does not require it (`multiplyAddAt_fold`),
819 of the 1024 windows are identically zero.

### C7. The repo's own gap maps already say these objects are not faithful — and no note cites them

`FormalRV/Audit/Gidney2025/Semantic/Reports/GIDNEY25_FAITHFULNESS_GAP_MAP.md` is tracked, canonical, and produced by a
prior 17-agent adversarial audit. Its header states the criterion this artifact violates:

> `:9-11` — "A 'faithful' claim requires **one syntactic object** that is *both* value-correct *and*
> schedule-faithful, with the resource count on **that same object**. Splitting value onto object A and
> the paper-matching count onto object B is **not** faithful — the gap lives in the bridge."
>
> `:26` — "Consequence: **no single object is both value-correct and schedule-faithful.**"

and its table reads:

> `:30` — `| gidney2025RealModexp (RealModexpCircuit) | Value: **FALSE** (self-declared) |
> fractional-averaged 8-row skeleton | 736,656,750/shot (≈ paper) |`

Neither note, neither Lean file, nor `GidneyChain.lean` references this document. A reviewer handed the
notes' five- and six-item "where to attack" lists has been routed around the repo's own recorded status.

---

## HIGH

### H1. The "two independent routes" are one route under two cost models

`Gidney2025PaperCost.lean:150-156` asserts that a reconstruction from `tbl:subroutine-tallies` and "the
repo object's proven tree-walk" agree within a factor of 2. They are the **same eight-row sum**, term for
term. The divergence is a name collision across namespaces, created by two `open`s:

- `Gidney2025Paper.lean:46` — `open …Gidney2025PaperCost (ell w1 w3 w4 f lenm W1 W3 W4 withinFactor)`
  — an explicit list that **excludes** `addCost`, `phaseupCost`, `lookupCost`, `addCostPlain`.
- `Gidney2025Paper.lean:49` — `open FormalRV.Audit.Gidney2025.ToffoliReproduction` — unrestricted, so
  those four names resolve *there* instead.

| symbol | `Gidney2025PaperCost` | `ToffoliReproduction` (what `totalToffoli` uses) |
|---|---|---|
| `addCost r` | `r` → 33 | `2*(r+1)` → **68** |
| `phaseupCost w` | `2^(w/2)` → 4 (w=5), 8 (w=6) | `4(2^⌈w/2⌉−1)+2(2^⌊w/2⌋−1)` → **34**, **42** |
| `lookupCost a` | `2^a − 1` | `2^a − 1` (same — so lookups are not independent either) |

Rows 5–6, 31% of the total, are priced on the candidate's model. Re-pricing `totalToffoli` with the target
file's own functions gives **621,715,890** against **597,755,904** — agreement to 4%, which is just the
`|P|` difference. `withinFactor 2` is passed by construction.

### H2. The per-operation costs contradict the paper's own stated CCZ figures

| operation | paper | `Gidney2025PaperCost` | `totalToffoli` (used) | ratio |
|---|---|---|---|---|
| addition into `f = 33` | **32** (main.tex:1196) | 33 | **68** | 2.125× |
| addition into `ℓ = 21` | 20 | 21 | 44 | 2.2× |
| phaseup, 6-qubit address | **8** (main.tex:1210) | 8 | **42** | 5.25× |
| phaseup, `w4 = 5` | 5 | 4 | **34** | ~6.8× |
| phaseup, `w3 = 3` | 2 | 2 | **14** | 7× |
| lookup, `w1 = 6` | **57** (main.tex:1204) | 63 | 63 | 1.105× |

main.tex:1204 reads "these lookups need at least $2^6-6-1=57$ CCZ states, and at least $63$ layers of
lattice surgery" — the 63 the repo uses is the **lattice-surgery layer count, not the CCZ count**. The
paper-exact forms already exist in the repo, unused: `ToffoliReproduction.lean:679`
`def lookupCostPaper (w) := 2^w - w - 1` and `:682` `def phaseupCostPaper (w) := Nat.sqrt (2^w)`.
main.tex:993/:996 give the general forms `n − 1` and `2^n − n − 1`.

Re-running the **identical** eight rows with the paper's per-op figures gives **~572M/shot** at
|P| = 21640 — 19% *below* the paper's implied 706.5M/shot. So `Gidney2025Paper.lean:34`'s "same schedule,
same gadgets, same count" holds only for the schedule.

### H3. The claimed +4.3% agreement with the paper is compensating error, and is never checked

The paper's headline is unambiguous: `tbl:logical-costs` caption (main.tex:1125) — "The Toffolis column
is expected Toffolis per factoring (not per shot)" — with the n=2048 row giving E(shots)=9.2 and
6.5e9 Toffoli, i.e. **706,521,739 per shot**. Then `736,656,750 / 706,521,739 = 1.0427`.

But that agreement is the sum of three deviations of mixed sign, decomposing **exactly**:

```
736,656,750 − 597,755,904 = 138,900,846
  = 23,959,986   (|P| 21640 instead of the paper's 20806)
  + 92,781,500   (modular-adder pricing on ROW5/ROW6 instead of plain)
  + 22,159,360   (SELECT-SWAP phaseup instead of the paper's √(2^w))
```

Nothing in `FormalRV/Shor/Program/` ever compares 736,656,750 to 6.5e9 or to 706,521,739. The only
acceptance there is `withinFactor 2` against a reconstruction that is itself 15.4% below the paper.

### H4. `withinFactor 2` is a 4× window

`Gidney2025PaperCost.lean:131-132` with `paperPerShotToffoli = 597,755,904` admits
**[298,877,952, 1,195,511,808]** — any candidate anywhere in a 4× range passes, including one exactly
2.00× too expensive. The companion band `5e9 ≤ t ≤ 7e9` admits the file's own reconstruction at 15.4%
below the paper. Together they discriminate order-of-magnitude blunders like the 116.6× deleted program,
not the 1.23–1.29× divergence present in the accepted program.

Concretely: restoring the paper's `2·w3` loop3 address (see H6) would raise the total to ~906M —
**which still passes**. The guard provides no protection in the direction that matters.

### H5. The fractional rows are charged a modular-adder cost the paper already counts separately

`tbl:subroutine-tallies`' "Additions" column already counts the modular fixup as a separate addition —
loop3 body's "2" is `Q_helper -= table[Q_l]` (`detailed_example_code.py:197`) *plus*
`Q_helper[:-1] += …ghz_lookup(modulus)` (`:198`). Charging each tallied addition as `2(r+1)` counts the
fixup twice. The file is also internally inconsistent about the same table column: ROW1/2/4/8 use
`addCostPlain` (`r`), ROW5/6 use `addCost` (`2(r+1)`).

### H6. The loop3 address "correction" reverses the paper's reference implementation

`Gidney2025Paper.lean:78-80` asserts as a corrected defect: "★ `2*w3` appears HERE and in the unloop3
cleanup ONLY; the loop3 BODY reads `w3`. Conflating the two is what cost the deleted program a factor of
2^w3." The paper's shipped reference code does the opposite:

> `detailed_example_code.py:191-193` — `for k in range(conf.num_windows3b):` /
> `Q_l0 = Q_result[k * conf.window3b :][: conf.window3b]` / `Q_l = (Q_l1 << conf.window3b) | Q_l0`

— a `(w3a + w3b) = 6`-bit address; likewise at `:279` and `:304` in unloop3, and the phaseup at `:295`
uses that same 6-bit `Q_l`. The repo's own proven theorem says this choice undercounts by ~23%/shot.

The advertised falsification ("reintroducing `2·w₃` … fails the ROW4 weld") therefore proves only that
the weld pins the repo body — it does not defend against the paper.

### H7. GE2021: the fold matches the paper only in the product

`GE2021Paper.lean:12-14` attributes level 1 to main.tex:693 and level 3 to main.tex:696. At the paper's
own parameters those lines give **614.4 multiplications** and **~410 lookup-additions per multiply-add**,
against the program's **246** and **1024**.

```
numMultsOf n_e g_exp g_mul = (2*n_e + g_exp*g_mul - 1) / (g_exp*g_mul)   -- WindowedComposedAt.lean:190
numWinOf n g_mul g_sep     = n / 2                                       -- :198  (both args DISCARDED)
```

`:196` carries `set_option linter.unusedVariables false in` to suppress the warning. The two factor errors
are reciprocal (×2/5 and ×5/2), so 503,808 survives. The per-level paper attributions do not.

The claim that `numMultsOf`'s ceiling absorbs the runway factor `(g_sep+1)/g_sep` is a **single-point
coincidence**: `245.76 × 1025/1024 = 246.0` exactly at n=2048, nₑ=3072, g_sep=1024. Neither function takes
`g_sep`, so the repo's count is constant across the paper's own g_sep sweep while the paper's varies.

### H8. GE2021: the headline is below all three of the paper's own numbers

`NOTE_GE2021.md:88` presents 2,578,993,152 as the paper's number reached by derivation. It is the
**leading term of an approximation** whose `O(nₑ lg n)` remainder the paper drops explicitly (main.tex:703).
Against the paper's own references:

| source | n=2048 Toffoli |
|---|---|
| paper's comparison table (main.tex:211-217) | **2.7e9** |
| paper's shipped `anc/estimate_costs.py` | **2,753,438,650** (514,376 lookup additions) |
| paper's asymptotic `0.2 nₑn² + 0.0003 nₑn² lg n` | 2.6195e9 |
| this artifact | 2,578,993,152 |

4.5–6.3% below all three. **Read without imputing selection** (see correction (ii)): the figure is
`modExpAt`'s own count and the gap is charged to the model by a pre-existing decision. The defect is that
none of these three comparisons appears in the note.

### H9. GE2021: the runway-folding term is a cost the circuit omits, not one it reproduces

`runwayGap` (`GE2021Paper.lean:194`) is pure arithmetic on literals. None of the 27 reachable gadgets
performs the fold the paper describes at main.tex:676-678 ("temporarily adding the runways back into the
main register before performing a multiply-add"). The circuit has no runway registers, no coset padding
and no `g_pad`: `cuccaroAdder(n=bits)` is an `n`-wide adder where the paper's is
`(n + g_pad + n/g_sep)`-wide. So `circuit + gap = model` is an accounting identity between three literals,
not a reproduction.

### H10. GE2021: `modExpAt` is not value-correct in the sense claimed

`ModExpAtEncodedMatchesResidue` is a `Prop`-valued **structure** — an obligation shape
(`ShorComposedFinal.lean:262`, and `:74-76` "no instance is declared"). Instances do exist elsewhere, and
one is unconditional — but **none is for the literal `WindowedComposedAt.modExpAt`**; the unconditional one
is for `egRfree`, and pinning it to the counted block needs the un-built `ModExpAtLayoutAdapter`
(`ModExpAtResidueInstance.lean:65-69`). Every such theorem also requires `numWin · w = bits`, which fails
at the counted parameters (10240 ≠ 2048, see C6).

Separately, `multiplyAddAt_value` — advertised in `WindowedComposedAt.lean:31`, the header of the very
file being translated — **does not exist anywhere in the repo**.

So `GE2021Paper.lean:34-35` and `NOTE_GE2021.md:147-149` ("`modExpAt` *is* value-correct … which is more
than `gidney2025RealModexp` has") overstate in a way that matters, because it is the one place the GE2021
artifact is claimed to be strictly better than the Gidney-2025 one.

### H11. Kernel-checked welds were deleted and replaced by interpreter-evaluated guards

The three artifact files declare **zero theorems** and zero `#print axioms`. Every weld is `#guard cmp!`
over `partial def flatC` (`GidneyWeld.lean:96`), which the kernel cannot unfold. Verified experimentally:
for a `partial def`, `decide` fails with "reduction got stuck at the `Decidable` instance" while `#guard`
succeeds — `#guard` uses `unsafe evalExpr` (toolchain v4.29.1, `Lean/Elab/Tactic/Guard.lean:162`).

These are genuine build-breaking regression tests. They are not kernel-verified equalities, and
`Denote.lean:238` / `DenoteU.lean:310` describe `#guard` as kernel-checked (`SemiClassicalWeld.lean:68-71`
gets it right).

The same change deleted **13 kernel `rfl` theorems**, including:

> `git show HEAD:FormalRV/Shor/Program/GE2021Composed.lean:226-229` —
> `theorem ge2021_whole_circuit_weld : Com.useq (Com.useq Com.cskip (oursWindowBody 0)) (oursWindowBody 1)
> = interleavedPerWindowRecycledFF WE WM CM RS NN NW gS gI := by rfl`

followed by `#print axioms` on all nine. `interleavedPerWindowRecycledFF` — the per-window recycled object
that carries the paper's ~20M-qubit structure — is now referenced nowhere outside its own Audit directory.
`NOTE_GE2021.md:140-146` presents recycling's absence as a scope limitation; it is also a regression, and
the note does not say a kernel weld to that object was deleted in the same commit.

### H12. The repeated identical calls are cost padding

`pLoop4Pair` issues `unaryQROM` **three times with byte-identical argument lists** (`tA`), then twice more
(`tB`); `gidneyModAddFixup` twice with `pA`. `pUnloop3Pair` likewise. The paper does specify 2.5 lookups
per loop4 window, so charging 5 per pair is faithful to the *tally* — the defect is that the program
realizes them as adjacent cancelling copies of one lookup on a shared hardcoded `[0..10]` frame. The
object whose gates are being counted does one lookup of net work per pair while the ledger charges five.

This is the same defect `NOTE_GE2021.md:152-155` condemns in the deleted GE2021 program ("gave its compute
and uncompute passes byte-identical arguments").

### H13. The trade the notes describe did not occur

`NOTE_GIDNEY2025.md:166-167` frames the change as swapping a value-correct-but-94×-expensive object for a
count-accurate one. But `ourModexpBranchEGate` is a **constant fold that ignores the prime index**:

> `SelectEHModexp.lean:169-179` — `seqAll ((List.range P).map (fun _ => perPrimeBodyEGate w bits … p3 …))`

`fun _ =>`, over a **single** prime `p3`. Its value theorem computes `P × (one prime's coset contribution)`,
not the RNS/CRT reconstruction (`:134-136`, again `fun _ =>`). Three in-tree documents say so, and the gap
map states the `valueCorrect: yes` label "was over-declared". If the discarded object was never value-correct
in the paper's sense, no trade occurred.

### H14. A contradicting reviewer document sits beside the notes

`FormalRV/Shor/Program/THE_TWO_PROGRAMS.md` is git-tracked, unmodified on this branch, reviewer-facing,
and describes "the GE2021 program" as recycled and interleaved, built from `ctrl`:

> `:31-36` — "two exponent registers (:478) … a semi-classical QFT **interleaved** with the controlled
> multiplications (:528) … with the exponent qubits **recycled** (:572, :608) — one live wire per register,
> which is what buys the ~20M-qubit figure."

Its top-level listing at `:41-52` contains `controlled by qubit eWireY:` — the `ctrl` that
`NOTE_GE2021.md:27` says "is the point" to have removed. Its verification table advertises seven kernel
`rfl` welds, every one deleted by the change that added the notes.

A reviewer opening the directory finds two mutually exclusive descriptions of the same program with no
precedence marker.

---

## Answers to the three questions asked

**Is the program well-formed according to the BNF AST form?** Yes as a `Circ` term — but the *published*
BNF is not the language. It is hand-written, not transcribed: three of eighteen productions use terminals
`Circ.render` never emits (`embed at +`, `do↑`, `do↓`); `forRangeH` prints byte-identically to `forRange`,
so the dumps cannot distinguish them; `skip` and the `unless`-form `ite` have no production; `<gadget>`
omits the doc line every block carries; `prim` and `call` are literally the same production. The BNF cannot
parse its own dumps, and the rendering is **non-injective on the AST**, so no dump determines the term
that produced it. (The dumps themselves *are* machine-generated — see correction (i); at review time the
claim was unbacked because the emitter had been deleted, and it has since been restored.)

Two guards are weaker than advertised: `Circ.classicalOK` and `Circ.wellScoped` treat `.call` as a leaf,
so for `ge2021FullShor` (three calls) `classicalOK` is vacuous, and `paperGadgets`/`ge2021Gadgets` bodies
are never swept per-gadget the way `gidneyGadgets` is.

**Is it exactly the same as the two papers?** The schedules yes, the circuits no. Gidney-2025 reproduces
`tbl:subroutine-tallies` exactly but flattens the paper's single outer loop over |P| primes into eight
sibling loops, reverses the loop3 address width against the reference code, has no masked accumulator and
no result measurement, replaces the `vent` phase sweep with `W1` address-independent `Z`s, and collapses
Ekerå–Håstad's two registers into one. GE2021 reproduces the paper's lookup-addition *count* exactly but
not its factorization, omits the runway/coset padding entirely, and its headline sits 4.5–6.3% below all
three of the paper's own numbers.

**Is it consistent with the Lean formalized gadgets?** The welds that exist are real gate-list equalities.
But the anchor object for Gidney-2025 does not exist (C1); ten of GE2021's 27 gadgets — including the whole
coset-prep stage, the one the note says carries the real Toffolis — appear in no weld at all; `scIQFT`/`scStage`
as shipped are welded to nothing (the five `rfl` theorems live on a duplicate transcription and target
`semiClassicalCountdownAt`, and the repo's faithful `scIQFTAt` prefixes a bit-reversal cascade the shipped
gadget omits); and `phaseup` applies no phase — its `phaseWalkSkel` leaf is `skip`.

---

## MEDIUM
Each verified with file:line evidence; grouped by area. `(P)` = verifier downgraded or partly refuted the original claim.
- **bnf-fidelity / `bnf-terminals-do-not-exist-in-the-printer`** — Three of the eighteen published `<circ>` productions (NOTE_GIDNEY2025.md:44,49,50) use terminals the printer never emits — `embed` prints "at offset X:" (GateLang.lean:324,453), `forRangeDown` prints "for v = hi-1 down to 0 do" (:334), and `forRangeH` prints the SAME string as `forRange` (:330-332 vs :336-338), so no `do↑` marker exists. The BNF therefore cannot parse the dumps as written and cannot distinguish forRange from forRangeH. Impact is latent rather than live: neither dump contains an embed, a forRangeH or a forRangeDown, and the forRange/forRangeH distinction is pure `seq` association (same cost, same semantics). This is a documentation-fidelity defect (the BNF was hand-written, not transcribed from `render`), not a defect in either program — medium, not high.
- **bnf-fidelity / `forrangedown-is-not-mere-seq-association`** — NOTE_GIDNEY2025.md:75-76 is false for `forRangeDown`: it emits loop cells in REVERSE index order (GateLang.lean:817-823 folds over `(List.range hi).reverse`), which the repo's own #guard pins at GidneyPrograms.lean:1173-1175 as ((I;c₂);c₁);c₀ against forRange's ((I;c₀);c₁);c₂ at :1165-1167. Only `forRangeH` differs from `forRange` by mere `seq` association. The note misstates language semantics a reviewer is told to rely on; it does not corrupt either audited program, since neither uses `forRangeDown` (GidneyPrograms.lean:1157 states as much and neither dump contains "down to").
- **bnf-fidelity / `gexpr-nested-add-sub-never-parenthesized`** — `GExpr.prettyP` renders both children of `add`/`sub` at `paren = false` (GateLang.lean:76-77), so nested +/- chains print unbracketed while the published BNF (NOTE_GIDNEY2025.md:21-22) declares no associativity; with truncated Nat `-` (GateLang.lean:60) the rival parses are different functions, so the dumps do not determine the Lean term. The auditor's example (PROGRAM_GIDNEY2025_EXACT.txt:48 `addrBase+d-1` from `add addrBase (sub d 1)`, GidneyPrograms.lean:140) is real but its d = 0 divergence is guarded away by `ite (nz d)` at :139; the live witness is PROGRAM_GIDNEY2025_EXACT.txt:58-59 `W-1-j` from `sub (sub W 1) j` (GidneyPrograms.lean:147), where the rival parse `W-(1-j)` = `W` for every j ≥ 1 of the enclosing `for j in 0 ..< W`. Artifact-fidelity defect in the dump/BNF, not a Lean soundness defect.
- **bnf-fidelity / `bnf-cannot-parse-its-own-dump`** — The published grammar cannot parse the published dumps: `<gadget>` (NOTE_GIDNEY2025.md:54) omits the doc line every gadget block carries (PROGRAM_GIDNEY2025_EXACT.txt:36), `"skip"` (NOTE:35) is never emitted (GateLang.lean:312), and the `else`-only `ite` form `unless P:` (GateLang.lean:326,:455) has no production. Worse than reported: the dumps were not emitted by `GadgetEnv.pretty` either — that function puts the doc inline on the signature line (GateLang.lean:493), the dumps put it on the following indented line (:35/:36) — and no emitter for these two dumps exists anywhere in the repo (only scripts/emitters/EmitShorProgram.lean:32, for `shorProgram`), despite PROGRAM_GIDNEY2025_EXACT.txt:2 claiming "generated by Circ.prettyG … do not hand-edit". The BNF and the dumps are both hand-maintained and unreproducible.
- **bnf-fidelity / `gidney-dump-gadget-count-26-vs-33`** — NOTE_GIDNEY2025.md:4-6 states the dump covers "all 26 reachable gadgets"; the dump itself says 33 (PROGRAM_GIDNEY2025_EXACT.txt:31) and contains 33 `gadget` blocks. The note's completeness guarantee miscounts its own artifact by 7. The GE2021 pair is consistent (27 vs 27, dump line 10 — the finding's cite of :11 is off by one). Because no regeneration script for either dump exists in the repo, the count cannot be re-derived mechanically, so the discrepancy cannot be dismissed as a stale note.
- **bnf-fidelity / `classicalok-does-not-descend-into-calls`** — `Circ.classicalOK` (GateLang.lean:583-589) has no `.call` arm and returns true on every call, so NOTE_GIDNEY2025.md:73's "enforces `measure q c ⇒ c = q` across the whole library" is not what the guards it points at check. GE2021Paper.lean:240 is fully vacuous (`ge2021FullShor` = three `gc` calls, :220-228) and Gidney2025Paper.lean:326-327 is fully vacuous (`gidney2025PaperProgram` = forRange-wrapped calls); only Gidney2025Paper.lean:370-371 checks anything, namely the single `Circ.mz` at :353-355. The one real check, GidneyPrograms.lean:995, covers `gidneyGadgets` only; `paperGadgets` (Gidney2025Paper.lean:63) and `ge2021Gadgets` (GE2021Paper.lean:60) are never filtered though both are in `env` (:149, :98). The invariant currently holds in fact — neither local list contains a `measure` — but nothing in the published guard set would catch a violation added to either list.
- **cost-model-soundness / `circ-cost-getd-swallows-none-to-zero`** *(P)* — The defensible version: `Circ.cost` = `(cost? …).getD {}` (GateLang.lean:945) and neither audited artifact ever pairs a cost read with `costDefined`, contrary to the language's own prescribed discipline (:943-944). This is a real reviewer-relevant gap — definedness of the two programs' cost tallies is nowhere pinned directly, only derivable by chaining two `#guard`s. But the claimed exploitation does not exist: every cost `#guard` in Gidney2025Paper.lean and GE2021Paper.lean is anchored to a nonzero literal or a strict inequality, so a silent-zero would make them FAIL, and the one `0 == 7*0`-satisfiable guard is protected by the preceding one. Severity drops from critical to medium (latent hazard + missing discipline, no realized false claim).
- **g25-paper-structure / `vent-sweep-is-a-noop-on-unused-qubits`** *(P)* — The deferred `qpu.z(loop1_vent[j, Q_k])` sweep is replaced by W1 address-independent Z gates, so the program does not implement the phase correction that licenses loop1's measurement-based lookup uncomputation — NOTE_GIDNEY2025.md:117 misdescribes it. The '★ wrapper contributes ZERO Toffolis' claim (Gidney2025Paper.lean:339) is however materially harmless: the paper's own tally also charges nothing for this sweep, and the true cost is 1,712 Toffoli (0.0002%). Severity medium, not high: a structural misdescription with no cost consequence, and the 'untouched register' inference is wrong (the Zs collide with loop1 window 36).
- **g25-paper-structure / `no-masked-accumulator-no-result-measurement`** — Confirmed on substance with two citation corrections (py :24-28 not :23-27; main.tex :1103 not :1113). The program has no output accumulator at all, hence neither a superposition mask nor a result measurement, and masking is what sets P_deviant = 1.25% and E(shots) = 9.2 — the multiplier used to reach the 6.5e9 headline the program's 736,656,750 is compared against. Severity medium rather than high: the omission is entirely consistent with the object being a cost skeleton (finding 2), and NOTE:159-160 does disclaim value correctness — but NOTE:116-118's description of the wrapper as complete is wrong.
- **g25-resource-claim / `the-4.3-percent-match-is-never-checked-and-is-compensating-error`** *(P)* — 736,656,750 is never compared to 6.5e9 or to the implied 706,521,739 anywhere in FormalRV/Shor/Program/; the only acceptance there is `withinFactor 2` against the repo's own reconstruction, which is itself 15.4% below the paper. But the +4.3% per-factoring agreement is NOT unstated in the repo: ToffoliReproduction.lean:626-652 proves 6,777,242,100 and brackets it against 6_500_000_000, and :744-747 already records the adder-model sensitivity underlying the compensating-error argument. The defect is that none of that disclosure is carried into the Program layer or the NOTE.
- **g25-resource-claim / `withinfactor-2-is-a-4x-window`** — `withinFactor 2` admits [298,877,952, 1,195,511,808] — a 4x-wide window that a 2.00x-too-expensive candidate passes — and the companion 5e9..7e9 band admits the file's own reconstruction at 15.4% below the paper. Together they discriminate only order-of-magnitude blunders like the 116.6x deleted program, not the 1.23-1.29x per-op divergence present in the accepted program.
- **g25-resource-claim / `totalToffoli-is-a-hand-sum-not-a-cost-walk`** — `totalToffoli`'s eight per-body factors are cost-model-validated by §3 guards, but its eight iteration multipliers are hand-transcribed duplicates of the program's `forRange` bounds, and no guard ever compares `Circ.cost … .toff` of the program to `totalToffoli` at any |P| — even though the program is guarded call-free at |P|=1 (line 331) and one end-to-end `mx.cost` evaluation already exists at line 386 for a different assertion. A transposition between a loop bound and its multiplier would pass every current guard.
- **g25-resource-claim / `P-actual-21640-called-the-papers-P`** — Gidney2025Paper.lean:265 calls 21640 "the paper's `|P|`"; the paper's own tbl:symbols formula (main.tex:1038) gives 20806, which the repo proves at ToffoliReproduction.lean:447. 21640 comes from a claimed replication of `grid_search/prime_set.py`, a script absent from Library/, and it inflates `totalToffoli` by 4.01% (708,266,973 → 736,656,750) — comparable in size to the claimed +4.3% agreement with the paper's headline. The NOTE discloses this; the source comment misattributes it.
- **g25-weld-audit / `no-composed-object-to-weld-to`** — The seven §2 guards in Gidney2025Paper.lean (:164-213) compare single BODY objects only; no row fold and no composed eight-row object appears anywhere in the file, and RealModexpCircuit.lean never sequences its eight rows. Therefore the 'same order, same iteration counts, same per-window layouts' half of the translation claim (Gidney2025Paper.lean:262-264) has no counterpart object and is checked nowhere — though a full-scale row weld would be infeasible, and small-parameter row welds of the analogous Contig objects do exist at GidneyWeld.lean:355-368.
- **g25-weld-audit / `welds-are-not-kernel-checked`** — Every weld and cost check in the Gidney-2025 program layer is a `#guard`, evaluated by the Lean compiler/interpreter, not the kernel — `flatC` (GidneyWeld.lean:96) is a `partial def` the kernel cannot reduce, and I verified experimentally that `#guard` succeeds on partial defs where `decide` gets stuck. These are genuine build-breaking regression tests but not kernel-verified equalities, and the three audited files contain zero theorems. The mischaracterization is explicit elsewhere in the same directory (Denote.lean:238, DenoteU.lean:310 both call `#guard` kernel-checked), even though SemiClassicalWeld.lean:68-71 gets it right. This is a trust-class overstatement, not a soundness hole.
- **ge2021-paper-structure / `runway-derivation-is-a-point-fit`** — The claim that `numMultsOf`'s ceiling 'absorbs' the runway factor (g_sep+1)/g_sep is a single-point numerical coincidence at g_sep=1024: neither `numMultsOf` (no g_sep parameter) nor `numWinOf` (g_sep discarded) depends on g_sep, so the repo's lookup-addition count is constant across the paper's own g_sep sweep while the paper's varies (504,299.5 at g_sep=512 vs a constant 503,808). The repo's §3 header claim to have 'killed the reverse-engineering flag' is not supported outside the single parameter point.
- **ge2021-paper-structure / `modexpat-value-correctness-claim-false`** *(P)* — `multiplyAddAt_value`, advertised in WindowedComposedAt.lean:31, does not exist anywhere in the repo — that part is a genuine defect in the header of the very file being translated. But `ModExpAtEncodedMatchesResidue` has several built instances, two of them for gates literally containing `multiplyAddAt`. The honest correction to NOTE_GE2021.md:147-149 is weaker than 'false': what is proven is one multiply block, conditional on a no-wrap hypothesis plus an un-built OUT read-out adapter (ModExpAtLayoutAdapterInstance.lean:459-464, 'RESIDUAL (A)') or on `UnmulSpecRfree` — and every such theorem requires `numWin * w = bits`, which fails at the counted parameters (10240 ≠ 2048). Nothing establishes value correctness of `modExpAt` as a whole.
- **ge2021-paper-structure / `trailing-qft-regression-flagged-by-same-file`** — Understated, as claimed. `ge2021FullShor` re-adopts the exact top-level shape GidneyPrograms.lean:921-926 records as a misrepresentation of the paper's headline claim, and drops the |+⟩ preparation the deleted version had. The paper interleaves the QFT with the multiplications (main.tex:495, :528), so this is an ordering/correctness deviation and not solely a qubit-count one. The repo's own recycled register (`ehRecycledRegister`, GidneyPrograms.lean:927) is private and unreferenced.
- **ge2021-paper-structure / `guards-cannot-see-the-defects`** — Two of the four §6 rows in NOTE_GE2021.md:106-118 carry no information: `full.toff = modexp + prep` is a consequence of the definitional additivity of `Circ.costN?` over `.seq` (GateLang.lean:910-913) and can only fail if scIQFT's Toffoli count is nonzero, which is guarded separately; `wellScoped` (GateLang.lean:594-596) is variable-name scoping with no qubit-index or aliasing analysis. Nothing in the checked set constrains how the three top-level stages share qubits. Additionally, `Circ.cost` degrades an un-costable circuit to zero cost via `.getD {}` (GateLang.lean:945), so a cost-model gap presents as 0 Toffoli rather than as a guard failure.
- **ge2021-weld-audit / `width-blowup-per-window-address-registers`** — Factually confirmed: `addrBaseOf` strides 2*w per window, so at paper parameters the modexp allocates numWin*2*w = 20,480 address+ancilla qubits against the paper's 3n+O(lg n) ~ 6,200 -- a 3.3x blow-up, disclosed in the repo object (WindowedComposedAt.lean:37-41) but not in the note. However the note's conclusion ("this program says nothing about the qubit count", NOTE_GE2021.md:143-144) is a total disclaimer and is not itself falsified; only the stated *reason* (recycling alone) is incomplete. Severity medium, not high.
- **ge2021-weld-audit / `runway-folding-absent-from-circuit`** — Confirmed with a corrected tex citation. The arithmetic of the gap decomposition is right (503808*1 + 503808*86 = 43,831,296), but the circuit contains no runway registers, no coset padding and no runway-folding additions: `runwayGap` (GE2021Paper.lean:194) is a Nat formula over literals, and none of the 27 reachable gadgets (PROGRAM_GE2021_EXACT.txt:12) performs the fold the paper describes at main.tex:680-681. So the 86-per-lookup term is a paper cost the circuit OMITS, not one it reproduces -- a faithfulness gap, not an accounting one.
- **ge2021-weld-audit / `fullenv-coset-prep-degenerate`** — Confirmed with one refinement. At `fullEnvG` the uncompute pass of `mulInPlaceConst` multiplies by (2^5 - 4111) mod 2^5 = 0, because GExpr `sub` is truncated Nat subtraction (GateLang.lean:60) and `cinv` is not reduced mod 2^bits first (note 4111 mod 32 = 15 is the correct inverse). The register does end up holding k + N*j; the defect is that the accumulator is left holding j, entangled with it, so the prep produces sum_j |k+N*j>|j> rather than the coherent coset state. The `toff > 0` guard (GE2021Paper.lean:255-260) passes anyway because `relocAdder` is emitted regardless of the constant. Every §6 guard in the file is evaluated at this one environment and none can see the defect.
- **ge2021-weld-audit / `nothing-new-is-built-false`** — Confirmed. 10 of the 27 reachable gadgets (cosetPrepFromZero, hadamards, mulInPlaceConst, mulAccConst, ctrlAddConst, cPrepMasked, addConstInto, cPrepConst, scIQFT, scStage) appear in no `cmp!` weld anywhere in GidneyWeld.lean, and the repo's own coset-prep object is a different, noncomputable construction with no resource theorem (GidneyPrograms.lean:588-593; RunwayPrepCore.lean:405). "Nothing new is built" (GE2021Paper.lean:17-18) is true of the four-level modexp fold in whose paragraph it appears, but false of `ge2021FullShor`, whose entire state-preparation stage -- the one the note says carries real Toffolis -- is new, unwelded code.
- **ge2021-weld-audit / `weld-coverage-qstart-zero-and-W-equals-bits`** — Confirmed. The four level welds are genuine structural gate-list equality, but all four fix qStart = 0 and W = bits (GE2021Paper.lean:117,123,130,137), and the four `ge2021Gadgets` bodies are never scope-checked -- the repo's `wellScoped`/`classicalOK` guards filter `gidneyGadgets` only (GidneyPrograms.lean:995, :1014) and GE2021Paper.lean has no analogue. Since an undeclared variable evaluates to 0 (GateLang.lean:57), a misspelled `qStart` is invisible; since W = bits everywhere, a W/bits swap inside `babbushLookupAdd` is invisible. Mitigation: the leaf welds do use nonzero addrBase (40, 60), so register-offset coverage is non-zero one level down.
- **ge2021-weld-audit / `guards-are-compiler-evaluated-not-kernel`** — Confirmed. No GE2021 weld in this branch is kernel-checked: GE2021Paper.lean declares zero theorems, `#guard` evaluates via `unsafe evalExpr` (v4.29.1 Guard.lean:162, the repo's own toolchain), and the comparison runs through `partial def flatC` (GidneyWeld.lean:96) which the kernel cannot reduce. The branch simultaneously deleted GE2021Composed.lean, which held 8 `rfl` theorems welding a GE2021 program against `interleavedPerWindowRecycledFF` -- so the trade is kernel-strength welds against the paper-faithful per-window recycled object for evaluated welds against `modExpAt`. Caveat: a false `#guard` is a build error, so a green build is genuine (if non-kernel) evidence, and the note does not explicitly claim kernel strength.
- **program-wellformed / `wellscoped-classicalok-do-not-descend-through-call`** *(P)* — `Circ.freeVars`/`arrSyms`/`classicalOK` treat `.call` as a leaf (GateLang.lean:551, :566, :583-589), so the top-level `wellScoped`/`classicalOK` guards at GE2021Paper.lean:235-240 and Gidney2025Paper.lean:320-327/364-371 certify only the top-level argument expressions — and the `["T"]` at GE2021Paper.lean:238 is decorative since `ge2021FullShor.arrSyms = []`. That is a genuine gap in two of the four rows of each note's "what is checked" table. It is NOT vacuous overall: the 101 library gadget bodies are swept per-gadget with `T` declared at GidneyPrograms.lean:994-996 and :1013-1016 (a sound compositional discipline), and all 11 new gadget bodies are pinned by gate-for-gate welds (Gidney2025Paper.lean:164-213, GE2021Paper.lean:115-141) that a zero-reading array would break. Medium, not high.
- **program-wellformed / `structural-guards-only-at-toy-parameters`** *(P)* — Correct and material: the only explicit call-free guard is Gidney2025Paper.lean:329-331, on `gidney2025PaperProgram` (not `gidney2025FullShor`) at |P| = 1 against the program's own |P| = 21640; GE2021 has none; and every §6 cost guard runs on the 5-bit / 3-bit-window / 2-multiplication toy `fullEnvG` (GE2021Paper.lean:230-233) rather than the §4 RSA parameters (:165-168). The RSA-2048 totals at Gidney2025Paper.lean:399-407 and GE2021Paper.lean:170-172 are unmechanized hand arithmetic — no guard ties their iteration factors to the loop bounds at Gidney2025Paper.lean:270-307. One correction: the full programs' call- and prim-freeness at the toy env IS forced, indirectly, by the strict inequalities in the cost guards (Gidney2025Paper.lean:379-380, GE2021Paper.lean:259-273) together with `costN?` returning `none` on `.call`/`.prim` (GateLang.lean:902-903). Medium stands.
- **repo-gadget-consistency / `phaseup-contains-no-phase`** — CONFIRMED on all facts; severity reduced from high to medium. `phaseup` applies no phase — its `phaseWalkSkel` leaf is `skip` — and the language could have expressed the CZs (`Circ.CZ a b = ctrl a (Rz b 0)`, GateLang.lean:202), so the omission is not a language limitation. Mitigating, and the reason for medium: the deviation IS disclosed on the repo side in the same breath (SplitPhaseFixup.lean:838-840 calls it the 'T-content twin'; RealModexpCircuit.lean:49-50 says 'The phaseup COUNT lives on the Gate-level twin'), Gidney2025Paper.lean:19 names `splitPhaseLookupSkeleton` as the weld target rather than `splitPhaseLookup`, GidneyPrograms.lean:208 says 'its CZ leaves are Clifford, so T-free', and the artifact's stated deliverable is the Toffoli count with value correctness explicitly disclaimed. The genuine residual overclaim is narrow: GidneyPrograms.lean:219 documents `phaseup` as 'one-hot the hi half, PHASE-WALK the lo half' when the middle factor performs no phase walk at all, and NOTE_GIDNEY2025.md never tells the reviewer the leaf is a cost stand-in.
- **repo-gadget-consistency / `sciqft-unwelded-and-missing-bit-reversal`** — CONFIRMED on evidence; severity reduced from high to medium and the WHY refined. The `scIQFT`/`scStage` gadgets the two shipped programs call are welded to nothing — the five `rfl` theorems live on a duplicate transcription (`scGadgets`) and stop at `semiClassicalCountdownAt` — and the repo's own faithful `scIQFTAt` prefixes a bit-reversal SWAP cascade the shipped gadget omits. Correction: the duplicate is not a divergent transcription — `scStage` (GidneyPrograms.lean:166-171) and `scStageAt` (SemiClassicalWeld.lean:57-59) emit the identical gate sequence, differing only in `seq` association, which is exactly why a `rfl` weld cannot be reused across them; likewise `scIQFT`'s accumulate fold vs `scCountdownAt`'s head-first recursion. So the real gaps are (a) no bit reversal and (b) no theorem or guard of any kind attaching `scIQFT` to a repo object. Medium rather than high because `scIQFT` contributes 0 Toffoli in an artifact whose stated deliverable is the Toffoli count, and NOTE_GE2021.md:141-143 scopes its claim to exactly that ('correct for the Toffoli count'). The missing SWAPs are nonetheless a genuine semantic difference (the index-dependent phase ladder acts on permuted wires), not merely a relabelling of the output bits.
- **repo-gadget-consistency / `papercost-not-the-papers-costs`** — CONFIRMED. The acceptance criterion's per-op costs are not the paper's: main.tex:993/996 give addition n−1 and lookup 2^n−n−1, while Gidney2025PaperCost.lean:69/75 use 2^a−1 and r, making the criterion 597,755,904 against 550,254,308 on its own eight rows (8.6% high). Two refinements. (1) The lookup deviation is DISCLOSED in the same docstring sentence (:19-20 'the lookup is BABBUSH UNARY ITERATION, cost $2^a - 1$'), and the paper is itself internally inconsistent here (main.tex:1204 says 57 CCZ but :1210 says '64 used by a 6 qubit lookup'); the UNdisclosed deviation is `addCost r = r` vs the paper's r−1. So ':11 Everything is transcribed' is the false claim, not each individual number. (2) The largest single discrepancy the auditor cites — phaseup 42 vs the paper's 8 — is NOT in the criterion file (whose `phaseupCost a = 2^(a/2)` IS the paper's) but in the PROGRAM, which resolves `phaseupCost` to ToffoliReproduction's via the unqualified open at Gidney2025Paper.lean:49. Verdict, severity and the auditor's own caveat ('not enough to flip the current verdict') all stand.
- **repo-gadget-consistency / `program-level-guards-do-not-descend-into-calls`** — CONFIRMED. `Circ.wellScoped` and `Circ.classicalOK` are top-level-only — `.call` falls through `classicalOK`'s catch-all (GateLang.lean:589) and contributes only its arguments to `freeVars`/`arrSyms` (:551, :566) — so for `ge2021FullShor`, which is three calls, `classicalOK` is vacuous, and `gidney2025FullShor.wellScoped` passes while the expanded program reads an array ("T") not in its declared list. The gap is real for `paperGadgets`/`ge2021Gadgets` because no per-gadget guard covers them (only `gidneyGadgets` is filtered, GidneyPrograms.lean:994-996, :1013-1015). One mitigation worth recording: `paperGadgets` and `ge2021Gadgets` bodies contain no `measure` at all, so the missing per-gadget `classicalOK` has nothing to catch there; the live exposure is the missing per-gadget `wellScoped`, under which a mistyped parameter name inside a paper gadget body would silently evaluate to 0. Medium is right.
- **repo-gadget-consistency / `welds-are-point-checks-not-theorems`** — CONFIRMED. Every weld carrying the two programs is a `#guard` evaluating `flatC … == flatE …` at one to three hand-chosen tuples; there is no parameter-quantified theorem in GidneyWeld.lean, and `flatC` being `partial` plus `cmp!` returning `Bool` means none is possible without new machinery. The out-of-sample divergence at n ≤ 1 is real and reproduced. The auditor's own scoping is accurate and should be kept: this divergence is NOT reachable from either shipped program (register widths are ell=21, f=33, ell+lenm=32, all ≥ 2), so it demonstrates that the sampling misses real disagreements rather than exhibiting a live bug. The finding's statement that 'the sole `rfl` theorems in the layer are about a different gadget set' is also correct — the five `rfl` theorems are in SemiClassicalWeld.lean:80-102 on `scGadgets`.
- **wiring-coherence / `no-wiring-guard-and-no-denotation-connects-either-program`** — Confirmed, and corroborated by the repo's own documents, which the finding did not cite: LANGUAGE_FINDINGS.md:97 'D8. No well-typedness / disjointness discipline' and LANGUAGE_RECONCILIATION.md:164 '| D8 | no well-typedness / disjointness / footprints | **NOT addressed.** … `wellScoped` (variable *scope*) … is a different property. There is still no `dim`, no `CCX`-index-distinctness, no per-gadget footprint.' So the absence of any wiring predicate is a known, documented, unremediated gap, and the six passing #guards are being presented as structural certification of exactly the property they cannot see. Medium is the right severity for this one: it is the enabling condition for findings 1-6 rather than an independent defect.

## LOW
- **bnf-fidelity / `bnf-there-is-no-third-inductive-is-false`** — NOTE_GIDNEY2025.md:14-15 miscounts: GateLang.lean declares three inductives (GExpr :40, GPred :105, Circ :142), and the published BNF transcribes all three. The sentence "there is no third inductive" is simply wrong — a word-count error in the note's own self-check invitation, with no effect on the grammar or the code. The additional clai
- **bnf-fidelity / `rz-angle-exponent-printed-unparenthesized`** — The printer does emit the Rz exponent unparenthesized (GateLang.lean:317/:441 with :85 `prettyP false`), so both dumps read `Rz(base+k, -π/2^j-k)` (PROGRAM_GIDNEY2025_EXACT.txt:254, PROGRAM_GE2021_EXACT.txt:172). But the claimed ambiguity does not exist: the published production (NOTE_GIDNEY2025.md:40) makes `-π/2^` a terminal followed by
- **bnf-fidelity / `prim-and-call-are-the-same-production`** — `Circ.render` prints `prim` and `call` identically (GateLang.lean:321 vs :322) and `renderG` falls back to the prim form for unresolved calls (:446-451), so NOTE_GIDNEY2025.md:45 and :51 are literally the same production and the dump cannot distinguish the escape hatch from a gadget macro. The note's safety claim that neither program cont
- **cost-model-soundness / `costn-unbound-var-returns-some-zero`** — Defensible: `Circ.costN?` performs no scope check, so an unbound variable evaluates to 0 (GateLang.lean:57) and a loop over an unbound bound returns `some {}` (:914-920) — a zero cost that passes `costDefined`. This is strictly worse than `none` and contradicts the blanket 'REFUSED rather than … zero cost' at :497-501. NOT defensible: tha
- **cost-model-soundness / `headline-totals-never-touch-the-cost-model`** — Defensible residue: neither headline is produced by running `cost?` on the program term; the unchecked link in the Gidney-2025 chain is the ITERATION COUNTS (the `(PP+1)*W1`, `PP*lenm`, `PP*(W3−2)*W3`, `PP*W4/2` multipliers at Gidney2025Paper.lean:399-407 are hand-written and never compared to the program's own `forRange` bounds), plus th
- **cost-model-soundness / `section3-pins-t-not-toff`** — Defensible: §3's per-body evidence is stated in `.t`, not `.toff`, so a reviewer who follows the note's pointer to the `toff` field inspects a field §3 does not use. NOT defensible: that the no-`Rz` property is unchecked — Gidney2025Paper.lean:384-388 pins `c.t == 7 * c.toff` for the whole modexp with all eight bodies instantiated at pape
- **cost-model-soundness / `t-field-is-not-a-t-count-when-rot-is-nonzero`** — CONFIRMED as a fact about the cost model, but the 'misleading' framing is weaker than presented and severity is low. The model is explicit rather than silent about this: the `rot` field exists precisely for it, `rzCost`'s own docstring (GateLang.lean:863-866) says 'Only `k ≥ 3` needs synthesis and is a genuine `rot`', and GidneyPrograms.l
- **cost-model-soundness / `ge2021-per-lookup-cost-validated-at-a-degenerate-point`** — CONFIRMED but severity medium → low. Two qualifications: (a) the `w` vs `W` confusion IS excluded by this data point (2^3−1 = 7 vs 2^5−1 = 31), so only the `bits` vs `W` term is degenerate, and the gadget source makes it plain that the adder takes `bits` (cuccaroAdder [bits, q]) and never `W`; (b) the larger unexercised extrapolation is t
- **cost-model-soundness / `crzcost-undercounts-a-controlled-phase-gate`** — CONFIRMED as stated, at low severity. `crzCost` (GateLang.lean:876-877) undercounts every controlled phase at k ≥ 1 by exactly one index-(k+1) rotation, because the docstring's justifying identity is for a symmetric `Rz` while the constructor at :153 defines a `P(θ)` phase gate. It touches only `t`/`rot`, never `toff`, and only the Toffol
- **g25-paper-structure / `pair-body-is-not-the-papers-window`** — The finding's substance is right — the paper's fractional counts come from a probability-1/2 classically-conditioned comparison inside a uniform window, not from two structurally different adjacent windows, and the pair body realises only the arithmetic mean. But this is explicitly disclosed as a modelling decision in three places (Gidney
- **g25-paper-structure / `P-21640-not-the-papers-parameters`** — Factually correct: the headline 736,656,750 is evaluated at |P|=21640 from a generator script absent from the arXiv package, not at the paper's own 20806, contributing +4.0%. Severity low, not medium: it is disclosed twice and prominently (NOTE_GIDNEY2025.md:128 and :161-162, the note's own 'where to attack' list), and the docstring is ex
- **g25-paper-structure / `unloop2-is-loop2-not-its-inverse`** — Correct: row 8 is the forward loop2 body, not its inverse, and the register width is constant where the paper's shrinks/grows. Severity low: it is cost-neutral, it is disclosed verbatim in the code comment being audited (Gidney2025Paper.lean:305 'same body as loop2'), and it is inherited from the repo object rather than introduced here. T
- **g25-paper-structure / `synthetic-tables-and-wrong-moduli-schedule`** — Correct, with one wrong line citation (:169 → :176 for loop3, :269 for unloop3). The modulus schedule rotates every window-pair where the paper holds one global truncated modulus across all of loop4 and one per-prime modulus across each prime's 35 loop3/unloop3 windows, and the tables are a pseudorandom 4-bit hash. Severity low as claimed
- **g25-paper-structure / `note-gadget-count-stale`** — Confirmed exactly as stated: the note says 26, the artifact it points at says 33 and contains 33 `gadget` blocks. A stale documentation number in the reviewer note, no effect on any claim about the code.
- **g25-resource-claim / `circ-cost-getD-zero-on-uncostable`** — The `toff` accounting is sound (single increment site, `xCtrlCost 2`), and the §5 guard at Gidney2025Paper.lean:374-380 cannot in fact pass vacuously: an all-zero `getD {}` on either side makes `cf.toff == cm.toff` or `cf.meas > cm.meas` fail. The real, minor, gap is hygienic: the file uses `Circ.cost` against its own docstring's instruct
- **g25-weld-audit / `total-never-linked-to-the-program`** — `totalToffoli` is a hand-written Nat formula never connected to `gidney2025PaperProgram`'s own cost model at any parameter, and the cheap |P|=1 cross-check was not written. I verified the two transcriptions currently agree and that the formula evaluates to exactly 736,656,750. NOTE_GIDNEY2025.md:156-158 already discloses the substance ('i
- **g25-weld-audit / `lookupcost-miscites-the-paper-line`** — One of the three per-operation costs miscites its line: main.tex:1204 gives 2^a−a−1 (57 at a=6) while Gidney2025PaperCost.lean:69 defines `lookupCost a := 2^a − 1` (63), and the correct formula already exists unused at ToffoliReproduction.lean:679. The phaseup cost does NOT miscite — Gidney2025PaperCost.lean:72's `2^(a/2)` reproduces main
- **g25-weld-audit / `falsification-is-prose-only`** — The '746 vs 409 gates' ROW4 falsification exists nowhere in the repository — not as a live negative test, not commented out; the only string '746' anywhere under FormalRV/Shor/Program/ is in the note's own prose at NOTE_GIDNEY2025.md:145, and Gidney2025Paper.lean's sole negative guard (:420-422) is an unrelated numeral comparison. A revie
- **g25-weld-audit / `welds-are-single-point-not-parameter-uniform`** — All seven welds are `#guard`s at a single concrete parameter point rather than universally quantified `rfl` theorems, and both pair bodies are welded only at pair index i = 0, base = 0. That is real but weak-severity: the widths are the paper's, and the ROW5/ROW6 fixtures do use distinct per-window tables and moduli, so the threading is e
- **ge2021-paper-structure / `runway-gap-is-a-missing-subcircuit`** — The two-term decomposition is genuine and the 86 is derived from the model's own n·g_pad/g_sep term (GE2021Paper.lean:194-197), not fitted; only the `+1` is asserted. The residual criticism is a wording one plus one real omission: NOTE_GE2021.md:92-102 says the gap is 'reproduced', but the circuit contains no runway registers and no coset
- **ge2021-paper-structure / `ekera-hastad-structure-absent`** — The §6 title 'GE2021 is Ekera-Hastad period finding' is loose — there is one exponent register and one QFT where main.tex:478/485 describes two — but the paper itself declares the number of registers and QFTs immaterial to the construction being costed (main.tex:496) and the artifact does carry the EH parameter n_e = 1.5n. This is a titli
- **ge2021-paper-structure / `width-not-the-papers-3n`** — NOTE_GE2021.md item 5 attributes the program's silence on qubit count solely to missing recycling, but the translated object is disqualified independently: WindowedComposedAt.lean:37-41 states it stacks a fresh 2w-wide region per window (numWin·2w = 20,480 qubits at the counted parameters, ≈4x the paper's 3n + O(lg n) ≈ 6,150 at main.tex:
- **ge2021-weld-audit / `paper-model-number-hardcoded`** — The defensible core: `WindowedCostModel` is imported at GE2021Paper.lean:39 and never used, and the model side of the acceptance equation is the bare literal `paperModelToffoli := 2622824448` (:192) rather than an evaluation of the formalized ℚ-valued model, so a change in `WindowedCostModel` would not break this file's guard. But the fin
- **ge2021-weld-audit / `falsification-prose-only`** — Confirmed as stated but severity is low, not medium. NOTE_GE2021.md:120-121's "Falsification actually run" describes a check that is not present in the artifact -- GE2021Paper.lean has only positive `#guard cmp!` welds and no negative test anywhere in FormalRV/Shor/Program/*.lean for the `tOff = 0` defect. It is unverifiable from here rat
- **ge2021-weld-audit / `sciqft-welded-object-is-a-different-declaration`** — The code observation is right -- the kernel-`rfl` welds live on `scLadderAt`/`scStageAt`/`scCountdownAt` in a private `scGadgets` env that is not in `GE2021Paper.env`, so the `scIQFT`/`scStage` the program actually calls are unwelded. But the inference fails: SemiClassicalWeld.lean:15 names its target as the repo's ladder and never claims
- **ge2021-weld-audit / `flatc-mz-peephole-overclaims-reset`** — Confirmed exactly as stated. GidneyWeld.lean:98-101 emits `Instr.mz` (measure-and-reset) in BOTH branches of the peephole, so a bare `measure q c` followed by an unrelated `cif c' (X q')` still canonicalizes to a reset -- the precise confusion the :65-67 comment says was repaired. It does not bite the GE2021 program (its two measure sites
- **ge2021-weld-audit / `toplevel-scope-and-classical-guards-vacuous`** — Confirmed as stated, including the auditor's own qualification. `ge2021FullShor.classicalOK` (GE2021Paper.lean:240) is `true` regardless of gadget contents, because `Circ.classicalOK` has no `.call` case and falls through to `| _ => true` (GateLang.lean:589). The `wellScoped` guard's array half is likewise vacuous (a `.call`'s `arrSyms` i
- **hygiene-and-build / `total-is-a-formula-never-derived-from-the-program`** — Factually correct: in both files the headline total is a standalone `Nat` expression over literals, never compared to `Circ.cost` of the program at any parameters, and Gidney2025Paper.lean:382-384's comment claims a check its `#guard` does not perform. But I executed the missing check myself and both formulas match the programs' own cost 
- **hygiene-and-build / `default-root-imports-untracked-files-again`** — Reachability of the three Program files from the default target is confirmed, and their guards do pass (both modules elaborate clean). The "9702 jobs green" figure was nevertheless measured on a working tree whose FormalRV.lean (lines 44, 54-56, unstaged) pulls in an import closure of 20 untracked .lean modules — not 4 — so no clean clone
- **hygiene-and-build / `notes-misstate-checkable-self-descriptions`** — Both self-descriptions are wrong as claimed: the Gidney dump declares 33 gadgets against the note's 26, and check_layering.py prints 10 R8 lines against GidneyChain.lean:26's 11 (the 11th belonged to a now-deleted module named at GidneyChain.lean:24). No committed script regenerates either dump, so "generated by `Circ.prettyG`" is unrepro
- **hygiene-and-build / `cost-getD-default-safety-net-unused`** — Accurate and appropriately self-limited. `Circ.cost` defaults an undefined tally to all-zero (GateLang.lean:944), the language author's own instruction to pair it with `#guard costDefined` (:942-943) is followed nowhere in the three Paper files, `noCall` is asserted only for `gidney2025PaperProgram` (Gidney2025Paper.lean:331) and never fo
- **program-wellformed / `note-gidney2025-gadget-count-wrong`** — NOTE_GIDNEY2025.md:5 says "all 26 reachable gadgets"; the true count is 33, as both the dump header (PROGRAM_GIDNEY2025_EXACT.txt:31) and an independent call-graph closure over `Gidney2025Paper.env` confirm. GE2021's 27 is correct. This is a stale number in the reviewer note, contradicted 26 lines later by the artifact it points at; it ch
- **program-wellformed / `gexpr-pretty-loses-associativity`** — The printer really is lossy — GateLang.lean:77 gives the right child of `.sub` `paren = false`, so distinct ASTs print identically and, because `.sub` is truncated (GateLang.lean:60), the readings are not interchangeable in general. But the consequences claimed ("the dump does not determine the circuit", "any hand-check of a qubit layout 
- **program-wellformed / `rz-rotation-index-unparenthesised`** — The `Rz` arm at GateLang.lean:441 does print its rotation index unparenthesised (unlike `.pow` at :80), so a compound index such as `sub (sub j k) 1` would print ambiguously. But no such index occurs: the only compound Rz index in either program is `sub (v "j") (v "k")` printing "j-k", which is unambiguous, and the note's BNF (NOTE_GIDNEY
- **program-wellformed / `prim-prints-as-an-unresolved-call`** — The `#guard` message at GidneyPrograms.lean:1015 does assert something its guard (`wellScoped`, GateLang.lean:594-596) never tests — a real overstatement in a guard string, and there is no `Circ.primFree`. But the property is not merely eyeballed: the cost guards at Gidney2025Paper.lean:374-380 and GE2021Paper.lean:255-273 machine-refuse 
- **program-wellformed / `ctrl-free-claim-not-machine-checked`** — NOTE_GE2021.md:27-30's central paper-faithfulness claim ("contains no `ctrl`") is true of the current tree — verifiable in one grep of the dump — but is enforced by nothing: `Circ.ctrlFree` (GateLang.lean:525) has no consumer in the repo, and applying it to `ge2021FullShor` would be vacuous anyway since its `| _ => true` catch-all at :530
- **program-wellformed / `dump-has-no-committed-generator`** — Confirmed: no committed script or `#eval` produces either .txt, and the "generated by Circ.prettyG" provenance at PROGRAM_*_EXACT.txt:2 is imprecise — `prettyG` (GateLang.lean:470) cannot emit the file's TOP LEVEL / GADGETS REACHED headers, and `GadgetEnv.pretty` (:491-495) puts the doc on the gadget's own line, unlike the dumps. So the d
- **repo-gadget-consistency / `gatelang-permits-degenerate-indices`** — CONFIRMED as stated, at low severity. Nothing in `GateLang` requires `CX`/`CCX` indices to be distinct, and both denotations give `CX q q` a destructive wire-clear rather than an error or identity, which `reverseOk` would nonetheless certify as self-inverse. This is a language-design gap against the module's own stated principle (GateLang
- **repo-gadget-consistency / `dump-and-note-drift`** — CONFIRMED, low. NOTE_GIDNEY2025.md:5 says 26 reachable gadgets; the dump it points at declares and lists 33 (PROGRAM_GIDNEY2025_EXACT.txt:31,33). The rendering ambiguity is real: `Circ.render`/`Circ.renderG` splice `k.pretty` (which is `prettyP false`, so unparenthesized) directly after the literal `"-π/2^"`. One citation correction: the 

## Refuted
- `note-pair-rows-iterated-half-as-often` — The finding misidentifies the baseline. I opened the paper: Library/2505.15917/source/main.tex, tbl:subroutine-tallies, gives the row iteration counts as "loop4 & $|P| \cdot W_4$" and "unloop3 (body) & $|P| \cdot (W_3 - 2) \cdot 2 \cdot W_3$" — the unloop3 row's WINDOW count is already twice loop3's, in the paper itself. The program's pair loops are Gidney2025Paper.lean:289 `forRange "i" n0 (div (

## Coverage note

The completeness critic verified three claims that hold and were not otherwise tested: the `prim`
claim is true (`shorProgram` really does carry exactly three, pinned structurally in
`AuditManifest.lean:16-26`); the `cif` lowering claim at `NOTE_GIDNEY2025.md:72` is exactly right
(`GateLangLower.lean:80-83`); and the `Circ.toBaseCom!` silent-identity hazard
(`GateLangLower.lean:129`) — the defect that bit the deleted `ge2021InterleavedCircuit` — is **not**
live for either shipped program: instantiated, both give `noCall = true` and `comReady = true`.
Nothing guards that, but it holds today.
