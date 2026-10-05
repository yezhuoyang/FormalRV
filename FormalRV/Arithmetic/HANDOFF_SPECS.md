# ✅ THE SPEC COLUMN IS CLOSED — 0 GAPS (2026-08-24). WHAT IS OWED NOW IS §1'S SUCCESSOR: PROOF.

**Every gadget under `FormalRV/Arithmetic/` carries a `spec`, across all 16 `.prog` files.**
The counter reads `0`; `check_arith_progs`, `check_gadget_body_scope`, `check_prog_no_dup_gadget`,
`check_orphan_docstring` and `check_specs_parsed` are all `rc=0`.

★ **NONE OF THE 11 WAS BLOCKED ON MATHEMATICS.** Every one closed by being willing to name
something the previous framing treated as unnameable:
  * `ccBoundedReduce` — "a spec here would be FALSE" meant *write a different spec*: the flag is
    provably dirty, so the row states `cmpGE(x, M)` instead of `|0⟩`.
  * the four `gid*` cascades — "a statement about the whole adder" meant *name the carry chain*;
    five `define`s (`gCarry`/`gAWord`/`gBWord`/`gCWord`/`gRevC`) turned all four into ordinary rows.
  * `ccCtrlModAddConst`/`mmStep` — the plumbing gap was a wire-separation question, and at
    `mmStep`'s fixed layout the separations discharge to arithmetic on literals.

⚠⚠ **AND CLOSING THEM FOUND TWO MORE FALSE COST CLAIMS IN ALREADY-SPECCED ROWS**, both the same
shape as §1: a parent priced off a rounded skeleton instead of off its parts.
`maModAddConst` was short one adder in ALL FOUR non-zero keys (`cc29cbc7`), and `mmConstGate`
dropped every popcount term from `clifford`/`ops` (`93ca1ee8`) — 16–30 clifford per window.
★ **The lesson for whoever writes the next parent: sum the components, do not round them.**
Writing a child exactly is what exposes a parent that was not.

⚠ Three GUARD defects also surfaced, all with one root cause — `a3728a1f`, `18d54e3b`, `a3c79a64`.
**A guard that walks a tree other sessions write into will eventually report their scratch as your
defect.** `check_arith_progs` and `check_prog_no_dup_gadget` now skip `_scratch_*`; the former also
no longer prints the TOTAL file count as its failure count.

---

<details><summary>The original brief (11 left), kept for its reasoning</summary>

**Your job in one line: every gadget under `FormalRV/Arithmetic/` carries a `spec`, and no spec is
a conjecture.** 53 of 64 do today. The 11 that remain are listed in §2 with the reason each one is
harder than it looks.

⚠⚠ **READ §1 AND §3 BEFORE WRITING ANY SPEC.** §1 is a defect in an already-PROVED row — fix it
first, it is cheap and it is wrong in the repository right now. §3 is five reader limits, each
measured with a control pair; re-deriving any of them costs a cycle.

★ **The `.prog` sweep itself is DONE** — 16 of 16 subfolders, see [`PROGS.md`](PROGS.md)
§`THE .prog SWEEP IS COMPLETE`. [`HANDOFF_PROG_SWEEP.md`](HANDOFF_PROG_SWEEP.md) is the previous
handoff and its Stage 1 is closed; its Stage 2 (bind every proof to its parse) is still owed and is
the natural work AFTER this.

---

## 0. RUN THESE FIRST — state as of 2026-08-24, end of session

```
PYTHONIOENCODING=utf-8 python scripts/checks/check_arith_progs.py        # expect 16/16 ok
PYTHONIOENCODING=utf-8 python scripts/checks/check_gadget_body_scope.py
PYTHONIOENCODING=utf-8 python scripts/checks/check_prog_no_dup_gadget.py # rc=0, 3 cross-file
python scripts/checks/check_orphan_docstring.py
PYTHONIOENCODING=utf-8 python scripts/generators/build_arith_ledger.py --check
```

The spec-coverage counter — **run it, do not trust the number below**:

```
for f in $(find FormalRV/Arithmetic -name "*.prog" | sort); do
  n=$(grep -c "^spec " "$f"); g=$(grep -c "^gadget " "$f")
  [ $((g-n)) -gt 0 ] && printf "%-44s gap=%s\n" "${f#FormalRV/Arithmetic/}" "$((g-n))"; done
```

Expected today: `cuccaro 6 · gidney 4 · modmult 1` = **11**.

⚠ `check_arith_progs` must be `lake env lean`, never `lake build` — a `.prog` edit does not
invalidate an olean, so `lake build` replays a stale green.
⚠ Never pipe it through `tail` and read `$?` — that is *tail's* exit code.

---

## 1. ✅ **FIXED 2026-08-24 (`cc29cbc7`) — AND IT WAS FOUR KEYS, NOT TWO.**

`maModAddConst` now reads `toffoli: 10 * (bits + 1)`, `t: 70 * (bits + 1)`, and its `clifford`/`ops`
are the **exact sum of its two components' own lines**.

⚠ **THE DIAGNOSIS BELOW UNDERCOUNTED THE DAMAGE.** It named `toffoli` and `t`; `clifford` and `ops`
were short by the same one adder — they read `(32 * (bits+1)) + 3` (= 4×8) and `(40 * (bits+1)) + 3`
(= 4×10). They were **also lossy**: `addCliff(n,c) = (8n - 6) + 2*popc(n,c)`, so five adders are not
`40 * (bits+1)` — they are that minus 30, plus the popcounts. The closed form could not be made
right merely by bumping 32→40, which is why the line is now written as the sum of the parts.

★ **CROSS-CHECKED AGAINST THE SIBLING, MECHANICALLY, NOT BY EYE.** Counting on the PARSED lines:
both rows carry **five** `addCliff`/`addOps`; `clifford` trailing constants are 3 vs 1 (−2); `ops`
trailing constants 3 vs 3 (same); `toffoli` `10*(bits+1)` vs `(10*(bits+1))+2` (+2). That is exactly
the invariant this file's own `ctrlCliff` comment asserts, so the two rows now agree.

⚠ **AND IT WAS VERIFIED THE WAY THIS TRAP DEMANDS.** A `.prog` edit does not invalidate the olean.
The artefacts were DELETED, rebuilt (`Built`, not `Replayed`, 3717 jobs, exit 0), and then the
parsed constant was `#eval`'d **out of the rebuilt olean** to confirm it really holds the new
numbers. The build's green alone does not show that. There is no resource/cost pin in
`CorpusArithModularAdder.lean`, so no proof obligation changed.

<details><summary>Original diagnosis, kept for the reasoning</summary>

### ⚠⚠⚠ A PROVED ROW'S TOFFOLI COUNT IS SHORT BY ONE ADDER

`maModAddConst` (`ModularAdder/gidney_modadd.prog`) claims

```
    resource { toffoli: 8 * (bits + 1), t: 56 * (bits + 1), … }
```

= **four** `gidAdder(bits+1)`. Its body reaches **five**:

```
  maModAddDirty   = maAddConst + maSubConst(->maAddConst) + maCopyFlag(0) + maCondAdd   = 3
  maFlagUncompute = maSubConst(->maAddConst) + CX + X + maAddConst                      = 2
```

So the true values are `toffoli: 10 * (bits + 1)` and `t: 70 * (bits + 1)`.

★ **THE SIBLING CONFIRMS IT.** `maCtrlModAddConst` has five `maCondAdd` calls and correctly claims
`10 * (bits + 1)`. The two rows disagree about the cost of the same number of adders.
★ The eight specs added this session (`maAddConst` … `maModMultInPlace`) carry the CORRECT
arithmetic via `addCliff`/`addOps`, so adding the two components now visibly contradicts the parent.

⚠ **IT WAS NOT EDITED, DELIBERATELY.** `maModAddConst` is a PROVED row: its `_binders`/`_assumes`/
`_ensures` are `rfl`-pinned in `Corpus/CorpusArithModularAdder.lean`. Changing a proved row's
numbers without rebuilding that module is how a green corpus acquires a silent hole. **The fix is
two numbers plus `lake build FormalRV.Arithmetic.Corpus.CorpusArithModularAdder`** — do it first,
while the count is fresh, and re-run the ledger acceptance test after.

</details>

⚠ **ONE CORRECTION TO THE REBUILD ADVICE ABOVE**: a plain `lake build` is NOT enough. Lake hashes
CONTENT, and a `.prog` is not a Lean dependency, so the module REPLAYS a stale green. Delete
`.lake/build/lib/lean/FormalRV/Arithmetic/Corpus/CorpusArithModularAdder.{olean,trace,ilean}` first,
confirm the log says `Built`, then `#eval` the parsed constant.

---

## 2. ~~THE REMAINING~~ — **0 now, was 11.** All struck through; kept for what each one taught.

✅ DONE this session: the four `ccModAdd*` rows (`f1861dc5`) and `ccBoundedReduce` (`34b3367b`).
Their rows below are struck through and carry what the route did not say. Re-run the counter, do
not trust this number.

★ **"THE SPEC WOULD BE FALSE" IS A REASON TO WRITE A DIFFERENT SPEC, NOT TO SKIP THE ROW.**
`ccBoundedReduce` was listed as blocked because writing `|0⟩_q[flag]` is false. It is — the legacy
layer proves the flag ends at `decide (M ≤ acc)` and proves it can never be cleaned. So the row
states THAT, and it closed in one pass. Check the remaining five for the same shape before
treating any of them as blocked: a gadget that leaves something dirty is specifiable the moment
you are willing to name the dirty value.

⚠ **THE LAST TWO CUCCARO/MODMULT ROWS ARE IN FLIGHT ELSEWHERE.** Another session has a scratch
tree `FormalRV/Arithmetic/_scratch_ctrl-and-mmstep/` — `ccCtrlModAddConst` and `mmStep` are
theirs. Do not duplicate them.

⚠ **THE COUNTER NOW PICKS UP `_scratch_*` DIRECTORIES.** Other sessions leave scratch `.prog`
copies under `FormalRV/Arithmetic/`, and the one-liner in §0 walks the whole tree — it reported
`gap=9` while the real gap was `7`. Filter with `| grep -v _scratch`.

### The original table, with the done row struck through

| gadget(s) | file | what it needs |
|---|---|---|
| ~~`ccBoundedReduce`~~ | `cuccaro` | ✅ **DONE 2026-08-24 (`34b3367b`)** — and "the flag is provably dirty" was the reason to STATE it, not to defer the row. `ensures` is `\|x % M⟩` on the band and `\|cmpGE(x, M)⟩_q[flag]`. The third leg only *looks* like an uncompute: it re-runs the comparator against the already-reduced `x % M < M`, XORs in `0`, and leaves the flag where leg 1 put it. Measured over `1 ≤ bits ≤ 8`: 65790 cases, 0 target and 0 flag mismatches; the flag ends at `1` in **21845** of them, so `\|0⟩` would have been false on a third of the domain. ⚠⚠ `x < 2*M` is what makes it *bounded* and the negative control is TOTAL — **21590 of 21590** failures above it, since one conditional subtract cannot clear two owed. The separation is the legacy's own disjunction `flag < base ∨ base + 2*bits + 1 ≤ flag`. |
| `ccCtrlModAddConst` | `cuccaro` | PROGS.md records the arithmetic as closed in `CorpusShor` §N.21 but the **plumbing** — the shared-state basis action a composition needs — as OWED in `QParam/TRANSPLANT.md`. Read the composition before writing the ket. ⚠ Every hypothesis is load-bearing: at `cst ≥ N` the flag SURVIVES and the circuit is wrong, not merely unproved. |
| `mmStep` | `modmult` | Same plumbing gap, one layer up (it delegates to `ccCtrlModAddConst`). ⚠ `modmult.prog` is **CUCCARO layout, stride-2** — reading a band against `3*k` would silently be about different wires. |
| ~~`ccModAddClean`, `ccModAddCleanGate`, `ccModAddDirty`, `ccModAddSkeleton`~~ | `cuccaro` | ✅ **DONE 2026-08-24 (`f1861dc5`)** — the route was right. skeleton `x+cst` / flag `cmpGE(x+cst,N)`; dirty `(x+cst)%N` / same flag; clean `(x+cst)%N` / flag `0`. ⚠⚠ **`2*N ≤ 2^bits` IS REQUIRED AND WAS NOT IN THE ROUTE**: the register is `bits` wide with no spare bit, so `x+cst` must not wrap before the comparison sees it — at `bits=2, N=3, x=cst=2` the sum wraps to `0`, no subtraction fires, and the row would claim `0` where `(2+2)%3 = 1`. Brute-forced against the component specs: 102615 cases clean **with** it, 202437/707259 failures **without**. ⚠ `ccModAddCleanGate` requires `0 < cst` deliberately — the state columns hold at `cst=0` too, but `resource` cannot (an unfired body costs nothing) and a conditional cost is unwritable here (`if` parses at the wrong precedence). |
| `gidForwardProp`, `gidForwardFull`, `gidPropRevPatched`, `gidForwardFullRevPatched` | `gidney` | ⚠ PROGS.md says a cascade's contract is the carry **CHAIN INVARIANT**, a statement about the whole adder. That is a reason it is hard, **not** a proof it is unstatable — the same was said of `ulGrayWalk`/`bqTree` and both turned out to be statable relative to their own formals (§4). State the mid-state: which carries are computed after a prefix of the sweep. |

---

</details>

---

## 3. ⚠⚠ FIVE READER LIMITS, EACH MEASURED WITH A CONTROL — DO NOT RE-DERIVE

1. **A CONDITIONAL WIRE MAP IS SINGLE-LEVEL.** `Parser.lean:737–747` splits on `" then "` / `" else "`
   with NO depth tracking, each demanding exactly two parts. `parseMapDef` (`:1356`) additionally
   splits the map line on `"="` and requires exactly one.
   *POSITIVE* `map band(n,a)(i) = if i < n then i else a + i - n` parses ·
   *NEGATIVE* a nested conditional is REFUSED. ⇒ `deinterleave`/`relocate` (5 branches each) are
   the two refused `Adder/` rows. ★ `max`/`min` nest freely — they desugar to `ifLt` through the
   depth-aware `asCall` path (`:757–763`).
2. **`arrays` IS MISSING FROM THE SPEC READER'S LOGICAL-LINE KEYWORDS** (`QParamParser.lean:941`
   lists define/params/amps/map/gadget/program/spec/use). An `arrays` line is absorbed into the line
   BEFORE it. Harmless after `params`; after a `use` it corrupts the include, and after a `define`
   block it is swallowed into the last define — the error then surfaces as
   `cannot parse atom: … arra`. **ORDER EVERY FILE `params`, `arrays`, `define`, `gadget`.**
3. **ONE `use` PER FILE whose target has header lines.** A second such `use` drops
   `params`/`arrays`/`map` where the reader expects a `gadget`. A transitive CHAIN resolves fine.
   ⚠ `windowed → unarylookup → cuccaro` and `measuredsqrt → phaseup → unarylookup → cuccaro` exist
   for this reason. **The `unarylookup → cuccaro` edge is a WORKAROUND, not a dependency**
   (`UnaryLookupDefinitions.lean` does not import Cuccaro) and is labelled as such in the file. If
   the limit is ever fixed, **delete that edge** rather than leave it reading as real.
4. **`uncompute` CANNOT NAME A SELF-RECURSIVE GADGET, AND THE ERROR MESSAGE IS FALSE.**
   `reverseClosureOk` (`Parser.lean:1851`) walks `callsOf` on a fuel of **32** (`:2618`); a
   self-call burns it and returns `false`, reported as *"contains an `Rz`, whose adjoint no `Rz`
   denotes"*. *CONTROL*: a self-recursive gadget with **no `Rz` and no `measure`** is refused as
   containing an `Rz`. ⇒ `bqLookupAdd` spells an explicit `bqTreeRev` mirror instead.
5. **`2^(2^(k+1))` DOES NOT PARSE in a `define`**, nor does `2^f(k)` — a power whose exponent is a
   call. Use a plain recursion (`subMul(0) = 4 · subMul(k+1) = subMul(k) * subMul(k)`).

---

## 4. THE FOUR MOVES THAT UNLOCKED THE 40 SPECS WRITTEN THIS SESSION — REUSE THEM

* ★★ **A RECURSIVE GADGET'S CONTRACT IS STATABLE RELATIVE TO ITS OWN FORMALS.** `ulGrayWalk`,
  `bqTree`, `bqTreeRev` were all recorded as "caller-relative, so no spec". **Wrong**: `parent`,
  `vPrefix`, `sel`, `v`, `base` are ORDINARY FORMALS and §4 of the grammar puts a gadget's formals
  in scope for its own `spec`. That is not a weaker claim; it is the claim.
* ★★ **A DIRTY ANCILLA BLOCK IS A NUMBER, SO IT FITS IN A KET.** `qromTree` has no uncompute, so
  `bqRead`'s honest postcondition is NOT `|0⟩_anc`. Reading the block LSB-first as ONE value gives
  `ancW`, a four-line recursive `define`. **Apply the same move to `ccBoundedReduce`.**
* ★★ **A MEASUREMENT'S CONTENT SPLITS ACROSS TWO SURFACE LINES.** `measBitUncompute` is
  `H q ; meas q { P ; X q }`: `outcomes` takes the randomness (`Pr[c[0] = 1] = 1/2`, **not** `= 1`),
  `ensures` takes the deterministic part (whichever branch fires, the bit ends `|0⟩`). I first
  recorded this as needing a language extension. It did not — it needed the right line.
* ★★ **AN AFFINE FAMILY IS NOT A WALL.** A `pos : Nat → Nat` argument is portable as
  `posBase + posStride * j`; that is what made `UnaryLookup`, `BabbushQROM` and `Phaseup` work, and
  it covers every consumer in this repo. It does NOT cover a non-affine family — `deinterleave` is
  the counterexample, and it is refused.

### ★★★ THE ONE LANGUAGE CHANGE THIS SESSION MADE — `⊗ v < e . ket`

Landed in `897a0a37`. `⊗` between writers is BINARY, so a register of a SYMBOLIC number of disjoint
segments (`orwRunwayAddK`: `k` adders at bases `sg*(2*gSep+3)`) was not expressible.

* **Soundness is pinned, not argued** — `QParamMeaning.lean` §5: `tensorIx_zero_is_id` (the empty
  product is the IDENTITY) and `tensorIx_two_is_binary` (`⊗ j < 2 . |1⟩_q[j]` **is**
  `|1⟩_q[0] ⊗ |1⟩_q[1]`, on the nose — the fold composes AND the binder substitutes).
* **Additive** — appended LAST to `Ket`; exactly three consumers, all extended (`Ket.denote`,
  `namesK`, the parser); parsing unambiguous by position; **all 16 files parse unchanged**.
* ⚠ It is a `ket` production, not a `writer` one: `Writer.denote` fixes its `Ctx` BEFORE the match
  so a writer arm cannot re-enter itself under a binding. There is **no binary `⊗` at ket level**.
* ⚠ **PROGS.md said these composites were unspecifiable "because `specTriple` cannot express a
  BOUND". That was the WRONG DIAGNOSIS** — the deviation bound is a claim about the RUNWAY, a
  higher-level statement; what the circuit does is the fold. **Check the diagnosis before believing
  a recorded refusal.**

---

## 5. ⚠ TWO FAITHFULNESS LIMITS THAT ARE STATED IN THE FILES, NOT GLOSSED

* **`MeasuredSqrtUnlookup/measuredsqrt.prog` calls `phPhaseupSkeleton`** — the Gate-level T-content
  TWIN — not `phaseup` itself. Costs and basis action are faithful; the diagonal phase
  `(-1)^(ctrl ∧ F(addr))` that makes the real uncompute coherence-preserving is the twin's, not the
  original's. ★ `CZ` **is** in the gate alphabet (§9.4), so the real phase walk is expressible —
  this is a job, not a wall.
* **`Windowed`'s chain is not machine-checked end to end.** `ulPrefixCascade`'s `andWord` claim was
  `#eval`'d against the real `Gate.applyNat (prefix_and_cascade 3)` and holds; the multi-iteration
  headline (`word ⊕= T[a]`) timed out three times — `Gate.applyNat` over an unrolled `2^w`-iteration
  lookup is too slow in the kernel. Those rows rest on the Lean theorem text
  (`Lookup.unary_lookup_iteration_correct`) plus composition. **If you want it checked, do it in
  `.recycle_design`-style Python at `w = 2`, not in the kernel.**

---

## 6. TRAPS PAID FOR — DO NOT RE-PAY

* ⚠⚠ **MSB-FIRST vs LSB-FIRST.** `nat_to_funbool n j i = (j / 2^(n-1-i)) % 2`
  (`PadActionDefinitions.lean:54`) puts the TOP bit on wire 0, and EVERY `.prog` band is LSB-first
  (§6) with no reversing band form. Any spec transcribing an `encodeDataZeroAnc`-shaped theorem
  must carry an explicit bit-reversal — `modexp.prog` writes `|revN(multBits, x)⟩`. Writing
  `|x⟩_q[0, multBits)` there would have been FALSE.
* ⚠⚠ **`resource` IS AN EXACT COUNT AFTER UNROLLING** (§7), so a branching body needs branching
  arithmetic — `adGidneyAt` uses `ge`/`isOne` indicators because `gidneyCircuit`'s three `match`
  arms have three different counts.
* ⚠⚠ **OTHER SESSIONS COMMIT ON TOP OF YOU, AND `git add -A` ON A SHARED DIRECTORY SWEEPS THEIR
  WORK.** It happened once this session (`7ba6a8ca` picked up another lane's files) and one of their
  commits picked up my staged `git mv`. **Add explicit paths.** `git log -3` before blaming yourself.
* ⚠ **`FormalRV/QParamSpecPPM/SpecParse.lean` IS UNTRACKED** — another lane's file. It has an
  exhaustive `namesK` match, so the `⊗` change required an arm there; it was added and verified
  (`lake env lean`, exit 0) but **left uncommitted** because the file is not mine to adopt.
* ⚠ **A RENAME BREAKS HARDCODED SCRIPT LISTS.** Moving `MeasAdder.prog` needed FOUR referrers
  updated, two of them hardcoded path lists (`scripts/lean_checks/CompileAllProgs.lean:41`,
  `scripts/probes/ProbeRecRegress.lean:27`). A glob would have needed none.

---

## 7. THE STANDARD

* **A `spec` is a CLAIM.** Read the Lean theorem first. A gadget with no spec is legal; a spec you
  cannot ground is not.
* **Read the parse, never the source text.** `#eval` the parsed block —
  `GPred` has no negation, so a `=` test is normalised into the BRANCH ORDER, silently.
* **Run the control.** Every real defect this session — the conditional-map limit, the `arrays`
  absorption, the false `uncompute` refusal, the `maModAddConst` undercount — came from running
  something or counting something, never from re-reading prose.
* ★ **A RECORDED REFUSAL IS A HYPOTHESIS.** Two of them were wrong this session (the runway
  composites, the "caller-relative" trees). Check the diagnosis before inheriting it.
