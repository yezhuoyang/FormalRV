# CLOSING THE THREE PAPER LANES — AND MAKING THEM COMPOSE TO SHOR

You are continuing formal verification of the **QParam** (circuits) / **QParamSpec** (specs) corpus
at `c:\Users\yezhu\Documents\FormalRV`.

Your task: **close the remaining specs for the three paper lanes (CainXu2026, Gidney2025,
GidneyEkerå2021), and make the closed specs COMPOSE into the semantic correctness of Shor's
algorithm as each paper states it.** Use the unique consolidated proof path — do not build a
second semantics.

---

## ⚡ MEASURED STATE (2026-08-28, `python scripts/survey_basis_rows.py`)

```
CORPUS TOTAL  : 117 of 146 blocks proved
  basis rows    : 70 of 70 proved, 0 OPEN
  phase/sum/meas: 47 of 75 proved, 28 OPEN
```

**All 28 open rows are in the three paper lanes.** The design corpus (MeasAdder, DJ, Grover,
Lookup, primer, Shor, Pauli) is complete.

| lane | blocks | proved | OPEN |
|---|---|---|---|
| `80_CainXu2026.prog` | 33 | 32 | **1** — `cainxu2026` (the top-level program) |
| `70_Gidney2025.prog` | 25 | 5 | **19** |
| `60_GE2021.prog` | 19 | 11 | **8** |

Three blocks are deliberately **excluded** from the count and must stay excluded unless the
ARTIFACT changes — do not "close" them:

- `ventCorrectAt`, `gidneyCompare` — a top-level scalar in `ensures` on a **non-unitary** gadget.
  `specTriple` compares density matrices, so a modulus-one scalar cancels; the only driver that
  could see it (`specTriple_of_phase_eigen`) needs `comUnitary`, which is `none` once a gadget
  reaches `measure`/`when`. Closing these would be green and **content-free in exactly the
  coordinate the block is about**.
- `gQftMeasure` — declares no `ensures`, so `specTriple` reads it as `False`. Unstatable, not open.
  Adding an `ensures` is a decision about the artifact.

---

## ⚠⚠⚠ READ THIS BEFORE PLANNING — CLOSING ALL 28 ROWS DOES **NOT** PROVE SHOR

This is the single most important fact in this document, and it is measured, not remembered.

**All three papers put their actual claim in the `outcomes` column, not in `ensures`.** Their
top-level blocks look like this (verbatim shape, all three):

```
  assumes   {{ |0⟩_q[0, dim) }}
  ensures   {{ |0⟩_q[expWire, …) ⊗ |0⟩_q[addrZone, …) ⊗ |0⟩_q[accBase, …) … }}
  outcomes  Pr[ ehGoodPair(ehM, ehL, ehD, …) ] ≥ …
```

The `ensures` says **only that the ancillas come back clean**. The factoring content — the
Ekerå–Håstad good-pair probability — is entirely in `outcomes`. `50_Shor.prog`'s own `shor` block
has the same shape (`outcomes Pr[ rFound(c[0,m), m, r, a, N) ] ≥ (4·exp(-2))/(π²·(ilog2 N)⁴)`).

**And `specTriple` does not read `outcomes`.** The survey says so directly:

```
!! 8 PROVED block(s) carry an `outcomes` line their row does not cover.
   … 70_Gidney2025 mzDescending · 60_GE2021 gExpAllMeasure · 60_GE2021 readout
   … 80_CainXu2026 cxExpMeasure · 50_Shor shor · 50_Shor measurePhase · …
```

A checker **exists** — `Meaning.specOutcomes` (`QParamMeaning.lean:1050`) — and is proved for
exactly two blocks corpus-wide: `10_DJ.prog` (`DJParsed.lean`, `Corpus/DJ/Proof.lean`) and
`20_Grover.prog` (`GroverParsed.lean:562`). **No paper lane proves any `outcomes` line, and neither
does `shor`.**

So: **28 more `specTriple` rows would give end-to-end ancilla-cleanliness for the three papers and
nothing about factoring.** Plan accordingly, and do not let a "146 of 146" headline imply otherwise.

---

## ⚠⚠ THE SECOND GAP — THE SEMANTIC LANE HAS NO LOOP RULE AND NO CALL RULE

Composition machinery, measured in `FormalRV/QParamSpec/QParamCompose.lean` (1190 lines):

| form | RESOURCE lane (`SpecCost`) | SEMANTIC lane (`specTriple`) |
|---|---|---|
| sequence | `SpecCost.seq`, `.seqAdd` | `SpecTriple.seqBlind`, `.seqFull`, `.seqWriter` (§S) |
| loop | `SpecCost.unrollAsc`, `.unrollAscSum` | **MISSING** |
| call | (via the above) | **MISSING** |
| consequence | `SpecCost.conseq` | **MISSING** |
| frame | — | `frame_of_commuting_replacement`, `foldl_useq_preserves` (§F) |

The resource lane has the full rule set; that is why the resource column is 77/77. The semantic
lane has **sequence and frame only**.

**This is exactly what blocks Gidney2025's 19 rows.** Its open rows come in `Step`/`Loop` pairs,
and each `Loop` is literally one `for` over one call:

```
gadget gLoop2[q: dlogBase + 3*(D+2), c: cb + (D-cl)*(D+cl-2)](D, cl, modulus, dlogBase, cb):
  for 0 ≤ u < D - cl:
    gLoop2Step(D-1-u, cl, modulus, dlogBase, cb + u*(2*D-2-u)) @ id()
```

Eight such pairs (`gLoop1`…`gLoop4`, `gUnloop2`/`gUnloop3`, plus their `*Step` bodies). The `*Step`
rows are ordinary gadget proofs; every `*Loop` row needs **one loop rule** applied to a **cited
callee**. Build the rule once and roughly a dozen rows follow.

⚠ Note the `@ id()`: these are identity-map calls, the same shape `inlineCalls_call_idM` already
covers at the PPM layer. A call under a NON-identity `@ map` takes the `.embed` arm and is not
covered anywhere — check before promising a row that uses one.

---

## 🚫 THE STANDING RULE THAT CONSTRAINS HOW YOU MAY CLOSE THEM

The owner's rule, stated twice in his own words:

> *"there has to be gadget calling. And the way to solve this is to prove the spec of that gadget
> first, and directly use the spec of that gadget when it is being called"* … *"There is definitely
> no need to completely destroy the syntactic structure (Such as inlining, Loop unrolling) to prove
> the specs."*

**A proof may not destroy the program's syntactic structure.** No inlining, no loop unrolling, no
index literalisation. A caller discharges its spec by **citing the callee's proved spec**.

This is not only style — it is feasibility. `70_Gidney2025` has 50 gadgets and 44 loops; an
inlining proof is exponential in that where a citing proof is linear.

⚠ **`FormalRV.QParam.elabAt` is `Circ.instantiate`, which literalises every wire index — it is
structure-destroying by construction.** The closed basis rows route through it and that was
acceptable at their size. A loop/call rule must NOT: state it over `Circ`/`BaseCom` structure
(`Com.useq`, the `foldl` the loop lowers to), the way `SpecTriple.seqBlind` already does.

---

## ✅ THE CONSOLIDATED PROOF PATH — USE IT, DO NOT FORK IT

```
  .prog TEXT  (the only source of truth; Lean PARSES it, never renders it)
      │  qparmspec_defs / qparmspec_def / prog_env
      ▼
  SpecBlock  +  DefEnv                    ← the obligation IS the parse
      │
      │  elabAt genv aenv fuel env circ → Circ → .toBaseCom → BaseCom dim
      ▼
  c_eval C : DensityMat dim → DensityMat dim
      │
      ├── STATE     specTriple    b de fuel c dim C      (binders · assumes · ensures)
      ├── BORN      specOutcomes  b de fuel c dim ρ      (outcomes)   ← the unproved column
      └── RESOURCE  SpecCost      …                       (resource)   ← 77/77
```

`scripts/check_one_semantics.py` is the gate that keeps this single (band projector, `|±⟩`
projector, Born read-off `bandReadsProb`, `SProp'.holds`, `Band.wires`). **It currently PASSES.**
Run it after any change that adds a definition. One known ordered migration remains: two live spec
interpreters (`SProp.holdsIn` legacy, `SProp'.holds` new) — re-point each lane's `_W` to
`SpecBlock.pre`, then delete. Not a gate failure.

### The three congruences — how two artifacts state ONE obligation

Two paper lanes that ship the same gadget must not prove it twice. Three ways they can differ, all
now closed at the `specTriple` level:

| differs in | theorem | file |
|---|---|---|
| the **context** | `specTriple_congr` | `QParamSpec/QParamCtxCongr.lean` |
| the **`DefEnv`** | `specTriple_defEnv_congr` | `QParamSpec/DefEnvCongr.lean` §7 |
| a **parameter name** | `specTriple_rename` | `QParamSpec/RenameCongr.lean` §6 |

All three plug into the same three places (`underBinders`, `satisfiesWriter`, `satisfiesKetStab`).
Built this session; 23 `#print axioms`, all `[propext, Classical.choice, Quot.sound]`.

⚠ Both new files were **orphans on creation** — the lakefile has no glob, so a module nothing
imports is never compiled by a full build. Both are registered in `FormalRV/QParamSpec.lean` now.
**Check this for every new file you add.**

⚠ `requires` is deliberately absent from all three congruences: `specTriple` reads `binders`,
`assumes`, `ensures` only. `requires` is `SpecBlock.pre`, a separate obligation.

---

## 📍 THE OTHER SHOR LANE — REAL, LARGE, AND **NOT CONNECTED**

`FormalRV/Shor/` (124 entries) and `FormalRV/Shor/CFS/` (137 entries) contain a genuine end-to-end
result: `FormalRV/Shor/CFS/Capstone.lean:cfs_correctness_capstone` proves arithmetic correctness,
the dlog link, the success bound and Ekerå–Håstad factor recovery, with
`cfs_capstone_under_rns_modulus` making Gidney's Assumption 1 load-bearing. `FormalRV/Shor/
EkeraHastad/` holds the recovery/shot-count combinatorics.

**But that capstone is about a Lean-level `Gate` circuit (`residueFold`), not about a `.prog` row.**
The corpus rows are about `elabAt`-lowered `BaseCom`s. `rFound` — the predicate `50_Shor.prog`'s
`outcomes` names — has **no Lean consumer outside the parser and `QParamMeaning`**.

Some bridging already exists in `FormalRV/Audit/CainXu2026/` (`EndToEndQPE.lean`,
`GidneyMeasuredCapstone.lean` import `Shor.MeasuredQPE`, `Shor.MeasuredBabbushWindowedShorCapstone`,
…). **Read those first** — they are the nearest thing to the arrow you need, and rebuilding it
elsewhere would be the fork this repo's consolidation gate exists to prevent.

---

## 🎯 SUGGESTED ORDER (highest leverage first)

1. **`SpecTriple.unrollAsc` — the semantic loop rule.** Mirror `SpecCost.unrollAsc`'s statement and
   `SpecTriple.seqBlind`'s proof discipline (binders via `underBinders_mp1/mp2`; the loop lowers to
   a `foldl` of `Com.useq`, and `foldl_useq_preserves` in §F is the frame half). Unblocks ~12 of
   Gidney2025's 19.
   ⚠ A loop rule's cell hypothesis must be **bounded** and must not write the same env twice — both
   traps are already recorded and both bit previous sessions.
2. **The call rule — caller cites callee.** `@ id()` only, to start; say so in the statement.
3. **The `*Step` bodies** of Gidney2025, which are ordinary gadget rows once 1–2 exist.
4. **`specOutcomes` for the three top-level blocks.** This is the step that makes "the specs lead
   to Shor's semantic correctness" TRUE rather than an ancilla-hygiene claim. Template:
   `Corpus/DJ/Proof.lean:447` (`dj_outcomes`), which deliberately proves it as a SEPARATE theorem
   rather than widening `specTriple` — read the note at `Corpus/DJ/Proof.lean:403` for why.
5. **Bridge corpus → `Shor/CFS`/`Shor/EkeraHastad`**, so `Pr[ehGoodPair …]` in the artifact is the
   same object the capstone bounds. Start from the existing CainXu2026 bridges.
6. **Finish the GE2021 `unaryQROMSegCoh` transport** (owner-approved path, machinery now complete;
   see below).

---

## 🔧 THE ONE ROW THAT IS MID-FLIGHT — `unaryQROMSegCoh` (GE2021)

Owner chose "Strengthen, then transport". Both halves of the strengthening are committed:

- `60_GE2021.prog`'s `unaryQROMSegCoh` now carries the full coherent-read `ensures`
  (`|y⟩ → |xorLow(W, y, u·T[tOff + base + k])⟩` over the address superposition) plus the `xorLow`
  define. Before this, **no `ensures` anywhere in that file named the table `T` at all** — nothing
  in GE2021 promised the lookup read anything.
- `Semantic/SegCohShared.lean` pins that GE2021 and Lookup emit the **byte-identical circuit** at
  `d = 1` and `d = 2` (`rfl`), with a non-constant table so the pin is not vacuous.
- Both congruences the transport needs now exist (table above).

**Still owed** (and `SegCohShared.lean`'s header now says exactly this — it is current, trust it):
the INSTANTIATION. Exhibit the `Renamed "ctrl" "ctlW"` and `DefAgreeOn` witnesses for these two
artifacts (the reachable define set is `{xorLow, bit}`, on which the two tables agree), and match
the circuits at **generic `d`** — §1 pins concrete arguments only, because `elabAt` literalises
call arguments and the two spellings `addrBase+(d-1)` vs `addrBase + d - 1` are different `GExpr`
ASTs that agree only once the arguments are concrete.

Then transport through `Corpus/Lookup/SegCohNonConst.segChan_run_gen`, which is `DefEnv`-free and
`SpecBlock`-free — **the recursion, the measurement and the `when` are all already proved there and
none of them has to be redone.** Do not route through `lkSegReq`.

⚠ The gadget parameter cannot be renamed in the artifact to dodge this:
`Resource/Loops.lean:unaryQROMSegCoh_defines` pins its `params` and `body` verbatim.

---

## 🪤 TRAPS THAT HAVE ACTUALLY COST TIME HERE

Read `MEMORY.md` — these are the ones most likely to bite on THIS task.

- **The ledger counts text, not builds.** `survey_basis_rows.py` reads `.prog` text and greps Lean.
  It is triage, not a checker.
- **An unreachable `.lean` is never compiled.** No glob in the lakefile. A full-repo build returning
  exit 0 proves nothing about a file nothing imports.
- **`lake build … | tail` reports *tail's* exit code.** Redirect to a file and check `$?`.
- **A `.prog` edit does not rebuild the module that parses it.** Touch the Lean file or clean.
- **An under-fuelled `elabAt` prices a plausible WRONG number** — and one fuel short can leave the
  loop variable FREE, silently lowering `CX(q,q)` (which clears) instead of a copy. No error, no
  `sorry`. `#eval` an inverse pair before trusting a lowering.
- **A band overlap makes an `ensures` UNSATISFIABLE, not merely unprovable** — a separation clause
  one wire short zeroes the projector. Four CainXu blocks had it. Check every row hypothesis against
  the block's own `requires`.
- **A green row can hide a false spec.** Eleven measuring blocks were false as written.
- **Other sessions commit into this worktree.** `git log -3` before blaming your own change.
- **Bash heredocs have mangled Lean payloads twice** in this session (quotes, backticks, non-ASCII).
  Write the payload with the Write tool and splice it with a python **script file** —
  `scratchpad/splice_rc.py` is the reusable one.
- **When you build both a producer and its checker, adversarially verify the CHECKER first.**

## Constraints, verbatim

- Use the canonical proof path; the fixed, unique semantics for QParam and for quantum circuits.
  Don't build a new wheel unless really necessary.
- Reuse existing proofs; keep lemmas well organised and easy to find.
- Don't squeeze many things into one file; follow good SE habits.
- The specs themselves may be buggy — **repair is authorised**, and has been exercised twice
  (two `requires` repairs in `80_CainXu2026.prog`, one strengthening in `60_GE2021.prog`).
  A repair must be justified with a counterexample, not an intuition.
- Every new theorem: `#print axioms` clean (`propext`, `Classical.choice`, `Quot.sound`), no
  `sorry`, no `native_decide`, and an anti-vacuity control that FAILS if the hypothesis is dropped.
