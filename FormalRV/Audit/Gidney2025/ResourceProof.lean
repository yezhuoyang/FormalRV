/-
  FormalRV.Audit.Gidney2025.ResourceProof — ★★★★★ **GIDNEY 2025's `resource` COLUMN, GADGET BY
  GADGET.**  The first resource proof for this paper's `.prog`.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean — the file is not a Lean
  dependency, and `touch` does not help either (lake hashes content).  After editing
  `70_Gidney2025.prog`, change THIS file or the constants below silently keep the OLD parse.

  ✅ **2026-08-24 21:5x — UNBLOCKED, AND THE PREDICTION IN THIS HEADER HELD EXACTLY.**

  This file used to open with "CURRENTLY BLOCKED, AND NOT BY ANYTHING IN IT": it had been written
  against a working-tree `.prog` that `parseChecked` ACCEPTED, a concurrent session reverted that
  tree, and `70_Gidney2025.prog` went back to REFUSED (`gOnePrime`: two record origins both open at
  `c[cb]`).  Every constant below was unresolvable.  That header then claimed:

      "★ RESTORE THE `.prog` AND THIS FILE BUILDS AS IT STANDS — no edit to it is needed."

  **It does, and none was.**  `EXIT 0`, five welded columns, axioms `propext / Classical.choice /
  Quot.sound` only.  Kept here because the claim was falsifiable, was left in place to be tested,
  and passed — that is the standard a header note has to meet to be worth reading.

  ⚠⚠ **AND THE FIX WAS NOT A CIRCUIT CHANGE — IT WAS THE CHECKER.**  The refusal was
  `recWrites`/`firstUnwrittenRead`/`slotsInOrder` having no `.call` arm, so a record band written
  through a callee was invisible and the read that followed looked like a read-before-write.  The
  BAND ALGEBRA (`Parser.lean`, `d9d4ff5e`) gave all three a shared notion of what band a call
  writes.  `70_Gidney2025.prog` is now ACCEPTED at **53 gadgets / 25 specs** with **not one line of
  the artifact touched**.  ★ The lesson is worth more than the unblock: the shape this file was
  refused for — a record band written inside `when c[wrapflag]:` and read outside — was CORRECT ALL
  ALONG.  Records start at 0, so on the non-wrap branch the band is unwritten, every vent `when` is
  false, and the correction does not fire.  A conditionally-computed, unconditionally-read
  correction.  **Do not "fix" a circuit to satisfy a checker before asking which one is wrong.**

  ⚠ SEPARATELY, AND STILL OPEN: the vents are AIMED wrong — the mask and the band are read from
  different tables (`main.tex:1304-1313`; adjudicated CONFIRMED).  That is a real defect, it is
  PHASE-ONLY (`maskedPhaseFlips` emits only CZ; a value-level check cannot see it, measured
  0/3000), and it costs **zero Toffolis** to fix.  It does not affect any column below, and our
  `spec` blocks cannot currently see it at all — they are stated per basis with product-state
  writers, and `specTriple` is phase-blind.  Tracked, not folded in.

  ★ The five `*_resource_is_the_parse` and five `*_defines` pins were `#eval`'d off the parse
  (`scripts/ProbeGidneyResource.lean`), which is why they are `rfl`: they fail LOUDLY against any
  other version rather than quietly certify a stale circuit.

  ⚠ It is also OUTSIDE THE DEFAULT BUILD GRAPH — `FormalRV.lean` → `FormalRV.Audit` does not
  reach it — so being red here does not turn CI red.  That is convenient today and is the same
  blindness `ppm-spec-layer-is-outside-the-build-graph` records; add the import once the artifact
  is restored.

  ## ★★★ THE CANONICAL PATH, AND NOTHING ELSE

  Modelled on `FormalRV/Audit/CainXu2026/ResourceProof.lean`.  Every theorem is one of two shapes:

    `specCostOK <parsedReq> gDefs 64 <ctx> <cost>`            -- the parsed block holds of a cost
    `SpecCost env aenv <the ELABORATED CALL> <parsedReq> …`   -- …AND the circuit prices to it

  ⚠⚠ THE `∃` IN `SpecCost` IS LOAD-BEARING: `Circ.cost?` is `none` on any surviving `.call`, so a
  `∀`-shaped wrapper would be satisfied by a program that REFUSES TO PRICE.  §6d checks that on
  this file's own subject terms rather than asserting it.

  ## ⚠⚠ WHAT IS **NOT** HERE — said before anything else, because the number matters

  `70_Gidney2025.prog` carries **25** `resource` blocks.  **ALL 25 ARE WELDED as of
  2026-08-26**:
  `cxCascade`, `scatterBand`, `mxDescending`, `mzDescending`, `ventCorrectAt` (§6), `gGradientPrep`
  (§8), `gidneyCompare` (§10), `gidneyModAddBack` (§12), `gLoop2Step`, `gUnloop2Step` (§14),
  `gLoop2`, `gUnloop2` (§16), `gQftMeasure` (§17), `lookupPP` (§20), `gLoop1` (§21), `gLoop3Step`
  (§22), `gLoop3` (§23), `gLoop4Step` (§25 circuit half + §26 spec half), `tailAfterPrimes` (§27),
  `gLoop4` (§28), `gUnloop3Step` (§29), `gUnloop3` (§30), `gOnePrime` (§31),
  `gApproxModexp` (§32) and `gidney2025` (§33).

  ⚠ **THIS COUNT WAS STALE AT 13 UNTIL 2026-08-25 AND FIVE COLUMNS WERE ALREADY CLOSED.**  It is
  now COUNTED, not remembered: it is the number of `*_R_count_parsed_holds` theorems in this file,
  and `grep -c '^theorem .*_R_count_parsed_holds'` is how to re-check it.  A header that has to be
  remembered drifts; one that names its own query does not.  ⚠ THE ANCHOR `^theorem ` IS PART OF
  THE QUERY, not decoration: without it the pattern also matches this very sentence and every
  `#print axioms` line, and reports **19**.  A count query that counts its own prose is the same
  class of defect as the stale number it replaces — it was measured, not assumed.

  ★ **NONE IS OPEN.**  `gUnloop3` closed in §30, `gOnePrime` in §31, `gApproxModexp` in §32 and
  `gidney2025` — the whole-program block — in §33, all on 2026-08-26.

  ✅ **`gOnePrime` CLOSED (§31) — AND THE TEN `Ctx`-GENERAL RESTATEMENTS THE PREVIOUS HEADER
  PREDICTED WERE EXACTLY THE WORK.**  `toffL2`/`cliffL2`/`toffU2`/`cliffU2` (were at `gCtxD`),
  `toffL3`/`measL3`/`cliffL3` (were at `gCtxL3`) and `toffU3`/`measU3`/`cliffU3` (were at `gCtxU3`)
  are now stated at an arbitrary `Ctx` and arbitrary argument `SExpr`s, exactly as §27c did for
  `L1`; `pAt_app_value` splits the six-way `if` on `i % 6`.  The circuit half is a six-statement
  `⨾` spine at fuel **`f + 53`** — and that floor was COMPUTED from the parse, not guessed: the
  call peel puts the body at `F₀−1`, the right-nested spine puts the six statements at `F₀−2 … F₀−6`
  with the LAST TWO SHARING `F₀−6`, the six demands are `23/25/40/34/47/25`, so the six floors are
  `25/28/44/39/`**`53`**`/31` and the maximum is `gUnloop3`'s — NEITHER the first statement's NOR
  the last's.

  ⚠⚠ **AND ITS WITNESS STILL COULD NOT COME FROM THE PRE-FLIGHT — THAT HARNESS LIMIT IS REAL AND
  UNCHANGED.**  `--only gOnePrime` → `12000 tried / 12000 DISCARDED`, refused most often by
  `pAt(i)−1 < 2^cl` (7810×), `pAt(i) ≤ 2^ell` (2910×) and **`Pmod[i] = pAt(i)` (1280×)**.  The
  third is not a search-space problem: `ProbeSpecPreflight.arrFn` is `fun j => (7*j + 3 + 5*k) % 8`,
  so every array entry is in `[0,8)`, while `pAt(i)` is one of six five-digit primes.  So
  `gOnePrime_column_is_satisfiable` is welded at a HAND-BUILT point, and
  `scripts/ProbeG25OnePrimeAdmissible.py` is the checker that establishes it: **24 of 24 conjuncts
  TRUE**, both `∀`-conjuncts over their FULL `71192`-point range, at
  `i=0 D=17 cl=16 ell=16 w3=2 W3a=8 W3b=8 w1=2 W1=1 m=2 w4=2 W4=1 f=2`.  ★ `spec gOnePrime` has NO
  binder prefix — checked, not assumed.  ⚠ `D > cl` and `W3a > 2` ARE THE POINT: at `D = cl` the
  `gLoop2`/`gUnloop2` loops run zero trips and at `W3a = 2` the `gLoop3`/`gUnloop3` round loops are
  empty, so four of the six callees would be exercised by nothing while every conjunct still held.
  ⚠⚠ The checker was ADVERSARIALLY VERIFIED before its green was believed: `--controls` runs four
  perturbed transcriptions and all four go RED, and one of them (`pyLoop2 := identity`) is SILENT at
  a 4000-point window and fires only at `x0 = 65536 = 2^(W3a·w3)`.  **A control window shorter than
  the property's own modulus proves nothing.**

  ⚠⚠⚠ **AND CLOSING IT EXPOSED THE NEXT COLUMN'S REAL BLOCKER, WHICH IS NOT PLUMBING — IT IS THE
  LINE.**  See the `gApproxModexp` note below: that block's `requires` does not carry the prime
  preconditions its own callee demands.

  ⚠ **`gApproxModexp` — BLOCKED ONLY ON `gOnePrime`.**  Pre-flight AGREES (`2402 tried / 2400
  DISCARDED / 2 kept`, all five keys, both table settings; clifford `2042` vs `1455` zeroed).  Its
  body is `scatterBand ⨾ gPrimes(cb) ⨾ tailAfterPrimes(…)`, and `scatterBand` (§6) and
  `tailAfterPrimes` (§27) are welded — but `gPrimes` is `for 0 ≤ i < P: gOnePrime(…)`, so it is
  `cost_call_forRange_sum_bdd` over a cell that is not yet priced.  ★ A pre-flight `AGREES` is
  about the ARTIFACT and says nothing about the proof state; that is the same misreading the note
  below records.

  ⚠ **`gidney2025` — BLOCKED ON THE CHAIN, AND ITS PRE-FLIGHT IS ALSO UNPRICEABLE.**
  `--only gidney2025` → `12000 tried / 12000 DISCARDED`, refused most often by `cl ≤ D` (5860×),
  `W1*w1 < m + w1` (2414×) and `2 ≤ cl` (1750×).  ★ UNLIKE `gOnePrime`'s, **these are all
  SCALAR conjuncts and therefore pinnable in principle** — but the block also carries
  `cb = top + <a twelve-line expression in every other parameter>`, which random search will not
  hit and which a `--pin` can only satisfy if the value is computed by hand first.  Whichever way
  the point is found, the column cannot be welded before `gApproxModexp`, which cannot be welded
  before `gOnePrime`.  ⚠⚠ **DO NOT WELD IT AT A POINT THAT VIOLATES ITS OWN `requires`** — that is
  exactly what happened to CainXu's whole-program column, which read as CLOSED for hours and was
  refuted at the first admissible point.  `0 DISCARDED` from the pre-flight is the machine-checked
  form of admissibility; an open column with this note is better than a green hollow one.

  ⚠⚠ **AND THE HANDOFF'S ORDERING OF THOSE FOUR WAS WRONG — MEASURED, NOT GUESSED.**  It said
  `gApproxModexp` "needs no pins and is not started, take it FIRST".  It cannot be taken first:
  `gApproxModexp` calls `gPrimes`, `gPrimes` loops over `gOnePrime`, and `gOnePrime` calls all six
  of `gLoop1`/`gLoop2`/`gLoop3`/`gLoop4`/`gUnloop3`/`gUnloop2`.  Its pre-flight AGREES because its
  SPEC and its CIRCUIT agree — which says nothing whatever about whether the pieces are PROVED.
  It is second-to-LAST in dependency order.  `tailAfterPrimes` (§27) was the genuinely independent
  one of that pair, and it is closed.  ★ A pre-flight verdict is about the ARTIFACT, never about
  the proof state; reading it as a readiness signal is the mistake.

  ⚠⚠⚠ **§7's TABLE OF WHAT THE REST ARE BLOCKED ON IS STALE IN EVERY ROW AND HAS BEEN RETRACTED
  TWICE.**  Read §16's and §17's headers before believing any of it: its "blocker C" (a missing
  `Σ` rule) **never existed** — `QParamEval.evalF_sum_nat` and `QParamCompose.evalF_app_sum_nat`
  predate this file and are exactly it — and its "nested `min` loop" for `gQftMeasure` was not a
  rule either, because `Circ.costN?` charges a `cif` by its body.  Blockers A and B were already
  shut in §7's own text.  ★ **The lesson is the one §7 records about itself: a blocker list
  grouped by SYMPTOM survives the arrival of its own fix, because nobody re-reads it.**

  ★ THE ONE LIVE, MEASURED BLOCKER IS §19's, and it is not a missing rule either: `ctxOf` has no
  ARRAY channel, so `cxTable`'s `Tanf[·]` reads `0` on the spec side exactly as `aenv = []` makes
  it read `0` on the circuit side — a `lookupPP` column proved at a `ctxOf` context would be TRUE
  and would test NOTHING.  §19 measures the 12 Cliffords that agreement hides.

  ✅ **AND THAT BLOCKER IS NOW SHUT, BY CARRYING THE TABLE ON `Ctx.arrs` INSTEAD OF FIXING `ctxOf`**
  — `gCtxPP` (§20h), `gCtxL3S` (§22d) and `gCtxL4S` (§26e) each override `arrs`, and the five
  columns it gated (`lookupPP`, `gLoop1`, `gLoop3Step`, `gLoop3`, `gLoop4Step`) are welded above.
  ⚠⚠ `gCtxL4S` is the first with **TWO** channels: `cliffLk` reads `Tanf`, `czVent` reads `Tbar`,
  and `Ctx.lookupArr` returns `fun _ => 0` for a missing one — so a one-table context would have
  made the column TRUE and BLIND.  §26f exercises both on purpose, and the two deficits are
  DIFFERENT numbers (`−120` for `Tbar`, `−48` for `Tanf`).

  ★ 22 welded columns that are true beat 25 that are asserted.

  ## ⚠⚠ AND `specCostOK` CONSTRAINS FIVE KEYS OF THE NINE

  `toffoli`/`t`/`clifford`/`rot`/`meas` are checked; `depth`/`width`/`ops`/`qubits` read as `True`
  (`speccostok-checks-five-of-ten-reskeys`).  Gidney's blocks are ragged — `cxCascade` writes six
  keys, `scatterBand` nine, `mxDescending`/`mzDescending`/`ventCorrectAt` seven — so the `rcases`
  chains below differ in LENGTH per gadget.  **This file does NOT prove the depth, width, ops or
  qubit columns of any gadget.**

  ## ⚠⚠ THE NUMERIC CONTROLS LIVE IN `ResourceWitness.lean`, AND THE SPLIT IS A MEASUREMENT

  `gOnePrime_witness_cost`, `gOnePrime_declared_band_is_meas_minus_persistent_fixups`,
  `gOnePrime_column_is_not_table_blind`, `gApproxModexp_witness_cost` and
  `gApproxModexp_sum_is_not_a_product` were HERE and the build FAILED —
  `(kernel) excessive memory consumption detected` at three of them.  `lakefile.toml`'s
  `moreLeanArgs = ["-M", "8000"]` is a PER-PROCESS cap added after two Lean OOM crashes on this
  machine, and a 15 000-line module that also kernel-evaluates six `Finset.sum` ledgers at
  `W3a = W3b = 8` over two primes does not fit under it.  ★ They are anti-vacuity controls and
  NOTHING in this file depends on them; every `*_column_is_satisfiable` still builds here.

  No `sorry`, no `axiom`, no `native_decide`.

  ## ★★★ 2026-08-26 — **THIS FILE IS NOW A THIN RE-EXPORT.**

  The 17,101 lines below were one module until 2026-08-26 — the largest in `FormalRV/Audit/`, and
  the one whose own header (above) already records that it did not fit under the 8 GB per-process
  cap when its numeric controls were inside it.  They are now ten files under
  `FormalRV/Audit/Gidney2025/Resource/`, chained in the order the proofs depend on each other:

    Bindings.lean   §1-§4    the program and spec halves from the file, the context, the parse
                             pins, the cost witnesses.  ⚠ THE `.prog` REBUILD MARKER LIVES THERE
                             NOW — that is the file to touch after editing `70_Gidney2025.prog`.
    Leaves.lean     §5-§7    the five leaf columns welded, both negative controls, and §7's
                             (superseded) blocked-column table.
    Gradient.lean   §8-§11   `gGradientPrep`; §9, the blocking defect AS A THEOREM; the adder-chain
                             ledger; §11's dated re-measurement of what §7 listed.
    Adders.lean     §12-§16  the popcount pair, `gidneyModAddBack`, `gLoop2Step`/`gUnloop2Step`,
                             §15's measured rail hole, `gLoop2`/`gUnloop2`.
    Qft.lean        §17-§21  `gQftMeasure`, `lookupPP` and its blocker, `gLoop1`.
    Loop3.lean      §22-§26  `gLoop3Step`, `gLoop3`, the vent ledger and the vent SPEC ledger.
    Tail.lean       §27-§30  `tailAfterPrimes`, `gLoop4`, `gUnloop3Step`, `gUnloop3`.
    OnePrime.lean   §31      `gOnePrime`, the twenty-third column.
    Approx.lean     §32      `gPrimes` / `gApproxModexp`, the twenty-fourth.
    Program.lean    §33      `gidney2025`, the whole-program column — whose subject is NOT a
                             `Circ.call`.

  ★ THE THREE SIBLING MODULES ARE UNCHANGED AND STILL SEPARATE, for the measured reasons their own
  headers give: `ResourceWitness.lean` and `ResourceWitnessApprox{,Sum}.lean` hold the numeric
  anti-vacuity controls (kernel and interpreter both ran out of memory with them inline), and
  `ResourceWitnessAdmissible.lean` holds the admissibility theorem.

  ⚠ NOTHING MOVED NAMESPACE.  Every declaration is still
  `FormalRV.Audit.Gidney2025.ResourceProof.*`, and importing THIS module still brings all
  twenty-five columns into scope, so `FormalRV/Audit.lean`, the three `ResourceWitness*` modules
  and every `scripts/ProbeG25*` are unaffected.

  ⚠ THE `private` KEYWORD WAS DROPPED FROM 36 HELPER LEMMAS, AND NOTHING ELSE CHANGED.
  Seventeen of them are spent across what are now module boundaries — `qft_*` by §33,
  `l2_*`/`u2_*`/`l3Total_*` by §31, `evalF_sum_fin` by §30/§31/§32/§33 — and a `private` cannot
  cross one.  THE SPLIT IS WHAT MADE THOSE CROSSINGS VISIBLE.

  ⚠ THE ANTI-VACUITY WITNESSES AND NEGATIVE CONTROLS WERE **NOT** GATHERED INTO A `Controls.lean`.
  They stay beside the column each one guards.  `specCostOK` is not conditioned on `requires`, so a
  column can be simultaneously true and vacuous; the only place a reader can check that it is not
  is next to the statement.

  ⚠ THE COUNT DID NOT MOVE: twenty-five `*_R_count_parsed_holds` before the split, twenty-five
  after.
-/

import FormalRV.Audit.Gidney2025.Resource.Bindings
import FormalRV.Audit.Gidney2025.Resource.Leaves
import FormalRV.Audit.Gidney2025.Resource.Gradient
import FormalRV.Audit.Gidney2025.Resource.Adders
import FormalRV.Audit.Gidney2025.Resource.Qft
import FormalRV.Audit.Gidney2025.Resource.Loop3
import FormalRV.Audit.Gidney2025.Resource.Tail
import FormalRV.Audit.Gidney2025.Resource.OnePrime
import FormalRV.Audit.Gidney2025.Resource.Approx
import FormalRV.Audit.Gidney2025.Resource.Program
