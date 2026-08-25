# CLOSE THE LAST FIVE ROWS OF THE 69-BLOCK CORPUS

You are continuing formal verification of the **QParam** (circuits) / **QParamSpec** (specs) corpus
at `c:\Users\yezhu\Documents\FormalRV`.

## THE GOAL

The design corpus is **64 of 69 proved**. Close the remaining **five**:

| row | file | what it actually needs |
|---|---|---|
| `gadgetPaper` | `01_primer.prog` | **the `none`-arm flip, and nothing else** — the proof is DONE |
| `lookup` | `40_Lookup.prog` | the flip + circuit work |
| `unaryQROMSegCoh` | `40_Lookup.prog` | the flip + circuit work |
| `unaryQROMCoh` | `40_Lookup.prog` | the flip + the `2^d−1`-fold record-band driver |
| `shor` | `50_Shor.prog` | Goal 2 only — **real mathematics, see §5** |

⚠ **THE LEDGER'S DENOMINATOR IS NO LONGER 69.** Another session added three PAPER lanes
(`80_CainXu2026` 33 blocks, `70_Gidney2025` 25, `60_GE2021` 19), so
`python scripts/survey_basis_rows.py` now reports **`69 of 146`**. Those 77 extra blocks are NOT
your task unless the owner says so. Your five are the ones listed above.

## §0 FIRST FIVE MINUTES — DO THESE BEFORE ANYTHING ELSE

1. **`git log -5`** — other sessions commit on top of you constantly (107 commits landed during the
   previous session). Never blame your own change before checking.
2. `python scripts/survey_basis_rows.py` — read the COUNTS, and read the "claimed by NO block"
   column too (see §1's false-green warning).
3. `lake build FormalRV.QParamSpec.Corpus.Rail` — confirm you start green.
   ⚠ `FormalRV/QParam/Ex5_CallCapture.lean` is **committed-broken by another session** (41 errors)
   and has been for the whole previous session. It imports only `FormalRV.QParam.Elab`, so it
   cannot be caused by corpus work. A tree-wide `lake build` will fail because of it. Do not chase it.
4. Read these memories in full — they are the compressed cost of the previous session:
   `correcting-the-none-arm-weakens-the-sequence-rule` ← **the critical one, read first**
   `four-remaining-rows-are-false-on-the-none-arm`, `measadder-is-a-program-block-so-its-row-is-unstatable`,
   `groverprogram-blocker-is-reassociation-not-a-missing-proof`, `a-tally-is-not-a-text-and-a-selftest-can-test-a-fiction`

## §1 ⚠ HOW THE LEDGER LIES, AND HOW I MADE IT LIE

`survey_basis_rows.py` decides a row is proved by matching the NAME STEM `<block>_correct`. It does
**not** check that the theorem's conclusion is a `specTriple`. I proved `gadgetPaper` against the
CORRECTED arm (`specTripleStabilises`) and named it `gadgetPaper_correct`; the ledger counted the
row as closed when it was not. Renamed to `gadgetPaper_stab_correct` in `c8f7ddb1`.
⇒ **when you close a row, verify the theorem's CONCLUSION is `specTriple <Req> …`, not just that
the survey number moved.**

## §2 ★★★ THE ONE THING THAT UNBLOCKS FOUR OF THE FIVE — THE `none`-ARM FLIP

`specTriple` dispatches on `Assertion.asWriter ensures`:
* `some w` → band stabilisation (`satisfiesWriter`) — **sound, has drivers, 57 rows use it**
* `none` → full `dim`-wide DENSITY EQUALITY — **KNOWN-WRONG**, and `QParamMeaning.lean`'s own
  `specTripleTooStrong` docstring has carried "DO NOT BUILD ON IT" for months while pointing at a
  `specTripleStabilises` that did not exist.

It does now: **`FormalRV/QParamSpec/Corpus/Primer/StabArm.lean`** (committed, builds clean, 100
`#print axioms` lines, all `[propext, Classical.choice, Quot.sound]`) contains
`resetAt`/`resetChain`/`forgetRest` (the partial trace re-prepared at |0⟩, built from `Com.meas` —
no partial-trace theory enters the tree), `satisfiesKetStab`, `specTripleStabilises`, the bridge,
both Rail drivers re-derived, and `gadgetPaper_stab_correct` **at generic `n, d, a, cb, dim`**.

**`gadgetPaper` closes the instant the arm flips, and cannot close any other way** —
`gp_strict_arm_is_false` PROVES the current arm is false of its channel at every `n` on every
non-zero input, and a `Writer` cannot express a superposition so the sound arm is unreachable by
construction. No `.prog` edit reaches it.

### ⚠⚠⚠ THE FLIP IS NOT FREE — READ `correcting-the-none-arm-weakens-the-sequence-rule` FIRST

Two things a census of *callers* will not find, both discovered the hard way:

1. **`QParamCompose.lean:919 SpecTriple.seq` becomes UNPROVABLE as written.** Not a `simp` problem
   (that was my wrong first diagnosis): the middle assertion now pins its state only up to the wires
   it NAMES, so `h1` itself weakens and no congruence recovers it. At a `C₂` that reads a forgotten
   wire the old rule is **false**. It gains a blindness hypothesis (`seqBlind`), with `seqFull`
   recovering the old rule when `restWires = []`. **This is a real semantic cost — get the owner's
   agreement before landing it.**
2. **`FormalRV/PPM/Proofs/TransportDriver.lean:59 tripleBody` is a SECOND HAND-WRITTEN COPY** of
   `specTriple`'s body, pinned by `:73 specTriple_eq := rfl`. Flipping without changing it takes down
   the entire `.prog → .qppm` transport lane. ⇒ **grep for `:= rfl` twins before changing any def.**

### THE VERIFIED EDIT ORDER (dry runs exist and compile — 23 declarations, all kernel-clean)

Scratchpad: `agentARM_qparammeaning_insert.lean`, `agentARM_dryrun_none_arm_flip.lean`,
`agentARM_rfl_pins_check.lean` (previous session's scratch dir; regenerate if pruned).

1. `QParamMeaning.lean` — insert `σx_conjTranspose`/`uc_eval_X_eq`/`Xw_conjTranspose`/
   `proj_conjTranspose` + `resetAt`…`satisfiesKetStab_eq_full` + `satisfiesKetStab_of_eq`
   (needs NO new import), then change the `| none =>` line to
   `satisfiesKetStab de fuel c dim post.ket (c_eval C ρin)`.
   ⚠ Insert **before** the docstring, never between a `/-- … -/` and its `def`, and trim the block's
   tail — both ends orphan a docstring and orphaned docstrings are PARSE ERRORS. I hit both.
   ⚠ It must live in `QParamMeaning.lean`, not StabArm: after the flip there is no old `specTriple`
   to bridge from, so Rail must be repaired IN PLACE and Rail imports QParamMeaning.
2. `Rail.lean` — `specTriple_of_conjugation` (~:2725) and `_of_phase_eigen` (~:2688): one
   `refine satisfiesKetStab_of_eq` line each. `_of_state_map`, `_of_phase_eigen_com`, `_of_hband`
   need NOTHING (verified, not assumed).
3. `TransportDriver.lean:59` — same one-line arm change in `tripleBody`; `:73`'s `rfl` then holds and
   `tripleBody_transport` carries verbatim.
4. `QParamCompose.lean:919` — `seq` → `seqBlind` + `seqFull`; `:986 seqWriter` restates verbatim.
   `CompilerCorrect.lean:219/:354` were re-verified and survive.
5. Then delete the now-redundant `specTripleStabilises` from StabArm, rename
   `gadgetPaper_stab_correct` → `gadgetPaper_correct`, and confirm the survey moves 64 → 65.

## §3 THE LOOKUP LANE (3 rows)

`FormalRV/QParamSpec/Corpus/Lookup/Proof.lean` was created last session and binds everything
(`lkGadgets`, `lkProgC`, `lkDefs`, `lkLookupReq`, `lkCohReq`, `lkSegReq`).
⚠ `lkProgC_pin`: the `.prog` TEXT writes `cb` as `0` but the PARSE carries `ctlW + 1` — the reader
injects the unit's `q:` width into the record-base argument. **Read `cb` off the pin, never off the
source line.**

Two of the three had FALSE specs, repaired in `da4f6f63` (record-band defects — see §4):
`lookup` gained `∧ ctlW + 2^d ≤ dim`; `unaryQROMSegCoh` gained `∧ ctlW < cb`.
After the flip they need CIRCUIT work. The highest-value single artefact is the **list-level driver**
— the `2^d − 1`-fold analogue of `satisfiesKetStab_of_two_branches`, provable from
`forgetRest_blind_mem` + `forgetRest_add` by induction on the record band. A previous agent built a
version of it: `scratchpad/lookuplist_agentLIST_deliverable.lean` (compiles, axiom-clean) — start there.
`unaryQROMCoh` has NO known false point; at a separated witness its named-band marginal matches to
3.4e-16 while the full-dim equality is off by 2.5e-01.

## §4 ⚠⚠ THE RECURRING DEFECT CLASS: SPECS THAT DO NOT SAY WHERE THEIR RECORD BAND IS

**Six found in one session.** Whenever you touch a measuring block, CHECK THE RECORD BAND FIRST:
* `groverProgram` `requires` missing `rec+n+n ≤ dim` — row FALSE without it (fixed)
* `shor` `ensures` ran to `dim`, **swallowing** the record band `[rec+m, rec+2m)` (fixed)
* `lookup` dropped the `cb` both callees carry; record wire could equal `dim` ⇒ zero channel (fixed)
* `unaryQROMSegCoh` bounded records only from above; `cb=0` collided with `addrBase` (fixed)
* the four `measuring-specs-omit-their-wire-separation-precondition` blocks (older)
* ⚠ **`shor`'s `requires` is UNSATISFIABLE as parsed** — `sh_pre_is_unsatisfiable` PROVES it. `∀ r < N`
  distributes over a `requires` containing `Order(a,r,N)` whose first conjunct is `0 < r`, so `pre`
  says "for EVERY r < N, 0 < r", false at `r = 0` ⇒ `specSat shShorReq` is VACUOUSLY TRUE.
  **NOT FIXED — this is a binder-scope language question, owner's call.** State the row as
  `specTriple` (which does not consume `pre`), which is what `shor_row_one_goal` does.

The owner's standing instruction: **if a spec or program is buggy, fix it** — but ship a COMPILED
counterexample first, the way `lkLookup_record_wire_is_dim` and `gp_strict_arm_is_false` do.

## §5 `shor` — ONE GOAL LEFT, AND IT IS REAL MATHEMATICS

`scratchpad/shorclose_agentSHOR_deliverable.lean` + `shorloop_agentLOOP_deliverable.lean` (both
compile, axiom-clean) supply: the missing `prog_def shProgC` (the lane has `prog_env` but no
`prog_def` — `shor` is the LAST program block missing one), the obligation `rfl`, bands 1 and 3 of 3,
a reusable release calculus over `shGadgets`, `kf_of_straightLine`, and **Goal 1 CLOSED**
(`shorLoopClean`). `shor_row_one_goal` derives the row from exactly ONE hypothesis:

```
ShorWorkClean dim m bits R C :=
  ∀ q, m + bits ≤ q → q < m + 4*bits + 3 →
    ZeroAt dim q (c_eval C (pureOf dim (Ex1.bandAssign m bits R)))
```

⚠ **Band 2 is UNCOMPUTED, not untouched.** `cAddModN`'s flag ends holding
`cmpGE(u,N) ⊕ d·cmpGE(u,cst) ⊕ d`, which cancels ONLY when the accumulator is `< N`. So a per-wire
`∀ρ` claim is **FALSE** there. It needs the modular-exponentiation `< N` invariant carried across the
whole `nparH` superposition — `modMulMCP_channel` is `pureOf → pureOf` only and nothing composes it
over a superposition. Existing pieces: `modmult_MCP_gate_apply_encode`, `modMulMCP_correct`,
`mcpEnc_at`/`mcpEnc_off`. Missing: linearity of the loop's channel over `Σ_x`, plus induction on `j`
carrying `u_j = a^(x mod 2^(j+1)) mod N < N`. **This will not fall out of an agent round.**

## §6 METHOD — WHAT ACTUALLY WORKED LAST SESSION

* **NUMERICALLY TEST A SPEC BEFORE PROVING IT.** Every construction built after a numerical test
  compiled first try; every one reasoned into without testing failed. If a spec is FALSE, saying so
  with numbers is worth more than a proof.
* **`#eval` THE ARM BEFORE FILING A ROW UNDER A BLOCKER.** `(Req.ensures.bind Assertion.asWriter).isSome`.
  I filed three MeasAdder rows under the `none`-arm hole; all three were on the sound writer arm and
  closed the same day. `asWriter` returns `none` iff the ket is a **Σ-SUM**, not because a block measures.
* **GREP THE LANE FOR `*_lower_G` BEFORE transporting a shipped lemma.** `groverProgram` looked
  blocked on a seq re-association; the corpus lane already had every lowering it needed.
* **A "STRUCTURAL BLOCKER" IN A DOCSTRING IS A HYPOTHESIS.** Three were refuted by testing them
  (`qftInv`, `groverStep`/`groverIterate`, the MeasAdder §17 paragraph). Two of those docstrings were
  retracted in place.
* **VERIFY AGAINST THE BUILT OLEAN**, not a scratch run — `lean_verify`/scratch files report stale
  `sorryAx`. And `sorry` is a WARNING, not an error: grep the SOURCE for `sorry`/`native_decide`/
  `axiom `, and the OUTPUT for `sorryAx`.
* **`lake build … | tail` REPORTS TAIL'S EXIT CODE.** A trailing `grep` does the same — I nearly
  reported a red tree as green because `$?` came from the last pipe stage.
* Ultracode/workflows: fan out READ-ONLY agents that must return COMPILING Lean plus their
  `#print axioms` lines; land and re-verify their work yourself before believing it.

## §7 WHAT LANDED LAST SESSION (all committed, verified against built oleans)

`groverProgram`, `qftInv`, `gidneyMeasReverse`, `gidneyAddMeasured`, `measAdder` — 59 → 64.
Plus: the Lookup lane binder (3 rows went from unstatable to statable), `gadgetPaper` bound (every
corpus row is now statable — the survey's "CANNOT BE STATED" reached 0), `specTripleStabilises` +
bridge + `gadgetPaper` proved at generic `n`, `shor` Goal 1, four `.prog` spec repairs, two false
blocker paragraphs retracted, and one false green of my own removed.
