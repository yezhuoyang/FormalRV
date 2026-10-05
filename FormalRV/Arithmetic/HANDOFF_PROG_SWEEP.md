# NEXT SESSION — FINISH THE `.prog` SWEEP, THEN BIND EVERY PROOF TO ITS PARSE

## THE GOAL, IN ORDER. DO NOT INVERT IT.

1. ✅ **EVERY subfolder under `FormalRV/Arithmetic/` carries a `.prog`** — **16 of 16 as of
   2026-08-24**, all parsing through both readers. ⚠ The *circuit* column is what is complete; the
   QParamSpec column is NOT — most new blocks carry no `spec`, deliberately (see Stage 1 below).
2. **THEN** every proof under `FormalRV/Arithmetic/Corpus/` is bound to that `.prog`: the obligation
   IS the parse, discharged on the canonical path
   `Circ → elabAt → toBaseCom → c_eval`, via `CorpusRail`.
3. **NO CHEATING.** A theorem standing beside a block, about a hand-written `Gate`, is not a row.
   A hand-written `Circ` is legal **only** if pinned by `rfl` to the parse.

---

## READ FIRST, IN THIS ORDER

1. [`PROGS.md`](PROGS.md) — the human index. Layouts, gadget→Lean tables, what is proved, what is
   blocked and **why**, several refuted lemma shapes with counterexamples, and the folder-by-folder
   sweep table you will work down.
2. Your memory: `MEMORY.md`, especially `arith-port-proofs-live-under-arithmetic`,
   `ascending-family-meta-rule-replaces-ten-inductions`, `elabat-fuel-must-be-a-numeral`,
   `arith-port-ledger-exists-237-partitioned`, `corpus-gates-are-not-term-equal-to-arithmetic-legacy`,
   `arith-port-list-contains-duplicate-circuits`.
3. [`QParam/GRAMMAR.md`](../QParamSpec/QParam/GRAMMAR.md) — **read the surface syntax before
   writing a block.** I lost a cycle writing `measure(q, c)` when the syntax is `measure q ↦ c[slot]`.
4. `FormalRV/QParamSpec/QParam/ARITH_PORT_LEDGER.tsv` — regenerate, never hand-edit, never quote a
   remembered number: `python scripts/generators/build_arith_ledger.py`.

---

## VERIFIED STATE (as of handoff — re-verify, do not trust)

`lake build FormalRV.QParamSpec` → exit 0. No `sorry`, no `axiom`, no `native_decide` in any row.

**Ledger: PORT 159 / RESOURCE-ONLY 16 / EXCLUDED-BY-RULE 26 / ALREADY-CARRIED 36**, of PORT 20
DEMOTED. ⚠ These moved this session because the **pin test was fixed** (below) — they are not
comparable to numbers in older handoffs.

**`.prog` files — ✅ 16 of 16 subfolders** (the per-folder table is in `PROGS.md`; regenerate the
counts with `check_arith_progs`, never quote a remembered number):

    Cuccaro/cuccaro.prog  ·  RippleCarryAdder/gidney.prog  ·  ModularAdder/gidney_modadd.prog
    ModMult/modmult.prog  ·  ObliviousRunwayAdder/runway.prog
    NEW 2026-08-24: Adder/transport.prog · UnaryLookup/unarylookup.prog · BabbushQROM/babbushqrom.prog
                    Windowed/windowed.prog · ModExp/modexp.prog · Phaseup/phaseup.prog
                    ControlledModAdd/ctrlmodadd.prog · ModAddReg/modaddreg.prog
                    MeasuredSqrtUnlookup/measuredsqrt.prog · PowerProductLookup/powerproduct.prog
    MOVED 2026-08-24: MeasuredAdder/MeasAdder.prog  (from QParamSpec/Corpus/MeasAdder/)

**Proof modules — all four now live under `FormalRV/Arithmetic/Corpus/`**
(`CorpusArith{Cuccaro,Gidney,ModularAdder,ModMult}.lean`). ⚠ File names and namespaces were kept
unchanged on purpose; only the path moved. `CorpusRail.lean` did **not** move — it is the
corpus-wide rail, shared with DJ/Grover/Shor.

---

## ✅ STAGE 1 IS DONE — 16 OF 16 SUBFOLDERS CARRY A `.prog` (2026-08-24)

`check_arith_progs` → **16/16 ok**, through `lake env lean`. `check_gadget_body_scope` ok ·
`check_prog_no_dup_gadget` rc=0 (3 cross-file, 0 in-scope) · `check_orphan_docstring` 0 ·
**LEDGER UNMOVED** (PORT 159 / RESOURCE-ONLY 16 / EXCLUDED-BY-RULE 26 / ALREADY-CARRIED 36).

⚠⚠ **"COMPLETE" MEANS EVERY FOLDER HAS A CHECKED TRANSCRIPTION OF WHAT THE LANGUAGE CAN EXPRESS.**
It does NOT mean every ledger row is transcribed, and it does not mean anything is PROVED. The
named refusals and the three reader limits behind them are in
[`PROGS.md`](PROGS.md) §`THE .prog SWEEP IS COMPLETE` — **read that before re-attempting any of
them**, because each one has a control pair and re-deriving it costs a cycle.

**The order in the old table was wrong in three ways and all three were measured:** `Windowed/` (#1)
is BUILT ON `UnaryLookup/` (#7) — `lookupReadAt` IS `unary_lookup_multi_iteration`; `Adder/`'s rows
are not all Cuccaro relabels; and `ModAddReg/` (#10) has ZERO ledger rows, so it was never a folder
to sweep. The corrected order is what was executed.

### WHAT STAGE 2 SHOULD KNOW BEFORE IT STARTS

* ★ **THE AFFINE-FAMILY DEVICE.** A `pos : Nat → Nat` argument is not a wall when the family is
  affine — carry it as `posBase + posStride * j`. That is what made `UnaryLookup`, `BabbushQROM`
  and `Phaseup` portable, and it covers every consumer in this repo. It does NOT cover a
  non-affine family (`deinterleave` is the counterexample, and is refused).
* ★ **`oneHotRead` IS `grayWalk`** and `Windowed`'s `lookupReadAt` IS `unary_lookup_multi_iteration`.
  Two folders that looked like new lookup rails were the SAME rail. **Grep the callee before
  writing a block** — this is the "already transcribed" rule paying out twice more.
* ⚠ **A `use` CHAIN IS LOAD-BEARING NOW.** `windowed → unarylookup → cuccaro` and
  `measuredsqrt → phaseup → unarylookup → cuccaro`. The `unarylookup → cuccaro` edge is a READER
  WORKAROUND, not a dependency, and is labelled in the file. If the one-`use` limit is ever fixed,
  **delete that edge** rather than leaving it to read as real.
* ⚠ **NOTHING HERE CARRIES A `spec` YET** except what already did. Every new block is a CIRCUIT
  transcription. Per the standing rule, a `spec` is a CLAIM and none was written that could not be
  verified this session. Stage 2's first job on a new folder is the `spec`, not the proof.

## ⭐ STAGE 2 — BIND EVERY PROOF TO ITS PARSE

Only after a folder has its `.prog`. For each gadget, in this order:

1. **CIRCUIT** — `(elabAt genv [] F env (Circ.call "g" [args] MapExpr.idM)).toBaseCom [] dim venv 0
   = some (gateCom dim <G>)`. The left side is the **parse**; a hand-written `Gate` there is a
   different theorem.
2. **SEMANTICS** — free, via `CorpusRail` §12 `c_eval_gateCom`. It never appears in the proof.
3. **ASSUMES/ENSURES** — `*_binders`/`_assumes`/`_ensures` are `rfl` against the `qparmspec_def`
   constant, so editing a band in the `.prog` turns the build **red** rather than quietly proving
   something else.
4. **ANTI-VACUITY** — a `*_row_is_satisfiable` that discharges the side conditions **and** the
   circuit hypothesis together, with the circuit supplied by the corpus's own lowering.

### THE TOOLS THAT DID NOT EXIST BEFORE THIS SESSION — USE THEM, DO NOT REBUILD THEM

* **`Elab.lean` §7b `elab_ge_of_ground`** — fuel monotonicity, **holds PAST A CALL** (calls,
  recursive gadget envs, placements, reversed calls). Consumer forms `elab_lower_ge`,
  `elab_add_of_ground`, **`elab_ge_of_groundAfter`**.
  ★ §7b′ **`groundAfter`** is a certificate that never evaluates an index, a loop bound or a
  predicate, so it discharges **by `rfl` at SYMBOLIC parameters** where `isGround` cannot.
  ⚠ Sound, not complete: it is blind to `substE`, so a LEAF whose params ARE its wire indices is
  ground far earlier than it certifies (`mmQubitSwap`: ground at fuel 1, certified at 6). For a leaf,
  prove `isGround` directly via `isGround_unrollAsc`.
  ⚠ **Three refuted shapes are theorems in §7b″** — do not try to "rescue" them.
* **`CorpusRail` §12b‴ `ascGate_of_recursion`** (axiom-free) — *a legacy `| 0 => I | k+1 => seq (aux k)
  (cell k)` recursion IS `ascGate cell`*. **Never hand-write that induction again**; it existed ten
  times before it existed once. ⚠ It leaves the LEGACY side **FOLDED** at `k+1`, so a tidy written
  for the old peeled goal fails — state the `show` with the legacy side unfolded, or
  `cases hb : <bool> <;> simp [legacyDef, cellDef, hb]`.
* ★ **THE DESCENDING SIBLING IS THE OBVIOUS NEXT META-RULE.** Six inductions remain, all a different
  shape: the `applyNat` action folds (`ascGate_prop_applyNat`, `applyNat_ascGate_swapFold`,
  `maModMultConstG_applyNat_aux`) and the `downGate` family (`cuccaro_maj_chain_inv_eq_downGate`,
  `applyNat_downGate_seed`, `downGate_propRev_applyNat`). ⚠ `Elab.lean` §5 proves the descending
  shape has **no seed-independent peel**, so its meta-rule must generalise the accumulator.

### ⚠⚠⚠ TERM PIN vs ACTION BRIDGE — KNOW WHICH ONE YOU CAN HAVE

`ccCompareConstG` **re-associates** relative to the legacy `sqir_style_compareConst_candidate` (same
five factors, different nesting). Refuted by `decide` at a NONZERO-constant witness. It propagates
`ccCompareConstG → ccCtrlModAddConstG → mmStepG → mmConstGateG → mmInPlaceG`, so **those rows can
only bridge at `applyNat`** — a `gateCom` equality does not exist. Where the cell IS the legacy
primitive (e.g. `qubit_swap`), you get a real TERM pin. **The difference is not effort; it is whether
the corpus re-associated anything on the way down.**
⚠ Pick a witness whose branch constants are NONZERO — my first collapsed both sides to `Gate.I`.

---

## HARD RULES (unchanged)

* **The obligation must BE the parse.** A hand-written `Circ` is legal only if pinned by `rfl`.
* **Never add spec syntax.** Fix a defective spec, or record a refusal with FILE:LINE.
* **One canonical proof path.** New capabilities go in `CorpusRail.lean` as a new numbered section —
  and **grep the rail first**.
* **Never re-derive the adder.** `Arithmetic/` is the SOURCE a row quotes.
* **Delete by consumer count, never by docstring.** Word-boundary-exact greps, excluding
  `.claude/worktrees/`.
* **Ship an `_is_satisfiable` witness with any new hypothesis stack** — and check it is not vacuous.
* ⚠ **A `spec` is a CLAIM.** It must satisfy §8.9 (`ensures` constrains every wire the body touches).
  A gadget with **no** `spec` is legal and is the honest form when the contract belongs to its
  parent. **Do not write a spec you cannot verify this session.**

---

## TRAPS THAT COST ME TIME — ALL MEASURED

**Writing a `.prog`**
* **Probe the parse, never guess the `show`.** `#eval toString (repr ((GadgetEnv.find g "name").get!).body)`
  in a scratch that does its own `prog_env` — this reads the CURRENT `.prog` with no rebuild.
* `for 0 ≤ k < n:` ascending; a DESCENDING loop's lower bound must be the literal `0`.
* `measure q ↦ c[slot]`, **not** `measure(q, c)` — the latter parses as a gadget call and is refused.
* `if` is parsed at the wrong precedence — write `max` as monus. `GPred` has only `testBit`,
  `isZero`, `nonzero`: a `not` is normalised into the **branch ORDER**. **Read the parse.**
* A `.prog` edit does **not** invalidate the olean that parses it — touch the owning `.lean`.

**Proving**
* **`rw`'s closing step runs at REDUCIBLE transparency and will not unfold a plain `def`.** Hit three
  times in one day (`target_idx`, `modMultInPlace`, `ascGate`). *If a `rw` leaves a goal that looks
  definitionally true, it is almost always a plain `def` on one side* — add `rfl`, or write the
  unfolded spelling in the `show`.
* LEAF lowering needs a NUMERAL fuel; COMPOSITE takes `F + k`. An `n`-statement body parses
  RIGHT-nested: `sᵢ` at `G-1-i`, last two sharing. §7b removes the need to DUPLICATE a chain per
  fuel, not the numeral pin itself.
* `elab_call_idM` is ~20× cheaper than a big `show`; after it the body is still under `Circ.substE`,
  so `elab_ite` cannot fire until a `show` performs the substitution.
* The standard cell ending is `exact congrArg some (by simp only [Nat.zero_add]; rfl)`. Bare `rfl`
  fails; bare `simp only [Nat.zero_add]` makes no progress. **Use the idiom.**

---

## HYGIENE — RUN BEFORE COMMITTING

    python scripts/checks/check_orphan_docstring.py      # an orphaned /-- … -/ is a parse error
    PYTHONIOENCODING=utf-8 python scripts/checks/check_gadget_body_scope.py
    PYTHONIOENCODING=utf-8 python scripts/checks/check_arith_progs.py      # both readers, lake env lean
    PYTHONIOENCODING=utf-8 python scripts/checks/check_prog_no_dup_gadget.py
    PYTHONIOENCODING=utf-8 python scripts/generators/build_arith_ledger.py     # --check exits 1 on drift

⚠ `lake build … | tail` reports **tail's** exit code — log `$?` separately. A trailing `grep -c
"error:"` makes a green build look failed. `PYTHONIOENCODING=utf-8` is required or the scripts die
on a `ℕ` in their own output.

★ **THE ACCEPTANCE TEST FOR ANY MOVE OR PROOF-ONLY REFACTOR: THE LEDGER MUST NOT MOVE.**

    git show HEAD:…/ARITH_PORT_LEDGER.tsv | awk -F'\t' '{print $1"\t"$4}' | sort > old
    awk -F'\t' '{print $1"\t"$4}' …/ARITH_PORT_LEDGER.tsv | sort                  > new
    diff old new          # MUST be empty

The evidence column drifts on any edit (line numbers, and paths after a move) — that is noise.
**A relocation or a proof-only collapse that shifts a coverage number has broken something.**

⚠⚠ **A PROOF MODULE PLACED UNDER `Arithmetic/` BUT OUTSIDE `Corpus/` BECOMES A PHANTOM PORT ROW** —
the ledger's def walk would scan its corpus gates as legacy defs owing a port. `Arithmetic/Corpus/`
is excluded from the def walk and included in the pin walk. **Put new proof modules there.**

---

## OTHER SESSIONS EDIT THIS TREE

`git log -3` before blaming your own change; `git diff` a shared file before `git add`. Commit early
to defend your work.

✅ **BOTH "live defects" THE PREVIOUS HANDOFF LEFT UNTOUCHED ARE NOW CLEAR — RE-MEASURED 2026-08-24,
NOT ASSUMED.** Another session committed `43509d23` (the `KProg`→`QECProg` rename) on top of the
handoff, and the tree moved under it:

* `check_orphan_docstring.py` → **2414 files scanned, 0 findings, rc=0.** The
  `QParamSpecPPM/Targets.lean:106` orphan is gone.
* `check_prog_no_dup_gadget.py` → **3 cross-file duplicates, rc=0**, against the recorded baseline of
  21 (the handoff reported 35). ⚠ It still prints *"Not a pass"* — the target is 0, and the 3
  remaining are `qubitSwap` in `primer`/`Shor` and two siblings.

⚠ **THIS IS THE STANDING RULE PAYING OUT, AND IT CUTS BOTH WAYS:** a handoff's RED is as perishable
as its GREEN. Re-run the gates; do not inherit either verdict.

---

## FINALLY — WHAT I GOT WRONG, SO YOU DO NOT INHERIT IT

Every one of these is corrected in place with the evidence, not quietly patched:

* **"Fuel monotonicity does not exist on the rail."** It did — `elab_saturates`. My grep used
  `elab_mono`/`fuel_mono`/`elabAt_stable`. **A negative search is only as good as the names you guess.**
* **"`elab_saturates` cannot extend past a `call`."** An artefact of inducting on the TERM, not a real
  limit. Induct on the **FUEL** and the call arm goes through. §7b.
* **"`BaseUCom` is a different IR."** It is `Gate.toUCom` of a `Gate`. **A def's type is not its blocker.**
* **"The consumers are in `GidneySubtractFixup/Correctness.lean`."** 31 files; `loadConst` anchors a
  certificate family in the Gidney-2025 signed column. **Count before you cut.**
* **"maModAddConst goes through `CorpusRail` §11b."** That name does not occur in the file at all.
  The bridge is the file-local `maRegister_basisOf`. **A doc table is not evidence.**
* **My first fix to the ledger's pin test reintroduced the very bug it fixed** — `'=' in statement`
  credits every line ending in `:=`, **because `:=` contains `=`** — and so credited a REFUTATION.
  **A negative control on the real corpus caught it; reading the code did not.**

★ When two guesses fail, stop guessing. `lean_multi_attempt` tests 4–6 endings in one call.
★ And run the controls. Every real defect I found this session — in my own work and in the
instrument — came from a control, not from reading.
