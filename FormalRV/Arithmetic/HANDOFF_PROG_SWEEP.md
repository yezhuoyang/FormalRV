# NEXT SESSION — FINISH THE `.prog` SWEEP, THEN BIND EVERY PROOF TO ITS PARSE

## THE GOAL, IN ORDER. DO NOT INVERT IT.

1. **EVERY subfolder under `FormalRV/Arithmetic/` carries a complete `.prog`** — QParam for the
   circuit, QParamSpec for the specification. 5 of 16 do today.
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
3. [`QParam/00_GRAMMAR.md`](../QParamSpec/QParam/00_GRAMMAR.md) — **read the surface syntax before
   writing a block.** I lost a cycle writing `measure(q, c)` when the syntax is `measure q ↦ c[slot]`.
4. `FormalRV/QParamSpec/QParam/ARITH_PORT_LEDGER.tsv` — regenerate, never hand-edit, never quote a
   remembered number: `python scripts/build_arith_ledger.py`.

---

## VERIFIED STATE (as of handoff — re-verify, do not trust)

`lake build FormalRV.QParamSpec` → exit 0. No `sorry`, no `axiom`, no `native_decide` in any row.

**Ledger: PORT 159 / RESOURCE-ONLY 16 / EXCLUDED-BY-RULE 26 / ALREADY-CARRIED 36**, of PORT 20
DEMOTED. ⚠ These moved this session because the **pin test was fixed** (below) — they are not
comparable to numbers in older handoffs.

**`.prog` files — 5 of 16 subfolders:**

    Cuccaro/cuccaro.prog                23 gadgets    (MOVED here from Adder/)
    RippleCarryAdder/gidney.prog        15            (MOVED here from Adder/)
    ModularAdder/gidney_modadd.prog     15 own
    ModMult/modmult.prog                 5 own
    ObliviousRunwayAdder/runway.prog     5 own        (NEW)
    Adder/transport.prog                 1 own        (NEW 2026-08-24 — 6 of 16; 1 of the folder's
                                                       3 PORT rows, the other 2 refused, see PROGS.md)

**Proof modules — all four now live under `FormalRV/Arithmetic/Corpus/`**
(`CorpusArith{Cuccaro,Gidney,ModularAdder,ModMult}.lean`). ⚠ File names and namespaces were kept
unchanged on purpose; only the path moved. `CorpusRail.lean` did **not** move — it is the
corpus-wide rail, shared with DJ/Grover/Shor.

---

## ⭐ STAGE 1 — FINISH THE `.prog` SWEEP. WORK DOWN THIS TABLE.

**Ranked by value/effort. `runway.prog` is the template for the common case.**

> ⚠⚠⚠ **THIS TABLE'S ORDER IS WRONG AND WAS CORRECTED 2026-08-24 — READ `PROGS.md` §`Adder/transport.prog`
> FIRST.** Three of its estimates were measured and did not hold: **#1 depends on #7**; `Adder/`'s
> rows are not all Cuccaro relabels and two of them are **refused by a parser limit** (a conditional
> wire map is single-level only); and the ledger says `ModAddReg/` has **zero** rows, so #10 is not
> a folder to sweep. The revised order is **#7 UnaryLookup → #1 Windowed**, then #3/#4 as written.

| # | folder | what it needs |
|---|---|---|
| 1 | `Windowed/` | ⚠⚠ **BLOCKED ON #7 — DO NOT START HERE.** "29 of 46 concrete" counts SIGNATURES; the ledger's own no-WALL count is **17**, and the `*Of` count of **17** is exact. More to the point every concrete row's BODY reaches `lookupReadAt` (`WindowedCircuit.lean:51`) `= unary_lookup_multi_iteration` — i.e. `UnaryLookup/`'s primitive. Port #7 first and `use` it. ★ It is **not** already transcribed: `unaryQROMSegCoh` (`40_Lookup`/`60_GE2021`) is the MEASUREMENT-based Gray QROM (`toffoli: 2^d - 1`, `meas: 2^d - 1`), whereas `unary_lookup_multi_iteration` is the explicit no-measurement `2^w`-iteration upper bound the Lean file's own docstring contrasts it with (`UnaryLookupDefinitions.lean:99–111`). Different circuits, so a new block is coverage, not a second rail — **say so in the file when you write it.** |
| 2 | `MeasuredAdder/` | ⚠⚠ **ALREADY TRANSCRIBED** in `QParamSpec/Corpus/MeasAdder/30_MeasAdder.prog`, and MORE completely than the raw `EGate.mz` defs (it has the `H` and the `when c[·]` correction blocks). **MOVE that file here**; do not write a second copy. ⚠ 4 of its blocks carry the known record-slot/data-band defect — do not move it silently. |
| 3 | `Adder/` | ✅ **PARTLY DONE 2026-08-24 — `Adder/transport.prog`, 1 of 3 rows.** ⚠ The claim "3 transport wrappers, each `relabelGate <map> (cuccaro_n_bit_adder_full n q)`" is **false for `gidneyCircuit`** (`Gidney.lean:541`): it is a 3-way `match` on `n` over the **Gidney** adder with `Gate.shiftBy`, so it needed no map — it is ported as `adGidneyAt` over the existing `gidAdder` at `@ shift(base)`. ⚠⚠ The other two ARE `@ map`s and are **REFUSED**: `deinterleave`/`relocate` are five-branch conditionals and **`Parser.lean:737–747` supports exactly one level** (positive + negative control in `PROGS.md`). Do not retry them without the depth-aware `splitOn` repair. |
| 4 | `ModExp/` | `our_modmult_family … i = Gate.toUCom (modMultInPlaceShor … (a^(2^i))%N (ainv^(2^i))%N …)`. One `use ../ModularAdder/gidney_modadd.prog` plus one gadget over `maModMultInPlace` at the squared constants. |
| 5 | `Phaseup/` | `phaseup = splitPhaseLookup = oneHotRead ; czPhaseLoLookup ; oneHotRead` (`Shor/SplitPhaseFixup.lean:658`). Read `oneHotRead` and `czPhaseLoLookup` first; `splitPhaseLookupSkeleton` (`:840`) is the `Gate`-level twin to transcribe against. |
| 6 | `BabbushQROM/` | `qromTree` is a clean `CCX` selection tree; `babbushLookupAdd = rd ; ccAdder ; reverse rd`. ⚠ `addr`/`word`/`anc` are `Nat → Nat` index maps — that is the `@ map` / `SExpr.idx` question (H5), **not** the tree. |
| 7 | `UnaryLookup/`, `PowerProductLookup/` | circuits look portable; the **spec** needs `SExpr.idx` (H5). A gadget with no `spec` is legal — ship the circuit, record the refusal. |
| 8 | `MeasuredSqrtUnlookup/` | measurement + phase together. Do after 2 and 5. |
| 9 | `ControlledModAdd/` | its one PORT row (`impl`, `Generic.lean:93`) is `fun c => I.gate …` — a projection out of an `(I : Impl)` record, i.e. a contract INTERFACE, not a circuit. **Probably `EXCLUDED-BY-RULE`, not a port** — same class as `Windowed`'s `*Of`. Decide and record. |
| 10 | `ModAddReg/` | ✅ **SURVEYED 2026-08-24 — it owes NOTHING.** The ledger has **zero** rows under `Arithmetic/ModAddReg/`: the folder is `Contracts.lean` + `Spec.lean` + `Gidney/`, i.e. contracts and specifications, with no circuit-valued def of its own. **Strike it from the sweep**; "16 subfolders" is the wrong denominator. |

### ⚠⚠ THE TWO RULES THIS SWEEP KEEPS HITTING — BOTH COST ME A CYCLE

1. **CHECK WHETHER IT IS ALREADY TRANSCRIBED BEFORE WRITING ONE.** Three folders had their `.prog`
   sitting in another directory (`Cuccaro/`, `RippleCarryAdder/`, `MeasuredAdder/`). A new file is a
   **second rail**, not coverage. Grep the gadget name across every `.prog` first:
   `grep -rn "gadget <name>" --include=*.prog .`
2. **A DEF'S TYPE IS NOT ITS BLOCKER — OPEN THE BODY.** I declared `ModExp/`/`Phaseup/` unportable
   for being `BaseUCom`-valued. **False**: `BaseUCom` is `Gate.toUCom` of a `Gate` — a compilation
   TARGET, not a rival IR. Likewise `relabelGate` is an `@ map`, not a wall. Retracted in PROGS.md.

---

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

    python scripts/check_orphan_docstring.py      # an orphaned /-- … -/ is a parse error
    PYTHONIOENCODING=utf-8 python scripts/check_gadget_body_scope.py
    PYTHONIOENCODING=utf-8 python scripts/check_arith_progs.py      # both readers, lake env lean
    PYTHONIOENCODING=utf-8 python scripts/check_prog_no_dup_gadget.py
    PYTHONIOENCODING=utf-8 python scripts/build_arith_ledger.py     # --check exits 1 on drift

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
  remaining are `qubitSwap` in `01_primer`/`50_Shor` and two siblings.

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
