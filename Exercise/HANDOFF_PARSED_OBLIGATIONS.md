# HANDOFF — PROVE THE SPEC THAT IS **PARSED**, NOT ONE WRITTEN IN LEAN

> Paste the block under **§0 THE PROMPT** as the next session's first message.
> Everything after it is the evidence for the claims that prompt makes.
> Last measured: 2026-08-21 (third session). `lake build Exercise` → **8671 jobs, 0 errors,
> 0 `sorry`**; both gates PASS.
>
> **⚠ §6e's BLOCKER IS FIXED — `.prog` `define`s NOW REACH LEAN** (`qparmspec_defs`, and the legacy
> reader now skips the column with a loud call-site refusal). §6e is kept because the failure mode
> was silent and recurs.
> **⚠⚠ AND THE FIX EXPOSED §6g, WHICH IS SHARPER: a RECURSIVE `define` is FUEL-BOUNDED**, so a
> `∀ n` claim written in one is FALSE past the fuel — quietly, by bottoming out at `0`. Read §6g
> before writing any obligation over a `define`.

---

## §0 THE PROMPT

```
Read FormalRV/QParamSpec/HANDOFF_PARSED_OBLIGATIONS.md in full before touching anything.

GOAL: prove the specs and programs PARSED FROM `.prog` files.

THE LAW — four rules, not negotiable:

 L1  NO SPEC OR PROGRAM MAY BE DEFINED IN LEAN.  Every proof obligation must BE a parse of a
     `.prog` file.  A hand-written `def shor_A : Prop := …` is not an obligation, it is a
     lookalike, and proving it proves nothing about the shipped program.
     ⚠ BEFORE proving anything, run `python scripts/checks/check_specs_parsed.py` and confirm the column
     you are about to work on reads PARSED, not `LEAN <file> := <name>`.

 L2  ONE CANONICAL PROOF PATH.  Correctness is
       Circ --elabAt--> Circ(ground) --toBaseCom--> BaseCom --c_eval--> DensityMat
     Resource is `costN?` / `costSymN` / `Layering.opSupports`.  Two concerns, one rail each.
     If a path cannot express what you need, EXTEND it.  Forking is forbidden.

 L3  ONE SEMANTICS.  `SProp'.holds` is the only SProp'→Prop function; `specTriple`,
     `specOutcomes`, `specCostOK`, `SpecBlock.pre` are the only four meaning functions.
     `scripts/checks/check_one_semantics.py` is the gate; keep it green.

 L4  NO NEW SPEC SYNTAX WITHOUT THE OWNER'S APPROVAL.  You MAY fix a `.prog` file that is wrong —
     most are right.  You MAY NOT add a grammar form to make a proof go through.

ORDER OF WORK (each lane, in this order):
  1. port the missing surface lines into `Exercise/programs/<lane>.prog` from the design corpus
     `QParamSpec/*.prog` — VERBATIM, do not author new ones;
  2. state the lane's column AS the parse (`specTriple` / `specOutcomes` / `specCostOK`);
  3. prove it, REUSING the lane's existing Lean proof via the bridge lemmas in §3 below;
  4. delete the Lean-defined obligation it replaces.
Grover is DONE as far as it can go (§4): `assumes`/`ensures` ported verbatim, `resource` PROVED
(`grover_R_count_parsed_holds`).  §4 names the three things worth doing next, in value order.
`FormalRV/QParamSpec/DJParsed.lean` and `FormalRV/QParamSpec/GroverParsed.lean` are your two templates —
correctness rail and resource rail respectively.

⚠⚠ SIX TRAPS THAT PRODUCED FALSE RESULTS — read §6 before trusting any build, and §6e BEFORE
   porting any line, because it turns a CORRECT verbatim port into a FALSE obligation silently.
```

---

## §1 WHERE THE LAW IS AND IS NOT OBEYED — measured, not remembered

`python scripts/checks/check_specs_parsed.py`:

| `.prog` | requires | assumes | ensures | outcomes | resource |
|---|---|---|---|---|---|
| DJ | ✅ | ✅ | ✅ | ✅ | ✅ (6 keys) |
| Grover | ✅ | ✅ | ✅ | ✅ | ✅ (6 keys) |
| MeasAdder | ✅ | — | — | — | ✅ (6 keys) |
| Lookup | ✅ | — | — | — | — |
| Shor | ✅ | — | — | — | — |

★★ **AND `Grover.prog` NOW CARRIES SPEC BLOCKS FOR ITS THREE GADGETS TOO** (`groverOracle`, `mcz`,
`andChain`), each with `requires` + `resource`. Owner, 2026-08-21: *"you need to prove the specs of
all gadgets, not just the spec for program. And using the specs proved for all gadgets to prove the
final specs for the program."* `qparmspec_def … for "<gadget>"` always supported this; until now there
was nothing to select. `GroverGadgets.grover_resource_composes` takes the two gadget obligations as
HYPOTHESES and derives the program's — a five-key `resource` block determines the gadget's `Cost`,
so nothing is left free, and the program's own structure supplies only the glue.

**SIX columns are PROVED as parses**, all axiom-clean (`[propext, Classical.choice, Quot.sound]`,
no `sorryAx`), and **DJ and Grover both carry all five surface lines**:

| column | theorem | file |
|---|---|---|
| DJ `A` | `dj_A_parsed_holds` | `FormalRV/QParamSpec/DJParsed.lean` |
| DJ `S` | `dj_S_parsed_holds` | `FormalRV/QParamSpec/DJParsed.lean` |
| DJ `R_count` | `dj_R_count_parsed_holds` | `FormalRV/QParamSpec/DJParsed.lean` |
| DJ `R_depth` | `dj_R_depth_parsed_holds` | `FormalRV/QParamSpec/DJParsed.lean` |
| Grover `R_count` | `grover_R_count_parsed_holds` | `FormalRV/QParamSpec/GroverParsed.lean` |
| Grover `R_depth` | `grover_R_depth_parsed_holds` | `FormalRV/QParamSpec/GroverParsed.lean` |

★ **`check_specs_parsed.py` NOW REPORTS THIS ITSELF** — see §7.

Two more are STATED as parses and not proved — `grover_A_parsed` and `grover_S_parsed`, both
`def`s, deliberately not `sorry`ed so nothing downstream can mistake them for discharged.

⚠ **AND EVERY GROVER OBLIGATION NOW READS THE FILE'S OWN `DefEnv`** (`groverDefs`), not `[]`. The
`evalF` helper lemmas in `GroverParsed` §1b are stated over an arbitrary `de` for exactly that
reason — a lane that evaluates its own file's lines in an empty environment is back in §6e.

**Grover's `R_count` is the first `resource` line in the shipped tree**, so it is also the first
consumer `Meaning.specCostOK` has ever had. Four vacuity vectors had to be closed for it to mean
anything — see §8. The negative control `grover_corpus_clifford_is_refuted` is the proof that the
column can REFUSE a cost, which nothing else in the resource rail demonstrates.

⚠ **THE 35 `GadgetSpec` FIELDS ARE UNCHANGED.** `check_specs_parsed.py` still prints `LEAN` for
every one, and it is right to. The two parsed columns are parallel theorems, not record fields;
re-pointing the fields means changing `GadgetSpec`, which is a five-lane frozen-record edit. Step 4
of the order of work ("delete the Lean-defined obligation it replaces") is therefore OWED, not done,
for both — and `GroverParsed.lean` §V says so in the file rather than in a report.

Every other obligation in the tree is a Lean `def`: `shor_A` (`Shor.lean:667`), `shor_R_count`
(`:805`), `ShorRailBridge` (`ShorSlots.lean:431`), `lookupRdepth` (`Lookup.lean:921`),
`lookupS_recorded` (`:721`), and the whole `GadgetSpec` column set for all five lanes.

**⚠ The five `GadgetSpec` assemblers are on the OLD rail.** `djSpecProved`, `groverSpecFull`,
`measAdderSpecProved` take zero arguments and are "closed" — but closed against Lean `def`s.
`shorSpec_rdnFilled` takes three (`hBridge`, `hA`, `hR`); `lookupSpec_fiveSlotsFilled` takes two
(`hS`, `hRdepth`).  Those five open obligations were analysed adversarially and **none is false** —
but they are the wrong statements to prove.  Restate them as parses first (L1).

---

## §2 THE PIPELINE THAT EXISTS — do not rebuild any of it

```
Exercise/programs/<lane>.prog
  → FormalRV/QParamSpec/QParamParser.lean      (all 5 surface lines; 110/110 blocks, 183/183 kets,
                                           98/98 resource, 14/14 outcomes on the design corpus)
  → FormalRV/QParamSpec/QParamAst.lean         SpecBlock {requires, assumes, ensures, outcomes,
                                                     resource, qWidth}
  → FormalRV/QParamSpec/QParamFromProg.lean    `qparmspec_def NAME from "path" for "unit"`
  → FormalRV/QParamSpec/QParamMeaning.lean     THE FOUR MEANINGS + the band toolbox
  → FormalRV/QParamSpec/QParamBinding.lean     djReq groverReq shorReq measReq lookupReq + controls
```

**The four meaning functions (L3 — there are no others):**

| column | meaning | notes |
|---|---|---|
| `requires` | `SpecBlock.pre` | ✅ used by all five lanes today |
| `assumes`/`ensures` | `specTriple` | writer → band stabilisation; general ket → density equality |
| `outcomes` | `specOutcomes` | Born read-off `bandReadsProb`; compares at the **real** sort |
| `resource` | `specCostOK` | vs `Circ.cost?`; ✅ **now exercised by Grover** — but see §8, it checks only 5 of the 10 keys and is vacuous on an absent line |

---

## §3 THE BRIDGE LEMMAS — why the next lane is cheap

A parsed writer denotes **one** projector (`⊗` is `*`); a hand-written `A` column is a
**conjunction** of per-band stabilisations. These carry the lane's existing proof across instead of
redoing it:

* `Meaning.prod_stabilises` / `Meaning.padBand_stabilises` — a product of stabilisers stabilises.
* `DJParsed.stabilises_mul` — the two-factor case, i.e. what `⊗` denotes.
* **`DJParsed.djCtx_lookup` — THE ENTIRE COST OF THE MIGRATION IS THIS ONE LEMMA.** The spec
  language looks a variable up in ℂ and floors it; the lane looks the SAME variable up in ℕ. They
  agree. Every clause of every parsed obligation bottoms out here. Copy it per lane (it is 8 lines)
  or generalise it once.
* `Meaning.padBand` — ONE band construction. All four writer arms are `padBand` by `rfl`; one
  toolbox proves Hermiticity/idempotence for `|0⟩`/`|e⟩` **and** `|±⟩` bands.
* `Meaning.born_reads_exactly_what_the_ket_denotes` — the projector a ket DENOTES is the projector
  a `Pr[…]` MEASURES. Same term. Without it every lane owes a translation lemma.
* `QParamBridge` — `Grover.readsProb` and `DJ.probAllRecordsZero` are the core's `bandReadsProb`;
  `DJ.minusProj` is `pmProj … true` by `rfl`.
* `LookupDepth.RippleC` + `stepSched_ripple_cliff_refront` — the Clifford-refront scheduler rung.
  `Ripple` skips Cliffords and is unsatisfiable for Lookup at d≥4 (its 8th tagged support `[5,0,4]`
  and 9th `[7,2,6]` are disjoint; the dependency runs through the 23 Cliffords between).
  `RippleC_of_Ripple` lifts every existing `Ripple` proof, so this is a widening, not a second rail.

---

## §4 GROVER IS DONE AS FAR AS IT CAN GO — START HERE INSTEAD

Grover was the previous "start here". What actually happened, and what it re-scoped:

* ✅ `assumes` and `ensures` ported **verbatim** from `FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog:41-42` — both are
  `{{ |0⟩_q[0, rec + n) }}`, and that is not a typo: `when c[i]: X(i)` resets the inputs,
  `uncompute andChain` releases the ancillas, and the padding is never addressed.
* ✅ `resource` written and **proved** (`grover_R_count_parsed_holds`), with two recorded
  deviations from the corpus — see §8.
* ⛔ `outcomes` **NOT** written. `Pr[ c[0,n) = s ] = groverProb(n,k)` parses today and means
  `Pr[…] = 0`. §6e. This is the sharpest test of `specOutcomes` and it is blocked at the pipeline,
  not at the proof.
* ◻ `A` stated (`grover_A_parsed`), not proved. Its blocker is named in §5b and is general-purpose.

**WHAT LANDED SINCE, AND WHAT IS NEXT.**  Items 1 and 2 of the previous list are DONE:

* ✅ **THE `DefEnv` NOW REACHES LEAN.**  `Defn` derives `Lean.ToExpr`; `SpecFile` carries
  `defenv`/`pdefenv`; `parseSpecFile` keeps both halves; `qparmspec_defs NAME from "path"` reflects
  the table.  `QParamBinding` §0b/§0c declare all five and pin `grover_defs_are_the_parse` (5
  functions, `rfl`) against `the_other_four_lanes_declare_no_defines` (`= []`, `rfl`).
  ⚠ THE LEGACY READER CHANGED TOO — see §6e.  Verified by DELETION.
* ✅ **`c_eval` PRESERVES HERMITICITY** (`Meaning.c_eval_conjTranspose`), plus
  `stabilises_of_support`, `padBand_stabilises_of_support`, `prod_support`,
  `bandReadsProb_of_support` and `Bridge.bandProj_recWires_support`.  Between them they close the
  ONE-SIDED ⟶ CONJUGATION gap for `ensures` **and** give `outcomes` the shape it actually needs.
* ✅ **DJ's `S` IS PROVED** on the back of those (`dj_S_parsed_holds`).
* ✅ Grover carries all five surface lines; `R_count` proved, `S` and `A` stated.

**NOW, in value order:**

1. **GROVER'S `S` NEEDS DE MOIVRE, AND NOTHING ELSE.**  `grover_S_parsed` is stated; the left-hand
   side is bridged (`grover_readsProb_eq`) and the value is proved (`grover_S_holds`).  The gap is
   that the FILE spells the number as a signed binomial sum (`grvAmp`) and LEAN spells it
   `sin((2k+1)·arcsin(2^(-n/2)))²`.  Binding them is the imaginary part of
   `(cos θ + i sin θ)^(2k+1)`.  ⚠ And it inherits §6g's fuel bound through `binom(2k+1, …)`.
2. **THE `A` COLUMNS NEED TWO MORE FACTS, NOT A NEW LEMMA CLASS.**  `grover_A_parsed` is
   `{{ |0⟩_q[0, rec+n) }}`, i.e. the WHOLE qubit band.  `grover_A_holds` gives the ancillas; still
   unnamed are (a) the input band released by `measure i -> c[i]; when c[i]: X(i)`, and (b) the
   untouched padding bands.  Both are `ZeroAt`-shaped, so `padBand_stabilises_of_support` consumes
   them directly once they exist.
3. ✅ **DONE — `FormalRV/QParamSpec/QParamLayering.lean` adds `specLayeringOK`**, checking `depth`
   (`FormalRV.QParam.ExH.circDepth`, *"ASAP depth over ALL operations"*) and `toffdepth`
   (`Layering.toffoliDepth`).  Coverage is now **7 of 10 keys**, and `resourceIsFullyMeant` is the
   gate that keeps the other three out of shipped files.  Grover's `R_depth` is proved as a parse.
   ⚠ THREE KEYS REMAIN GENUINELY UNBACKED — do not wire them without a function:
     * `width:` — §7 means max layer width over ALL operations; `Layering.maxLayerWidth` is
       documented as *"the widest batch of simultaneously-executable TOFFOLIS"*.  Same name,
       different metric.  The corpus writes `width: n + 1` (all-gate) where Grover proves
       `maxLayerWidth ≤ 1` (Toffoli-only).  Binding one to the other is a silent reinterpretation.
     * `ops:` — nothing counts total operations.
     * `qubits:` — `QParamAst.lean:170` fixes it as *a count of DISTINCT WIRES TOUCHED*, which is
       neither `Circ.wireBound` nor a band width.
   ⚠⚠ **AND `shor_R_depth` IS NOT A DEPTH NUMBER AT ALL.**  `Shor.lean:879` is a WIRE-SHARING
   claim — that one flag wire lies in every trip of the modexp loop, so the trips cannot
   parallelise.  No `resource` key expresses that, and forcing it into `toffdepth:` would be
   inventing a claim.  Shor's parallelism obligation stays a Lean `def` until the grammar has
   something for it (owner's call — that IS new syntax).
4. **MeasAdder's `resource` IS THE CHEAPEST REMAINING COLUMN** — both halves proved
   (`MeasAdderResource.measAdder_R_holds`, `MeasAdderDepth`'s `circDepth … = 12*n − 5`), the
   expressions are POLYNOMIALS in `n` (no `Σ`, no `define`, no array read), and
   `FormalRV/QParamSpec/QParamEval.lean` already has every lemma it needs. ⚠ ITS CORPUS `clifford` IS
   WRONG THE SAME WAY GROVER'S WAS: `FormalRV/QParamSpec/Corpus/MeasAdder/30_MeasAdder.prog:50` says `12*n - 6`, Lean proves
   `14*n - 6` (`MeasAdder.lean:940`). Write `14*n - 6` and add the refutation control.
5. ⚠⚠ **LOOKUP'S `S` IS NOT EXPRESSIBLE, AND THE TREE'S OWN COMMENT SAYS OTHERWISE.**
   `lookupS_recorded`'s RHS is `∑ r ∈ range (2^(2^d−1)), (1/2^(2^d−1)) • pureVec …` — a MIXTURE of
   rank `2^(2^d−1)` ≥ 2. `specTriple`'s general-ket branch demands `c_eval C ρ = v * vᴴ`, which is
   RANK ONE (`Assertion.toVec` returns a vector), and the writer branch needs a bare writer. Neither
   applies. ⚠ `QParamMeaning.lean`'s §3 table offers the general-ket branch as `lookupS_recorded`'s
   home — that line is WRONG and should be corrected. Porting Lookup's `S` needs a record-band
   MIXTURE form, i.e. a new meaning function (owner's call; it is semantics, not syntax).
   Lookup's `R_count` IS proved (`LookupResource.lookup_R_count_holds`, no hypotheses) so its
   `resource` line is portable; its `R_depth` is open (`LookupDepth.lean` built the missing rung).
6. **SHOR: `S` ports to `outcomes`, NOT `ensures`** — it is `κ/(log N)^4 ≤ shorSuccessProb`, a
   BOUND, and `outcomesHolds`'s `.prPred` arm is its home. ⚠ But the corpus `outcomes` line mentions
   `r`, which the SHIPPED `requires` binds EXISTENTIALLY *inside* the conjunction — so `r` is out of
   scope in `outcomes` and would silently read `0`. Hoisting to the corpus's `∀ r < N .` prefix means
   re-proving `shor_requires_eq`'s `Iff.rfl`. ⚠⚠ AND THE CORPUS SHOR BLOCK LOOKS SELF-CONTRADICTORY:
   its `ensures` third band `|0⟩_q[m+4bits+3, dim)` COVERS the record band `[rec+m, rec+2m)`, which
   contradicts its own `outcomes … ≥ positive`. Flagged, not machine-checked — verify before porting.

**DJ's remaining gap is the SAME §6e blocker**, not a separate one: `resource` cites
`popCountBelow(n, a)` and `djDepth(n, a)`, which `DJ.prog` does not `define` — and could not
usefully, because the `DefEnv` would be discarded. Either inline them with §1 leaves (as Grover
did) or land fix (1) first. Do not invent a weaker line.

---

## §5 WHAT I GOT WRONG — so you do not repeat it

1. **I spent a session proving Lean `def`s and reported it as progress.** `hN` closed, machinery
   built for `hA`/`hR`/`hS`/`hRdepth`/`hBridge` — all hand-written obligations. The owner caught it
   by asking. This handoff exists because of it.
2. **I claimed the tree had "no cross-wire commutation lemma at all."** `pad_u_disjoint_comm'`
   (`FormalRV/Core/UnitarySem/UnitarySemantics.lean:284`) had been there all along, with no
   dimension side conditions. I had grepped `FormalRV/Core/*.lean` with patterns that missed it.
   **Search FormalRV/ exhaustively before concluding anything is absent.**
3. **I wrote `pmProj` as an explicit `v * vᴴ` and it was WRONG** — `fun k => if k == q then false
   else false` has both branches `false`. It was rank-1 and global, so a two-wire `|−⟩` band was
   neither Hermitian nor idempotent. Adopting DJ's `H · P_b · H` spelling fixed it.
4. **Two of my recorded blockers were mis-diagnosed** (Lookup `R_depth` "spec may be false" — the
   spec is true, the *instrument* is wrong; Lookup `S` "record rail and pair rail have never met" —
   names the wrong rail). Corrected in memory.

---

## §5b THE ONE LEMMA THAT UNBLOCKS EVERY `ensures` — **`c_eval` PRESERVES HERMITICITY**

`grover_A_parsed` is stated and not proved, and the gap is a SHAPE MISMATCH, not a missing fact:

* what the lane proves — `Grover.ZeroAt dim q rho` is **one-sided**: `proj q dim false * rho = rho`;
* what the parse demands — `Meaning.satisfiesWriter` is a **conjugation**: `P * rho * P^H = rho`.

`P^H = P` comes free (`QParamBridge.bandProj_conjTranspose`, needs `Nodup`) and per-wire lifts to
the band by `Meaning.padBand_stabilises`. What is missing is `rho * P = rho`, i.e. `rho^H = rho` —
and **no `c_eval`-preserves-Hermiticity lemma exists anywhere in the tree**. It is an induction over
`BaseCom` (`embedU`, both `meas` branches, `useq`, `add`, `smul`, `zero` — all preserve it), roughly
30 lines, and it is completely general:

```lean
theorem c_eval_conjTranspose {dim : Nat} (C : BaseCom dim) (rho : DensityMat dim)
    (h : rho^H = rho) : (c_eval C rho)^H = c_eval C rho
```

**Every lane that binds an `ensures` needs it.** Write it once, in the core, not per lane.

⚠ AND NOTE WHAT THE PARSE CANNOT SAY. `Grover.groverA` quantifies `forall t <= k` over
`groverLower dim n t s anc rec` — a FAMILY of prefixes. `specTriple` speaks about the whole program
only, so the parsed `A` is `groverA` at `t = k`. The `forall t` content is real and is **lost** by a
naive "delete the Lean def". That is why `groverA` is still there and `GroverParsed.lean` says so.

---

## §6 SEVEN TRAPS THAT PRODUCED FALSE RESULTS

⚠ §6e is the one that re-scopes §4; it was found this session and is the most dangerous, because
it turns a *correct* verbatim port into a *false* obligation with no diagnostic.

### §6a EDITING A `.prog` CHANGES NOTHING LAKE TRACKS — this bit me three times

* Deleted `ensures` from `DJ.prog` to prove the binding was real → `lake build` reported **0 errors**.
* `touch`ed the reading `.lean` → still **0 errors** (Lake hashes CONTENT, not mtimes).
* Appended `outcomes` → a `rfl` pin against the new value FAILED against a stale olean, and I
  briefly mis-read that as my guessed shape being wrong. It wasn't.

**REFLEX:** after ANY `.prog` edit, append-then-remove a comment line in **the file that CONTAINS
the `qparmspec_def` reading it** before believing any build result — green OR red. And **verify a
binding by DELETION**: remove the `.prog` line, confirm red, restore.

⚠⚠ **CORRECTED 2026-08-21 — THE OLD WORDING SAID "in `FormalRV/QParamSpec/QParamBinding.lean`" AND THAT
IS INSUFFICIENT.** Measured: corrupting `spec mcz:`'s `clifford` in `Grover.prog` and touching
`QParamBinding.lean` left `lake build FormalRV.QParamSpec.GroverGadgets` **GREEN**; the same module under
`lake env lean` was **RED**; touching `GroverGadgets.lean` itself then took `lake build` red too.
Lake's trace hashes its imports' **`.olean`s**, not their sources, and a comment-only edit compiles
to a byte-identical `.olean` — so every importer replays. `GroverGadgets.lean` carries its own
`qparmspec_def`s, so touching one of its imports changes nothing it can see. **Prefer
`lake env lean <the file with the `qparmspec_def`>`, which cannot replay.**

### §6b A FLOORED COMPARISON MADE `outcomes` VACUOUS

`outcomesHolds` compared `toI p` with `toI q`. Every probability below 1 floors to 0, so Grover's
line would have read `0 = 0` — true of a program that never touches the record band. Fixed with
`CmpOp.relR` at the real sort. `Meaning.outcomes_floored_was_vacuous` is the discriminating control
(one value where the two readings disagree). **A control that does not discriminate proves nothing.**

### §6c A GUESSED RECORD BASE NAMED THE WRONG WIRES

`Ctx.recBase` used to be `toN (lookupVar "rec")` — a guess. `DJ.prog` declares
`program[q: rec + n, c: n]`, so records start at `rec + n`; the guess named the *padding* band.
`c[j]` is wire `qWidth + j`, and `SpecBlock.qWidth` now parses the `q:` expression from the
declaration line. **The base comes from the file.**

### §6e ⚠⚠ A `.prog` FILE'S `define`s NEVER REACHED LEAN — **FIXED, AND KEPT BECAUSE IT WAS SILENT**

✅ **FIXED 2026-08-21.**  `Defn` derives `Lean.ToExpr`; `SpecFile` carries `defenv : DefEnv` and
`pdefenv`; `parseSpecFile` keeps both halves (`:921` no longer discards); and `qparmspec_defs NAME
from "path"` reflects the table into Lean.  ⚠ THE LEGACY READER HAD TO CHANGE TOO: it now SKIPS
`define`/`amps` by name (continuation-aware, like `specLinesNotYet`) and refuses a `requires` that
calls into the column with a new `Err.specDefineNotRead` — the safety net, because a skipped
`define` would otherwise expand to the `#define` placeholder whose `GExpr.eval` is `getD 0`.
`FormalRV/QParamSpec/ParserCheck.lean` §15 is rewritten around the new behaviour (S1–S6, including S2: the
OTHER reader must actually pick the column up — a skip control without a pickup control is a
control for a hole).

**The original diagnosis is kept verbatim below, because the failure was SILENT and the shape
recurs.**

**This is the trap that would have made a "verbatim port" of Grover's `outcomes` line FALSE.**
Four links, verified from source; each alone is sufficient:

1. `QParamParser.lean:921` — `let (_, pde) ← collectDefines pcHead defs`. The value-level
   `DefEnv` is computed and **discarded**. Only the *proposition*-valued `PDefEnv` survives, and
   those are inlined at parse time — which is why nobody noticed.
2. `SpecFile` (`:862`) carries `defines : List RawDefine` — the RAW TEXT, not the `DefEnv`.
3. `qparmspec_def` (`QParamFromProg.lean:64`) reflects the `SpecBlock` **alone**.
4. So every consumer passes `de := []`, and `SExpr.evalF`'s `.app` arm is `| none => 0`
   (`QParamExpr.lean:439`); `.appFun` likewise (`:447`).

**And it is silent**: `parseAtom` (`:358-361`) emits `.app f ps` for ANY name, with no check that
`f` is declared. So `outcomes Pr[ c[0,n) = s ] = groverProb(n,k)` parses cleanly and *means*
`Pr[…] = 0` — a FALSE claim wearing the corpus's words, with no error and no warning. Same class as
§6b's floored comparison and §6c's guessed record base.

⚠ **A SECOND, INDEPENDENT BLOCKER SITS ON TOP.** `Exercise/programs/*.prog` is read by **two**
parsers and both must accept. The legacy `FormalRV/QParamSpec/Parser.lean` refuses `define` outright: a
non-identifier formal is `Err.specDefineRecursive` (`:1986`) and a formal spelling a `params` entry
is `Err.specDefineShadowsParam` (`:1992`). All seven of `FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog`'s defines are
refused by at least one, and `amps α` is a hard `throw` (`:1387`). ⚠ It does NOT refuse the four
spec lines — `specLinesNotYet` (`:1254`) is matched and **skipped** (`:1344`), so
`assumes`/`ensures`/`outcomes`/`resource` port freely whatever their content.

**THE CHEAP WORKAROUND, when the function is expressible:** inline it with `00_GRAMMAR.md` §1
leaves only. Grover's `zeroBits(n,s)` became `n - (Σ i < n . (s >> i) % 2)` — same function, no new
grammar. **It does not always work:** `groverProb` needs either `arcsin` (absent from `SExpr`'s 33
constructors) or a recursive `binom`, so Grover's `outcomes` is genuinely blocked until fix (1) of
§4 lands.

### §6f A SPEC LINE MUST BE **ONE PHYSICAL LINE**, AND A SECOND `assumes` OVERWRITES SILENTLY

`FormalRV/QParamSpec/Parser.lean:1327` iterates the block's raw lines; a continuation starting with `∧` matches
neither `requires` nor `specLinesNotYet` and throws `unknown spec line`. `FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog`'s
own `requires` is two physical lines and would break the legacy reader — `QParamParser` glues them,
the legacy one does not. And `QParamParser.lean:753-764` assigns each column without an `isNone`
check, so a duplicated `assumes` silently keeps the last.

### §6g ⚠⚠⚠ A **RECURSIVE** `define` IS FUEL-BOUNDED — SO A `∀ n` CLAIM IN ONE IS FALSE PAST THE FUEL

Found by fixing §6e, and it is sharper than §6e because it survives the fix.

`SExpr.evalF`'s `.app` (and `.appFun`) arm is **the only fuel-consuming one** —
`FormalRV/QParamSpec/QParamExpr.lean:441` says so outright — and `collectDefines` folds a
`f(0,…)`/`f(k+1,…)` pair into ONE `Defn` whose body recurses. So evaluating `f(n, …)` needs
**fuel > n**, and at zero fuel the arm is `| 0, _, .app _ _ => 0`.

**Every consumer in this tree passes `fuel := 64`.** Therefore:
* `zeroBits(n, s)` is the intended number only for `n ≲ 63`;
* `groverProb(n, k)` goes `→ grvAmp → binom(2k+1, …)`, so Grover's `outcomes` line is a claim only
  while `fuel > 2k+1` — at 64, exactly for `k ≤ 31`.

⇒ **a `∀ n` obligation written in a recursive `define` is FALSE at large `n`, and false QUIETLY**:
the recursion bottoms out at `0` and the line reads `= 0` again — §6e's failure mode, re-entering
through the front door.

★ **`Σ` AND `Π` CONSUME NO FUEL.**  They fold over `List.range n` at the same fuel, so a summation
spelling is parametrically correct where a recursive-`define` spelling is not.
`Exercise/programs/Grover.prog`'s `resource` line therefore inlines `zeroBits(n,s)` as
`n - (Σ i < n . (s >> i) % 2)` — not to dodge the parser (that blocker is gone) but because the
inlined form is TRUE at every `n`. `GroverParsed.evalF_popcount` proves the two agree.

**REFLEX:** before writing an obligation over a `define`, ask whether it is recursive. If it is,
quantify the fuel and constrain it (`grover_S_parsed` takes `fuel` as a parameter for exactly this
reason) — do not hide the bound inside the numeral `64`.

### §6d GREEN BUT DEAD

`QParamBridge` and `LookupDepth` built as standalone targets and were **not in `FormalRV.QParamSpec.lean`'s
import graph** — verified, but `lake build Exercise` never covered them. Anything new must be
imported by `FormalRV.QParamSpec.lean` or it will rot silently. (8658 → 8668 jobs is that fix.)

---

## §7 GATES — run all three, every time

```
lake build Exercise                       # 8671 jobs, 0 errors, 0 sorry
python scripts/checks/check_specs_parsed.py      # which columns are PARSED vs LEAN  ← the L1 gate
python scripts/checks/check_one_semantics.py     # one home per concept              ← the L3 gate
```

★★ **`check_specs_parsed.py` NOW HAS A SECOND LEDGER — `PARSED OBLIGATIONS` — AND IT IS THE ONE
THAT TRACKS PROGRESS.** The `GadgetSpec` ledger cannot see a closed column, because a parsed
obligation is a THEOREM applying a meaning function, not a record field; before this the gate
printed "35/35 LEAN" on a tree with four columns closed and could not tell no progress from real
progress. It reports today:

```
PROVED  dj_A_parsed_holds            via specTriple     [dj_A_parsed]
PROVED  dj_S_parsed_holds            via specOutcomes   [dj_S_parsed]
PROVED  grover_R_count_parsed_holds  via specCostOK     [grover_R_count_parsed]
PROVED  grover_R_depth_parsed_holds  via specLayeringOK
stated  grover_A_parsed              via specTriple
stated  grover_S_parsed              via specOutcomes
```

⚠ IT IS A TEXT SCAN, so a FLOOR. Three defects were found and fixed while writing it, and each
would have made it lie: (a) a declaration slice must be BOUNDED by the next declaration, or a
pattern-matching `def` with no `:=` swallows the rest of the file; (b) BLOCK comments must be
stripped, not just `--`, or a section header saying "specCostOK is untouched" registers as an
obligation; (c) a `theorem` names its obligation in its TYPE while a `def` applies the meaning
function in its BODY — searching only signatures found 1 of the 4 closed columns.

`check_one_semantics.py` self-tests that it can fail before reporting PASS. It also reports
**2 live spec interpreters** — `SProp.holdsIn` (legacy, carries all five lanes' `W`) and
`SProp'.holds` (new). That is known ordered work, not a gate failure.

**⚠ THE LEGACY RAIL IS LOAD-BEARING — DO NOT DELETE IT FIRST.** An 18-agent census proposed
deleting `FormalRV/QParamSpec/Core/SpecAst.lean` and **every DELETE and MERGE proposal was refuted**. It is
the live proposition layer for all five lanes, `FormalRV/QParamSpec/Parser.lean`, `FromProg.lean`, `Show.lean`,
`ParserCheck.lean` and `scripts/checks/check_spec_one_home.py`. Re-point each lane's `W` to
`SpecBlock.pre` one lane at a time, **then** delete. All five `Iff.rfl` pins die in the process:
`SpecBlock.pre` differs from `SProp.holds` in four independent ways (ℤ vs ℕ comparison, ℕ→ℂ→ℤ
routing through `toI`, the `Ctx.regs` field, and `underBinders`).


---

## §8 THE RESOURCE RAIL — FOUR VACUITY VECTORS, AND WHAT CLOSES EACH

Grover's `resource` line is the first one in the shipped tree, so these were all discovered the
moment `specCostOK` acquired a consumer. **Any lane writing a `resource` line owes all four
countermeasures.**

| # | vector | where | countermeasure |
|---|---|---|---|
| 1 | **~~5~~ 3 of the 10 `ResKey`s are unfalsifiable.** `specCostOK` sends everything but its five `Cost` keys to `\| _ => True` | `QParamMeaning.lean:458` | ✅ `FormalRV/QParamSpec/QParamLayering.specLayeringOK` now owns `depth` and `toffdepth`, so coverage is **7 of 10**. `width`, `ops`, `qubits` remain unbacked — §4 item 3 gives the reason per key. **Pin `resourceIsFullyMeant`** so a file cannot grow one by accident |
| 2 | **An absent `resource` line is vacuously true.** `specCostOK` is `∀ (k,v) ∈ b.resource, …`, so `[]` satisfies every cost | same, `:451` | `grover_resource_is_not_empty` — pin `resource ≠ []` |
| 3 | **`∀ cost, cost? = some cost → …` is refusal-satisfiable.** `costN?` returns `none` on any `prim`, un-inlined `call` or unresolved `inv`, so a program that refuses to price PASSES | `QParamMeaning.lean:475`, `GateLang.lean:2045` | state the column as `∃ cost, Circ.cost? … = some cost ∧ specCostOK …` and **carry the witness** |
| 4 | **Nothing showed the column could REFUSE a cost** | — | `grover_resource_refutes_a_wrong_clifford` — a negative control at an arbitrary wrong `cliff`, plus `grover_corpus_clifford_is_refuted` at the corpus's own number |

### §8b ⚠ THE DESIGN CORPUS'S `clifford` NUMBER IS WRONG, AND BY A PROVABLE AMOUNT

`FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog:46` writes `clifford: 2*n + k*(4*n + 2*zeroBits(n,s) + 2)`.
`FormalRV/QParamSpec/Grover.lean:449`'s `groverCost` says `+ 6`, and `grover_R_count_holds` PROVES it at
every parameter point with `2 ≤ n`. Root cause: `Circ.CZ a b` is `.ctrl a (.Rz b 0)`, which
`crzCost` prices at **3** Cliffords where the corpus charges **1**; two `CZ`s per iteration ⇒ the
corpus is short by `4*k`. A verbatim port would have been FALSE — `grover_corpus_clifford_is_refuted`
is the compiled proof.

⚠⚠ **AND NEITHER NUMBER IS THE DEVICE TRUTH.** `rzCtrlCost`'s own docstring records that
`.ctrl q (.Rz t 0)` really emits 3 S-class rotations + 2 CNOT = **5**. Three readings: corpus **1**,
cost model **3**, emission **5**. A parsed `clifford:` claim is a claim about `Circ.cost?` — say so.
Fixing `crzCost` would move the corpus's number *further* away, not closer.

### §8c THE TWO LEAN GOTCHAS THIS COST THE MOST TIME

1. **`simp only [SExpr.evalF]` unfolds EVERY arm, including `.sum`** — which turns the parsed `Σ`
   into a `List.foldl` before any popcount lemma can fire, and then nothing matches.
   `GroverParsed.lean` §1b names the `+ - * var lit` arms so the simp set descends and **stops** at
   the `Σ`. Reuse that set; do not put `SExpr.evalF` in it.
2. **`evalF`'s `.sum` arm folds over a `List ℂ`, not a `List ℕ`.** The source reads
   `(List.range n).foldl (fun acc k => acc + … (k : ℂ) …) 0`, but `Ctx.withVar` forces `k : ℂ`, so
   Lean satisfies the ascription by coercing **the list** monadically (`l >>= pure ∘ ↑`). A lemma
   stated over `List ℕ` does not match the definition. `GroverParsed.foldl_cast_list` is the bridge.


---

## §9 ⚠⚠★★★ THE GADGET COLUMN — AND THE DEFECT THAT BLOCKED 27 OF 42 GADGETS

**A `.prog` file has ONE SPEC PER UNIT, not one spec.** The five shipped files declare **42 gadgets**
between them (DJ 1, Grover 3, MeasAdder 11, Lookup 2, Shor 25) and, until 2026-08-21, **none of them
had an obligation of any kind**.

★ THE MECHANISM WAS ALWAYS THERE: `qparmspec_def NAME from "<path>" for "<gadget>"` selects any unit,
and `SpecBlock.qWidth` is parsed PER UNIT from that unit's own declaration line. `FormalRV/QParamSpec/
GroverGadgets.lean` is the worked example — three gadget `resource` columns proved, then
`grover_resource_composes`.

### §9a ⚠⚠ `qWidth = none` SILENTLY DEFAULTS `rbase` TO `0` — 27 OF 42 GADGETS WERE AFFECTED

`Ctx.rbase` is `match b.qWidth with | some w => … | none => 0`. A declaration line the SPEC reader
cannot parse does **not** fail — it yields `qWidth = none`, `rbase = 0`, and `c[j]` names wire `j`,
i.e. the **DATA band**. That is the DJ record-base bug arriving by a new route: not a guess this
time, but a silent parse failure with a `0` default.

**Measured, before the fix:**

| lane | gadgets | `qWidth` UNPARSEABLE |
|---|---|---|
| DJ | 1 | 0 |
| Grover | 3 | 0 |
| MeasAdder | 11 | **9** — plus the `program` unit itself |
| Lookup | 2 | **2** |
| Shor | 25 | **16** |

**Cause:** `·` (U+00B7) in the declaration bracket. `FormalRV/QParamSpec/Parser.lean` accepts BOTH `·` and `*`;
`00_GRAMMAR.md` §1 spells multiplication `*` and `QParamParser` reads only that. Grover was easy
only because its declarations happen to use `+ - *`.

**Fixed at source** — 27 declaration brackets rewritten `·` → `*`, which both readers accept.
⚠ VERIFIED INERT: `ParserCheck`'s gate re-ran on all five files under a forced re-elaboration and
the round-trip, gadget-agreement and placement counts are IDENTICAL. The gate against regression is
`QParamBinding.every_lane_qWidth_parses` (`qWidth.isSome = true`, five `rfl`s).

⚠ **TWO SPELLINGS STILL DIVERGE BETWEEN THE READERS** — legacy accepts `·` and ` mod `, the spec
reader only `*` and `%`. Grep for `·` before trusting any new spec line.

### §9b WHAT A GADGET COLUMN COSTS, AND WHAT IT NEEDS

Per gadget: a `spec <name>:` block with `requires` + `resource` (five `Cost` keys), a `rfl` pin, and
a `specCostOK` proof from an EXISTING per-gadget cost lemma of the shape
`(elabAt genv aenv f env (Circ.call "<g>" args MapExpr.idM)).costN? 0 env aenv = some <cost>`.
**The whole thing hinges on that lemma existing.** Grover has three (`andChain_cost`, `mcz_cost`,
`groverOracle_cost`, all `#verify_clean`).

⚠ **A GADGET'S OWN `requires` IS LOAD-BEARING FOR ITS OWN `resource`.** `andChain`'s resource line
is FALSE below `3 ≤ n`, because `-` in the spec tower is EXACT subtraction, not ℕ-monus. Do not
state a gadget's resource column without its precondition.

### §9c THE CORPUS'S CLIFFORD ERRORS ARE **TWO** DEFECTS, NOT ONE

| lane | corpus | Lean | gap | cause |
|---|---|---|---|---|
| Grover `mcz` | `1` | `3` | 2 | `CZ` priced at 1 where `crzCost` says 3 |
| Grover `groverOracle` | `2·zeroBits + 1` | `+3` | 2 | its `mcz`'s `CZ` |
| Grover `andChain` | `0` | `0` | **0** | no `CZ` — **the control** |
| Grover `program` | `… + 2` | `… + 6` | `4k` | two `CZ`s per iteration |
| MeasAdder `program` | `12*n - 6` | `14*n - 6` | `2*n` | **a per-cell MISCOUNT, not a misprice** |

Grover's gap is a CONSTANT per `CZ`; MeasAdder's GROWS with `n`. Recording them as one defect would
have hidden the second. Both have compiled refutations
(`grover_corpus_clifford_is_refuted`, `measAdder_corpus_clifford_is_refuted`).


---

## §10 ⚠⚠★★★ A GADGET COLUMN NEEDS **TWO** THEOREMS, AND I SHIPPED ONLY ONE

**`Meaning.specCostOK` takes a BARE `Cost` and never mentions a `Circ`** (`QParamMeaning.lean:449`).
So

```lean
theorem g_R_count_parsed … : specCostOK gReq defs 64 ctx (gCost n)   -- gCost a hand-written def
```

says only *"the parsed block EVALUATES to `gCost n`"* — **not** *"the gadget COSTS `gCost n`"*. If
`gCost` drifted from the gadget, every such theorem stays green.

⚠ **THIS WAS LIVE IN `GroverGadgets.lean` AS FIRST SHIPPED.** Its §3 header claimed *"each is the
lane's own cost lemma — carried across, nothing is re-measured"*, and
`grep andChain_cost FormalRV/QParamSpec/GroverGadgets.lean` returned two hits, **both comments**. Fixed:
§3b now carries the weld and is where `andChain_cost` / `mcz_cost` / `groverOracle_cost` are
actually consumed.

**THE UNIT OF WORK IS FIVE ARTIFACTS PER GADGET, and (5) is not optional:**

```
(1) `spec <g>:` block in the SHIPPED .prog — requires + resource, FIVE Cost keys, no more
(2) qparmspec_def <g>Req from "Exercise/programs/<L>.prog" for "<g>"
(3) theorem <g>_resource_is_the_parse : <g>Req.resource = [ … ] := rfl
(4) theorem <g>_R_count_parsed : specCostOK <g>Req <L>Defs 64 (ctx …) <gCost>
(5) ★ theorem <g>_R_count_parsed_holds :                        -- THE WELD, three lines
      ∃ c, (elabAt genv aenv (f+k) env (Circ.call "<g>" args m)).costN? 0 env aenv = some c
         ∧ specCostOK <g>Req <L>Defs 64 (ctx …) c
```

★ The `∃ c, … = some c` also stops the column being REFUSAL-SATISFIABLE: `Circ.cost?` is `none` on
any un-inlined `call`.

### §10a ⚠ AND "THE PROGRAM SPEC FOLLOWS FROM THE GADGET SPECS" IS TRUE OF THE NUMBERS ONLY

I wrote `grover_R_count_parsed_of_gadgets` — welded gadget obligations in, program obligation out —
and **deleted it, because its hypotheses were unused.** The only proof is
`⟨_, grover_R_count_holds …, grover_specCostOK_at_groverCost …⟩`, which mentions neither.

The reason is structural. `grover_R_count_parsed` asserts two things:
* **the cost VALUE** — which the gadgets genuinely determine. `grover_resource_composes` consumes
  the gadget obligations to pin `cO`/`cM`, and `grover_composed_cost_is_groverCost` instantiates it
  at the proved gadget columns. This is the real composition.
* **that `Circ.cost?` SUCCEEDS at all** — which no collection of gadget facts implies, because
  pricing succeeds or fails on the PROGRAM's own walk.

Say that much and no more. A theorem whose antecedents do no work is not a composition.

### §10b THE PER-GADGET CENSUS — WHAT THE OTHER LANES HAVE

| lane | gadgets | with a per-gadget COST lemma | with a per-gadget DEPTH lemma |
|---|---|---|---|
| DJ | 1 | — | — |
| Grover | 3 | **3** (`andChain_cost`, `mcz_cost`, `groverOracle_cost`, all `#verify_clean`) | 0 |
| MeasAdder | 11 | **10** (`MeasAdderResource.lean` §R2, all `#verify_clean`) | 0 |
| Lookup | 2 | see census | 0 |
| Shor | 25 | **0** | 0 |

⚠ **NO gadget in ANY lane may carry `depth:` or `toffdepth:`** — there is not one `ExH.circDepth` or
`Layering.toffoliDepth` theorem about a single gadget anywhere in the tree.

★ **MEASADDER IS THE NEXT LANE, AND IT IS THE BEST ONE**: 10 of 11 gadgets have the lemma
(`gidneyAddMeasured` is missing and is a ~12-line generalisation of `measAdderProg_elab_cost` with
`cb` free), and its composition is genuinely three levels deep and closes arithmetically at every
level — `first + (m−1)·interior = 3m−1`, `forwardProp(n−1) + last = 3n−3`,
`lastRev + (n−2)·intRev + firstRev = 10n−3`, `forward + cascade + measReverse = 14n−6`. The program
body is `gidneyAddMeasured(n, 3*n)`, so the program's column IS the gadget's at `cb := 3n`.

⚠ **SHOR HAS ZERO PER-GADGET COST LEMMAS** and its program `R_count` is itself OPEN
(`shor_R_holds`, evidence only). Its gadget columns would have to be STATED, not proved.

⚠ **AND THE FILES ARE UNTRACKED.** `FormalRV/QParamSpec/QParamEval.lean`,
`FormalRV/QParamSpec/{DJParsed,GroverParsed,GroverGadgets,MeasAdderParsed,QParamLayering}.lean` are all
`??` in `git status`, as is the whole QParamSpec core. They are in `FormalRV.QParamSpec.lean`'s import graph and
build, but an obligation that is not committed is one `git clean` from not existing.


---

## §11 ★★★★★★ THE COMPOSITION CALCULUS — **META RULES, NOT PER-CASE THEOREMS**

Owner, 2026-08-21: *"there should be Meta rule, just like Hoare Sequence rule in Hoare Logic … such
that these rule apply to all Scenario, and the prover doesn't need to invent a new theorem just for
one specific case … we avoid defining redundant type for similar cases."*

⚠ THE CRITICISM LANDED ON SHIPPED WORK. `GroverGadgets.grover_resource_composes` plus
`MeasAdderGadgets`'s four `*_is_*` lemmas were **five theorems saying one thing**.

**`FormalRV/QParamSpec/QParamCompose.lean`** is the answer. The judgment must be the WELDED one, because
Hoare rules compose a *judgment*:

```lean
def SpecCost env aenv circ b de fuel c : Prop :=
  ∃ cost, Circ.cost? env aenv circ = some cost ∧ specCostOK b de fuel c cost
```

| rule | Hoare analogue |
|---|---|
| `SpecCost.intro` | the atom axiom |
| **`SpecCost.seq`** | **`{A} p {B} → {B} q {C} → {A} p;q {C}`** — costs ADD along `⨾` |
| `SpecCost.unrollAsc` | the loop rule — `m` identical cells cost `m ·` one |
| `SpecCost.conseq` | rule of consequence |
| `SpecCost.det` | a COMPLETE block pins its `Cost` |

Side conditions `ResourceSum` / `ResourceScale` / `ResourceSame` are relations on the parsed BLOCKS
— they mention no circuit and no `Cost`. **A lane supplies arithmetic, never a rule.**

⚠⚠⚠ **THE "LIVE INSTANCE" BULLET THAT STOOD HERE WAS FALSE — WITHDRAWN 2026-08-21.**  It said
`forward_via_the_sequence_rule` *"derives `gidneyForward`'s column from its two callees using no
`gidneyForward` fact at all"*.  An adversarial audit refuted it three ways:

1. The theorem's subject is a term the file BUILDS BY HAND — `elabAt … (call "gidneyForwardProp")
   ⨾ elabAt … (call "gidneyLast")` — never equated to `elabAt … (call "gidneyForward" …)`.  The
   sentence "`elabAt` distributes over `⨾`" is PROSE; `elab_seq` is never applied.  ⚠ THIS SECTION
   ALREADY SAID SO in its own STILL OWED bullet — the two bullets contradicted each other and the
   flattering one was the headline.
2. Same defect, worse, for `addMeasured_via_the_calculus`: `elab_seq` gives both `⨾` branches the
   SAME fuel, so the gadget's elaboration forces `(F-2, F-3, F-3)` — second and third EQUAL —
   while §7 uses `(10, 3, 16)`.  **Not merely unconnected: unconnectable as written.**
3. And the comparison was BACKWARDS.  §4's `forward_R_count_parsed_holds` is DEFINITIONALLY a
   `SpecCost` about the REAL `Circ.call "gidneyForward"` (`Circ.cost? env aenv c = c.costN? 0 env
   aenv` by `rfl`).  §4 already proves the gadget's column; §6 proves something weaker.

★ WHAT SURVIVES: the calculus is real and its rules are sound; `forward_resourceSum` /
`addMeasured_resourceSame` are genuine instances of *the lane supplies arithmetic, never a rule*.
What is NOT established is that any composed column is about the GADGET.  The repair is to restate
§4's welds at polymorphic fuel and rewrite with `elab_call_idM` + `<g>_defines`.

⚠ **THE CTX MUST NOT BE TIED TO THE BLOCK.** `gCtx` originally took the `SpecBlock`, which made the
rules inapplicable (they need ONE ctx across the composition). `resource` never reads `c[…]`, so
`rbase` is immaterial — `gCtx` is now block-independent. Do the same in any new lane.

⚠ **DEPTH GETS NO `seq` RULE, AND MEASADDER PROVES WHY.** `MeasAdderDepth.sched_dwCas` shows
`finalCxCascade` adds ZERO layers — it slots into holes the forward pass leaves — while the reverse
sweep is `8n − 2`. A composed `depth:` would be FALSE.

⚠ **STILL OWED:** the five per-case composition lemmas in `GroverGadgets`/`MeasAdderGadgets` §5 are
now redundant with the calculus and should be re-derived as instances (each needs its gadget's
`_defines` lemma to expose the body as `p ⨾ q`, which is why only `gidneyForward` is routed so far).
And `Grover.cost_seq` / `cost_unrollAsc_const` / `cost_add_eq` / `cost_zero_add` are structural facts
about `Circ.costN?` parked in a LANE file; their home is beside `costN?` in `GateLang.lean`.


---

## §12 ★★★★★★ LOOKUP CLOSED ON `R_count` — AND THE `Σ` NEEDED **ONE** RULE, NOT A FOURTH LEMMA

`Exercise/programs/Lookup.prog` carried ONE spec line (`requires`) until 2026-08-21.  Ported now:
the corpus's **nine `define`s** (two of them RECURSIVE pairs — `xorLow`, `anyRowBit`), `outcomes`,
and a six-key `resource`.  `FormalRV/QParamSpec/LookupParsed.lean` proves the `R_count` column.

⚠ **THIS LANE'S `clifford` IS THE HARDEST EXPRESSION IN THE CORPUS**:

    clifford: 7 * (2^d - 1) + 1 + (Σ k < 2^d . wordPop(W, T[k]))

a `Σ` over a `define` CALL over an ARRAY READ, with a SECOND `Σ` inside the callee's body — and
`.app` is the ONE fuel-consuming arm.  The chain runs at THREE fuels: outer `Σ` at 64, `wordPop`'s
body at 63, `bit`'s body at 62.

★ **THE FIX WAS A GENERAL RULE, PER §11's PRINCIPLE.**  `QParamEval.evalF_sum_nat` says once, for
any fuel / binder / bound / body: *a `Σ` whose body reads as a ℕ-valued function of the index reads
as that function's ℕ sum.*  `LookupParsed` applies it TWICE.  Also added, all fuel-polymorphic:
`evalF_app_any` (the `.app` arm, unfolded once), `evalF_sum_any`, `evalF_idx_any`,
`evalF_pow_two_var`, `evalF_bit_any`, and 12 more `*_any` arms.

⚠ **THE `.app` SUBSTITUTION IS A `Ctx` PREPEND, AND THE SHADOWING IS LOAD-BEARING.**  `bit`'s
second parameter is named `k` — the SAME name the outer `Σ` binds.  Because the arm PREPENDS the
callee's parameters, `bit`'s `k` shadows the table index, which is what the corpus intends.  Had it
appended, `bit(x, m)` would read the ROW index as the BIT index and this lane would have proved a
false cost with no visible symptom.

⚠ **LOOKUP IS THE FIRST LANE WHOSE CONTEXT NEEDS `arrs`.**  `Binding.ctxOf` builds `vars` only;
`lkCtx` carries `T` and must carry the SAME padding function `LookupResource` costs against.  If
they disagreed, `T[k]` reads `0`, the `Σ` collapses, and `clifford` asserts a smaller FALSE number.
`lookup_resource_refutes_a_table_blind_cost` is the control that catches exactly that.

**Still open in this lane:** `toffdepth` is PARSED, not proved (`LookupDepth.lean` builds the
missing `RippleC` rung and proves `Ripple` cannot do Lookup, but stops at a 3-op demonstration).
`assumes`/`ensures` blocked on the mixture form.  The two gadgets have no per-gadget cost lemma to
weld to — `LookupResource` costs the whole tree by induction on the symbolic rail.

---

## §13 ⚠⚠★★★★★★ SHOR'S `resource` LINE **CANNOT BE PORTED** — THE CORPUS LINE IS REFUTED

`FormalRV/Audit/Vanilla/50_Shor.prog:82` prices the **UNCONTROLLED** multiplier:

    resource { toffoli: shorTof(m, bits, N, a, ainv), … }
    define shorTof(…) = Σ j < m . mmTof(bits, N, powStep(a, N, m, j), …)

and `mmTof` counts `modMulMCP` STANDALONE.  `Exercise/programs/Shor.prog`'s modexp body runs it
under `ctrl j`, and `Circ.toBaseCom` lowers a control PER `embedU` LEAF — so the real count is
`6·(CCX leaves) + (CX leaves)`.

⚠ NOT A GUESS: `Shor.lean:1223`'s `shor_R_count_uncontrolled_is_false` refutes the uncontrolled
reading with the program's real numbers at `m = bits = 3` — toffoli wants `≤ 432` against **3675**,
rot wants `2` against **15554**.  Porting it would install a spec line this tree has already proved
FALSE of its own program.  **A `.prog` line is a CLAIM; a refuted claim is worse than a missing
one.**  The reason is now written into `Exercise/programs/Shor.prog` above its `spec program:`.

★ WHAT A CORRECT LINE NEEDS: the EXACT controlled counts at general `(m, bits)`.  Not available —
`modMulCnot bits = 44·bits² + 15·bits` is an UPPER BOUND, and `R3` had to become a SANDWICH because
`shor_R_count` is quantified over every `env` (at `a = 0` the `cAddModN` guard is live and the
chains vanish).  `specCostOK` demands EQUALITY per key, so a bound cannot satisfy it.
⇒ **Shor's resource column is blocked on ARITHMETIC, not on the language, the parser or the
calculus.**  Its `requires` is parsed; everything else in its spec block is out of reach today.

---

## §14 ⚠⚠★★★★★★ THE SELF-AUDIT THAT CAUGHT §11 — 8 CONFIRMED, 23 REFUTED

A 70-agent adversarial audit (4 finder dimensions → 2 independent skeptics per finding) was run
over this session's own output on 2026-08-21.  **Every finding above the fold was about work this
session had just reported as complete.**  What it changed:

| claim as reported | truth |
|---|---|
| "53 obligations PROVED as a parse" | **43.**  The scan counted 6 generic calculus rules (`SpecCost.seq` etc., which apply `specCostOK` through the `SpecCost` judgment but name no `.prog` block) and 2 PROSE LINES inside docstrings that its `DECL` regex matched because comments were stripped AFTER matching, not before. |
| "§7 closes §V's gap" | **False.**  Retracted in place; see §V and §7 of `MeasAdderGadgets.lean`. |
| "§6 derives gidneyForward's column" | **False**, and §4 already did it properly. |

`scripts/checks/check_specs_parsed.py` now (a) blanks comments before matching, preserving newlines so
`file:line` stays correct, and (b) reports generic RULES in their own tally.  A rule is anything
applying a meaning function whose statement names no `<lane><Unit>Req` — and the INDIRECT shape
(`theorem foo_holds : foo_parsed …`) inherits its target's block, or five real lane obligations get
demoted.

★ THE LESSON, WHICH IS NOT NEW: the two claims that failed were the two most FLATTERING ones, and
both were contradicted by text already in this very file.  ⚠ `lean_minimal_hypotheses` also found a
`removable` binder in `forward_via_the_sequence_rule` — the exact defect the calculus was built to
answer.  Mechanical checks caught what re-reading did not.

⚠ ONE CONFIRMED FINDING IS STILL OPEN AND IS NOT THIS SESSION'S DOING:
`Exercise/programs/Lookup.prog`'s two gadgets declare `q: posBase + posStride*W`, while the spec
block's own `requires` asserts `posBase + posStride*W ≤ ctrl`.  `FormalRV/QParamSpec/Parser.lean:2242` FILES
the wire-bound obligation as a residual instead of throwing (`:2247`), so nothing goes red — but at
the program's call site the deferred obligation `ctrl < posBase + posStride*W` is FALSE at every
`W`-admissible point.  Adjudicate before trusting Lookup's placement residuals.
