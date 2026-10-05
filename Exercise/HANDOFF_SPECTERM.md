# HANDOFF — close all five Exercises **and** vanilla Shor on the QParamSpec design

**Written 2026-08-20.** Read §0 before touching anything. ⚠ This file is a set of **claims with
their evidence named**; where a claim is a claim and not a checked fact it says so. Re-derive
before you rely on it — five "blockers" in this tree turned out to be stale documentation in a
single day (§6).

---

## §-1 ⚠⚠⚠ SESSION UPDATE, 2026-08-20 (LATER) — READ THIS BEFORE §1

**§1's table was WRONG about MeasAdder, and §7's ordering was wrong about what was cheapest.**
Re-derived from the assemblers (`grep -n "GadgetSpec :=" FormalRV/QParamSpec/*.lean`), the open list at
the start of this session was **eight** obligations, not three.

### What LANDED (all verified: `lake build Exercise` **8658 jobs exit 0**; `lake env lean` clean on
every touched file; all three gate scripts green with self-tests firing)

| lane | before | after |
|---|---|---|
| **MeasAdder** | §1 said **CLOSED** — ⚠ it was **NOT** | ✅ **CLOSED.** `measAdderSpecProved : GadgetSpec`, a `def` with zero arguments |
| **Shor `hR`** | **FALSE** (a theorem) | **OPEN** — `R2`/`R3` re-derived over the controlled cell; five refutations retracted |
| **Shor `hRd`** | OPEN, reduced to one membership fact | ✅ **DISCHARGED.** `ShorR.shor_R_depth_holds`, ∀ `dim`, ∀ `W`, ∀ trip |

1. **MeasAdder was never closed.** `MeasAdderAncilla` §8a had WITHDRAWN `measAdder_A_holds` and
   `measAdderSpecProved` on 2026-08-19: `measAdder_A`'s `A2` conditioned on record slot `cb + i`
   while the release of carry `i` writes `cb + (n − 1 − i)`, so the clause was **false**, not
   unproved. §8a's own prescribed one-token fix (option **(a)**, the stronger one) was applied to
   `FormalRV/QParamSpec/MeasAdder.lean`; `measAdder_A2_holds` discharges it verbatim, exactly as
   predicted, and §8b restores both deliverables unchanged.
2. **Shor's `R` column: the fault moved SPEC-side and has been repaired there.**
   `FormalRV/QParamSpec/Shor.lean` §6 now carries `modMulCnot bits := 44·bits² + 15·bits` and
   `modMulToffoliCtrl bits := 6·modMulToffoli bits + modMulCnot bits`. ★ **Neither constant is
   fitted** — both are read off `Exercise/programs/Shor.prog`'s gadget tree by the SAME walk that
   yields `modMulToffoli`'s `16·bits²` (the table is in `modMulCnot`'s docstring), and that
   agreement is the evidence.
   ⚠ **`R3` COULD NOT BE RESTORED AS AN EQUALITY, AND THE REASON IS STRUCTURAL.** `shor_R_count` is
   `∀ env` with only `0 < m ∧ 0 < bits` — **it does not receive `W`** — so `cAddModN`'s
   `if not c = 0` guard is LIVE at `a = 0` and `N ∈ {0,1}`, where `rot` drops (measured: 7778 and 2
   against 15554). `R3` is now a SANDWICH: `iqftRot m ≤ rot ≤ 36·m·modMulToffoli bits + iqftRot m`.
   The upper bound is TIGHT (`rot = 36·(CCX leaves)` exactly, verified at `bits` 1–7).
   ⇒ `shor_R_holds_is_false`, `ShorR.hR_slot_is_false`,
   `ShorR.shorSpec_structuralSlotsFilled_is_unfillable`, `ShorNF4.shorSpec_fifth_slot_is_unfillable`
   and `ShorNF4.no_shorSpec_can_be_assembled` are **all retracted**. The refuting numbers survive as
   `FormalRV.QParamSpec.shor_R_count_uncontrolled_is_false`.
   ⚠⚠ **`shor_R_holds` IS UNPROVED.** Retracting a refutation is not a proof. Evidence of
   satisfiability only: `shor_R_count_controlled_holds_at_pin` (one kernel `rfl`) and §11's
   4 320-environment sweep, which deliberately includes the degenerate corners.
3. **`hRd` closed by pushing §4's kernel-`rfl` peel five layers deeper** — through
   `encodeAdapter ⨾ embed bits (…)`, the `for 0 ≤ w < bits`, `cAddModN`'s guard, and the
   five-statement right spine, to `Shor.prog:60`'s `CX(ctrl, flag)` with `flag = 1`. Every
   sub-circuit is an existentially bound variable pinned by the equation — **no `Circ` is written
   out**. The arithmetic obligation is `W3` (coprimality ⇒ no power of `a` is `0 mod N`), and the
   modulus bound needs **`W3` + `W6`**, not `W2` (`ShorR.modulus_ge_two`).

### ★★★ §-1b THE `KZ` CALCULUS NOW HAS A `.ctrl` RULE — and that unblocks Shor's `A2` **and** `hN`

⚠ **A PROPOSED ROUTE WAS DISCARDED AS A SECOND RAIL.** An earlier draft of this handoff said Shor's
`hN` needed a *"`unitaryFrag → comUnitary` prefix bridge"*. That would have been a second way to give
the prefix a meaning, and the owner rejected it. **It is not needed.** The canonical machinery is the
`ZeroAt`/`PZ`/`KZ` calculus that Grover and MeasAdder already ride, and the reason it could not reach
Shor was one missing rule, not a missing semantics.

**WHY `KZ` HAD NO `.ctrl` RULE, AND WHY IT NOW DOES.** `Circ.toBaseCom`'s general `.ctrl` arm lowers
the body and hands it to `Com.control?`, which **rebuilds every `embedU` leaf**. `PZ` — *"preserves
`ZeroAt`"* — says nothing about leaves, so it cannot survive that rebuild. `GroverAncilla` §2.3 adds
the one-notch-stronger **`FreshC`** (every leaf `is_fresh` at `q`, every measurement wire `≠ q`),
with `pz_of_freshC` as the arrow back down into the existing calculus. ★ The hard step is REUSE:
`Core/ControlCompile.support_control_subset` is already *"the compiler adds only the control wire"*
and `not_mem_support_iff_is_fresh` is already its bridge — `freshC_control?` is those two composed.

⚠ **NOT a new semantics, not a new rail, not a new elaboration route.** `FreshC` is a syntactic
predicate on the SAME `BaseCom` the SAME `c_eval` runs. Landed and `#verify_clean`-ACCEPTed:
`FreshC`, `pz_of_freshC`, `freshC_control?`, `KF`, `kz_of_kf`, `kf_{skip,X,H,Rz,CX,seq,embed}`,
`kf_ctrl_general`, `kf_ctrl_Rz`, `kz_ctrl_Rz`.
⚠ **`kf_ctrl_Rz` must stay BEFORE `kf_ctrl_general`**, mirroring `toBaseCom`'s arm order
(`GateLangLower.lean:133` precedes `:178`) — `qftInv`'s rungs are `.ctrl _ (.Rz _ _)` and their
control IS a phase wire, so routing them through `Com.control?` would make the side conditions false.

★ **AND `Com.control?` ADEQUACY IS NOT NEEDED.** The open obligation
(`GateLangLower.lean:162-177`) is *"the compiled term MEANS the controlled channel"*. This route
needs only *"the compiled term does not touch wire `q`"*, which `freshC_control?` proves outright.

**THE ROUTE TO `shor_A`'s A2 AND `hN`, fully mapped, canonical-rail only.** One theorem gives both:
*after the program lowers, every phase wire `w < m` is at `|0⟩`, for every ρ clean on the record band.*
That is exactly `CZc dim w (rec+m+w) …` (`MeasAdderAncilla.lean:343`), and:
1. `⨾` is `infixr` (`GateLang.lean:477`), so `shor = nparH ⨾ (modexp ⨾ (qftInv ⨾ measurePhase))`
   and the band splits off by **three left-peels** with `cz_seq_right` (`MeasAdderAncilla.lean:349`).
   No re-association lemma is needed.
2. The release band: `cz_unrollAsc` (`MeasAdderAncilla.lean:363`) is ALREADY stated for the
   "one distinguished trip, `KZ` before, `KZ` after" shape. The cell fact is the **H-free,
   `Pc = cskip`** restatement of `zeroAt_release_into` — all six projector helpers
   (`projAt_conj_comm/_conj_proj/_self/_kill`, `proj_true_X`, `proj_false_X`) reuse VERBATIM; the
   `h1` and `hfix` lines simply drop out.
3. The three prefix stages are pure freshness at `q = rec+m+w`: `W`'s `m + (4·bits+3) ≤ rec` puts
   that wire above every qubit the program touches. ⚠ **No diagonality argument is needed** — Grover
   needed `kz_mcz_call` only because its wire sat INSIDE the block; Shor's does not.
4. `hN` then falls out with `ρ := pureOf dim f`, `f 0 = true`, `f` zero on the record band:
   output is `ZeroAt` at 0, input is not. ⚠ Use a ρ OTHER than `shorInputRho`, which has
   `f 0 = false` — `N_moves` is `∃ ρ`, so that is legal.

**Rules still owed** (each a copy of an existing 5-line shape): `kz_CCX` at general `off`
(generalise `MeasAdderAncilla.lean:451`'s `kzCCX` from `0`), `kz_unrollHead` and `kz_downFrom`
(copy `ShorStructure.lean:250/261`'s `GA_unrollHead`/`GA_downFrom`), and `kz_elab_ite_*`
(`MeasAdderAncilla.lean:468/475` are `private`; re-derive from `Core/Ledger.elab_ite_any`).
Plus ONE arithmetic obligation — `leafWires_toBaseCom_lt`, bounding a `GA` body's lowered leaves by
`off + wireBound`. That is a `Nat` bound, not a semantic one, and it is the only genuinely new
content in the whole route.

### §-1c ★★★ THE SPEC LANGUAGE EXISTS NOW — and it reads the WHOLE corpus, not just Exercise

Owner, 2026-08-20: *"there should just be a unique interpreter for the Specification language"*, and
*"all spec, all program in the entire project must be defined in `.prog` files … Exercises are just
the beginning."*

**Five layers, all building, `lake build Exercise` unchanged at 8658 jobs:**

| layer | file | what it is |
|---|---|---|
| 1 | `FormalRV/QParamSpec/QParamExpr.lean` | §1's numeric tower (`SExpr`, ℕ⊆ℤ⊆ℝ⊆ℂ, EXACT) and §2's logic (`SProp'`) |
| 2 | `FormalRV/QParamSpec/QParamAst.lean` | §6 bands/writers/kets, §7's five surface lines |
| 3 | `FormalRV/QParamSpec/QParamParser.lean` | the parser + the whole-file harness |
| 5 | `FormalRV/QParamSpec/QParamFromProg.lean` | `qparmspec_def` — the parse AS A LEAN CONSTANT |

**Measured coverage — the whole `QParamSpec/` corpus, which already spans the project:**

```
01_primer  12 specs    10_DJ       1     20_Grover  8     30_MeasAdder 13
40_Lookup   3          50_Shor    26     60_GE2021 20     70_Gidney2025 27
                       8/8 files · 110/110 spec blocks · 280 defines → 254 folded
```
183/183 distinct kets · 98/98 resource blocks · 90/90 `requires` · 14/14 `outcomes`.
⇒ **GE2021 and Gidney2025 already parse.** The language is not Exercise-scoped; the binding is.

★ **`GExpr` COULD NOT BE EXTENDED** — `GExpr.eval : … → Nat`, so `-` is ℕ-monus and `/` is floor,
which is precisely the defect class §1 exists to kill. `sub_is_exact` and `div_ne_fdiv`
(`QParamExpr` §V) are the compiled difference.

★ **WHY `holds` IS STRUCTURAL, AND WHY THAT NEARLY WENT WRONG.** Proposition-valued `define`s
(`Order`, `BasicSetting`, … 8 in the corpus) were first given an interpreter arm, `SProp'.papp`.
That arm looks a body up and recurses into it, which makes `holds` WELL-FOUNDED — and a
well-founded `holds` **does not reduce definitionally**, so `obtain ⟨h₁,…,h₅⟩ := hw` fails on every
parsed precondition and no `_eq` pin can be `Iff.rfl`. Measured, not guessed. `papp` is deleted and
prop-`define`s are EXPANDED BY THE PARSER, exactly as §5 already expands numeric ones.
⚠ Anyone re-adding a `papp`-shaped arm re-breaks every consumer in the tree.

★ Two more non-obvious requirements, both found by running the thing:
* `CmpOp.rel` must be `@[reducible]` — `omega` unfolds only reducible definitions.
* `toI_natCast` must be `@[simp]` — otherwise a literal does not survive the ℂ boundary and
  `0 < n` reaches `omega` as `⟨opaque⟩ < ⟨opaque⟩`.

**VERIFIED END TO END, against the SHIPPED `Exercise/programs/DJ.prog`:**
```lean
qparmspec_def djReq from "Exercise/programs/DJ.prog" for "program"
example (h : djW' dim env) : 1 ≤ toI (evalF … (.var "n")) := by
  obtain ⟨h1, -, -, -, -⟩ := h
  simp only [SProp'.holds, CmpOp.rel, SExpr.evalF, toI_natCast] at h1 ⊢
  omega
```

### ⚠⚠ WHAT DELETING THE LEGACY SPEC PARSER ACTUALLY COSTS

Two spec interpreters are live (`SProp.holdsIn` over `GExpr`; `SProp'.holds` over `SExpr`). That is
a rule violation and is transitional ONLY. The deletion is blocked on one real cost, not on code:

⚠ **THE FIVE `_eq` PINS ARE `Iff.rfl` TODAY AND CANNOT REMAIN SO.** `GExpr.eval (.lit n)` IS the ℕ
literal; the new route goes ℕ → ℂ → ℤ. So each pin needs the four-lemma `simp only` set above, and
every downstream `obtain` re-derives its hypothesis shapes. That is trap #2 (§5) at five lanes.

**Order of work — the only sequence that keeps the tree buildable:**
1. Convert `Exercise/programs/MeasAdder.prog` (`·`→`*`) and `Shor.prog` (` mod `→` % `).
   ⚠ COUPLED: the legacy parser reads those same lines, so step 3 must land simultaneously.
2. Repoint the five lanes to `qparmspec_def`, re-proving each `_eq`.
3. `FormalRV/QParamSpec/Parser.lean` stops reading `spec` blocks; delete `SProp`, `SProp.holdsIn`, `SpecDecl`,
   `spec_def`, `specLinesNotYet`.
4. THEN the same move outward — `FormalRV/Audit` (398 files), `ProgramAdapters` (374), `Arithmetic`
   (247), `QFT` (40). Their specs are already written, in `60_GE2021.prog` and `70_Gidney2025.prog`.

⚠ STILL MISSING: the §9 PROGRAM sublanguage reader (surveyed — 9 statement forms, 308 calls, 221
gates, alphabet `X CX CCX H CZ Rz Z`). `FormalRV/QParamSpec/Parser.lean` reads programs and is NOT duplicated,
so this is a merge, not a second parser — but until it lands, `.prog` files are parsed for their
specs by one reader and their programs by another.

### The open list, re-derived — **five** obligations, in cost order

| # | obligation | state |
|---|---|---|
| 1 | Shor `hN : shor_N_moves_holds` | OPEN. Two routes mapped. **Route 1** (~40 lines, conditional on `S`): three of four lanes closed theirs from `S`; run `ShorNF4.shor_S_cskip_iff` backwards against `shor_W_excludes_the_degenerate_base`. **Route 2** (unconditional, ~3 lemmas): kill a coherence `\|x⟩⟨y\|` differing only at record wire `rec + m`. ⚠ Route 2 needs a `unitaryFrag → comUnitary` bridge for the prefix — **it does not exist**. |
| 2 | Lookup `hRdepth` | OPEN. ⚠⚠ **THE DOCUMENTED BLOCKER IS REFUTED AND A NEW ONE IS MEASURED** — see below. |
| 3 | Shor `hA : shor_A_holds` | OPEN. `A2` (phase band) tractable via MeasAdder's release shape. **`A1` has no route**: it needs `BasisAct … id` for the modexp cell, i.e. `modMulMCP`'s compute/uncompute correctness, which is downstream of `Com.control?`'s ADEQUACY (`ShorR` §5 item 3 — still open). ⚠ Grover's `KZ` freshness half is **useless** here: every wire in both bands is touched. |
| 4 | Shor `hR : shor_R_holds` | OPEN (was FALSE). Needs a parametric fold over `shorCE`: stage-split (a `rfl`), `qftInv`'s double sum ∀ `m`, and a per-cell bound through the `iteE` guards. |
| 5 | Lookup `hS` | OPEN — the one genuinely-new-mathematics item, and it is bigger than recorded. |

### ⚠⚠ THREE MORE DOCUMENTED CLAIMS REFUTED THIS SESSION (add to §6's table)

| the claim | the truth |
|---|---|
| §1: *"MeasAdder — **CLOSED**"* | It was not. `measAdder_A_holds` had been WITHDRAWN the previous day and §1 never learned. **Now** closed. |
| `LookupResource.lean:63-72`: Lookup depth *"must simulate `Array.modify` at SYMBOLIC indices … nothing in this file's algebra reaches it"* | **FALSE.** `Layering.Serial` does the `Array` simulation once and for all (`RippleInv`, `stepSched_ripple_toff/cliff`, `foldl_stepSched_ripple`, `layerWidthsOf_ripple`). Lookup needs **zero** `Array` reasoning. **But the real blocker is worse:** `Ripple` compares only CONSECUTIVE TAGGED ops, and at `d ≥ 4` Lookup's dependency is carried **through Cliffords** — tagged #8 `[5,0,4]` and #9 `[7,2,6]` are DISJOINT, with an unbroken Clifford chain `[5,4] → [6,5] → [7,6] → [7,2,19]` between them. ⇒ `Ripple` is **FALSE for Lookup at every `d ≥ 4`**; the `#guard`s only cover `d ≤ 3`, which is why nobody noticed. **One new rung is owed in `Layering.Serial`** (a Clifford that shares an in-range wire with the frontier RE-FRONTS it) — a 4th rung on the same rail, not a fifth walk. |
| The memory-index claim *"PAIR RAIL CLOSED PER-PRIME"* | **REFUTED.** `PerPrimeRecordChannel.lean`'s own header says *"THE PER-PRIME BODY HAS A **DIAGONAL** CHANNEL"*; it contains zero `outerOf`. The naming collision between "record rail" and "pair rail" in this tree's prose is itself the stale-docstring hazard. |

### ★ Lookup `hS` is BIGGER than §4.1 says — the load-bearing gap, named

`RecordFragment` (the record-aware rail) contains **zero `outerOf`**: `rMass` is a sum of `pureOf`s,
so the API **cannot even state** a coherence claim. `CircPairRail` (the pair rail) has `outerOf`,
`superOf`, `dRev_superposition` and `cif_pair_channel` — but no records. **The two have never met**,
and joining them is not a fold of existing lemmas: `pair_of_diag_and_conj` needs `hconj` (channel =
conjugation by ONE matrix), which a `Com.meas` node structurally lacks. `CircPairRail.lean:1076-1078`
names the missing object exactly: *"pair lemmas for a guard on a wire OTHER than the measured one,
which this file does not have."* Every pair-strength release in the tree is at the alias `s = q`;
`lookupS_recorded` lives entirely at `s ≠ q`. Three further independent gaps: the uniform weight
`2^−(2^d−1)` at `d ≥ 2` (unproved and unmeasured, by `Lookup.lean:685-689`'s own admission), the
`elabAt`/∀-`d` obstruction, and the fact that the ancilla-clean side condition does not transfer.
⚠ `qromXCoh_channel_parametric`'s docstring is — unusually for this tree — **accurate**: right
∀-superposition strength, but its release is at the aliased slot (`measANDUncompute` measures `c`
and resets `c`), so it concludes a rank-preserving unitary conjugation. Importing it prices a
different circuit. Do not.

### ⚠ Also stale, found and not fixed
`ShorNF4.lean:44-45` cites `shor_W_inhabited` at *"`dim = 39`"*; the theorem says **47**
(`rec + m + m = 47 ≤ dim`, so 39 violates `W4`). `DepthOne.lean:549` cites `depth_of_width` at
*"`Grover.lean:3839`"*; it is at **4188**.

---

## §0 THE FOUR RULES. THEY ARE NOT NEGOTIABLE AND THEY OUTRANK CONVENIENCE

**R1 — ONE CANONICAL PROOF PATH.** Owner: *"Only ONE proof path / semantics is allowed. If among
the other paths there is something good or necessary, it should be MERGED INTO the single canonical
path, INSTEAD OF A NEW PATH. NO TWO RAILS."*

```
                Circ (parametric)
                      │  elab = Circ.instantiate / elabAt / pevalAt   ← STRUCTURE ONLY, shared
                      ▼
                Circ (ground)
          ╱                          ╲
  toBaseCom → BaseCom → c_eval        RESOURCE analyses (costN?/costSymN, wires, Layering)
      = the CORRECTNESS rail              = the RESOURCE rail
```
Two concerns, one rail each, independent below `elab`. A theorem about a program is stated about
`lower (elab p)`. **No function from `Circ` directly to anything quantum.**
⚠ If the path cannot express what you need, **EXTEND THE PATH** — do not fork it.

**R2 — ONE SEMANTIC FOR QParamSpec.** The spec language is data + exactly one interpreter. Its single
home is [`FormalRV/QParamSpec/Core/SpecAst.lean`](Core/SpecAst.lean) — read its **§0 locator map** (every part
of the language and its one home) and **§0.1** (rule 0 plus the five accumulate-don't-duplicate
rules). `SProp.holdsIn` is the ONLY function from `SProp` to `Prop`. There is no `holdsAt`, no
`holds'`, no per-lane unfolding set.

**R3 — NO NEW SPEC SYNTAX WITHOUT THE OWNER'S APPROVAL.** Owner, 2026-08-20: *"never ever add new
spec syntax unless I approve. You are only allowed to use existing specTerm framework."* Forbidden:
a new `SProp` or `GExpr` constructor (including unbounded `∀`/`∃`, an array-LENGTH operator, exact
`-`/`/`), a new surface keyword or `.prog` line form, **or a new `Err` case that ADMITS what was
previously refused — loosening a refusal IS a syntax change.**
★ The correct response to *"the language cannot say this"* is **STOP AND ASK** — not to add a
constructor, and **not to smuggle the content in as a Lean-side conjunct beside the parsed clause.**

**R4 — ★★ MOST OF THE REMAINING WORK IS REUSE, NOT NEW MATHEMATICS.** See §3. This is the single
most important estimate in this document. Every obligation closed on 2026-08-20 was closed by
copying an existing proof shape or by finding a lemma already in the tree. Two agents nearly
re-proved facts that were already present.

---

## §1 WHERE THINGS STAND — verified, with the check that verified them

Commits on `refactor/vanilla-shor-program-layer`: `73ebb8af`, `b1e3e4bd`, `bbf37297`, `e81a87eb`.

### The transplant axis — DONE for `requires`
All five lanes source their precondition from their own `.prog` file. No lane defines one in Lean.

| lane | `W` is now | pinned by |
|---|---|---|
| DJ | `dj_requires.holds dim env []` | `dj_W_eq := Iff.rfl` |
| MeasAdder | `measAdder_requires.holds dim env []` | `measAdder_W_eq := Iff.rfl` |
| Grover | `grover_requires.holds dim (groverEnv …) []` | `GroverW_eq := Iff.rfl` |
| Lookup | 8 of 9 clauses parsed | `LookupW_eq := Iff.rfl` |
| Shor | parsed + `W5` glue | `shor_requires_eq := Iff.rfl`, `shor_W_eq` a genuine `↔` |

`structure GroverW` and `structure LookupW` are gone; their field names survive as **theorems at
bare-variable types**, which is why downstream proofs barely moved (§5, the accessor trick).

### The proof axis
| lane | state |
|---|---|
| DJ | **CLOSED** — inhabited `GadgetSpec`, no hypotheses |
| MeasAdder | **CLOSED** |
| Grover | **CLOSED 2026-08-20** — `groverSpecFull`, a `def` with zero arguments |
| Lookup | **2 open** — `S` (see §4.1) and `R_depth` (§4.2). `R` closed ∀`d` ∀`tbl` |
| Shor | **blocked on the cost model** (§4.3) |

### Verification commands (BOTH are needed — see §5)
```
lake build Exercise                 # import correctness; REPLAYS stale .prog definitions
lake env lean FormalRV/QParamSpec/X.lean  # .prog freshness;    reads STALE OLEANS for imports
python scripts/checks/check_one_grammar.py      # 1 parser, 1 printer, no legacy spellings
python scripts/checks/check_spec_one_home.py    # 1 SProp, 1 interpreter, 1 spec parser/printer/spec_def
python scripts/checks/check_prog_sole_source.py # no Lean-side program definition
```
Last full run: `lake build Exercise` **8658 jobs, exit 0, 0 errors, 0 sorry, 0 REJECT**; all three
gates green with their self-tests firing.

---

## §2 THE QParamSpec ARCHITECTURE — how a spec gets from a file into a `Prop`

A spec "parsed, not defined in Lean" means **spec AST as DATA + `ToExpr` reflection + ONE fixed
interpreter** — exactly as `Circ` is data and `toBaseCom ∘ c_eval` is its one semantics. A parser
emitting `Prop` directly would need raw `Expr` surgery, which this tree does nowhere.

```
  Exercise/programs/X.prog          the SOLE source of both program and spec
        │  FormalRV/QParamSpec/Parser.lean     ONE parseFile.  Spec parsing lives INSIDE it.
        ▼
  ProgFile { program : Circ , specs : List SpecDecl , defines , params , arrays }
        │  FormalRV/QParamSpec/FromProg.lean   ToExpr + `prog_def` / `spec_def`  (addAndCompile)
        ▼
  Lean constants        `FormalRV.QParamSpec.Programs.shor : Circ`   `shor_requires : SProp`
        │  FormalRV/QParamSpec/Core/SpecAst.lean §3   THE ONE INTERPRETER
        ▼
  Prop                  `SProp.holds dim env aenv p`
```
* **Arithmetic is `GExpr`, reused** — there is no `SExpr`. ⚠ `GExpr.sub` is ℕ-monus and `GExpr.div`
  is floor, so `SProp` is faithful to the surface grammar only on the fragment mentioning neither.
  Closing that is a numeric-tower change (ℤ/ℝ) and needs owner approval under R3.
* `define` is **non-recursive and expanded by the parser** at each call site, capture-avoiding.
  So it adds no `SProp` constructor. Recursive `define` is REFUSED by name.
* The surface grammar is [`FormalRV/QParamSpec/QParam/00_GRAMMAR.md`](../QParamSpec/00_GRAMMAR.md). `QParamSpec/*.prog` are
  the **design corpus**, not the shipped programs; `Exercise/programs/*.prog` are what builds.
  ⚠ They have diverged and reconciling them is unfinished work (§4.5).

---

## §3 ★★ WHAT TO REUSE — read this before writing a single proof

**Every obligation closed on 2026-08-20 was closed by reuse.** Assume yours can be too, and spend
your first hour searching rather than proving. Concretely, on that one day:

* `grover_R_count_symbolic` was recorded FALSE at three prose sites. It was TRUE, and it was proved
  by **copying MeasAdder §R3's shape and importing DJ's two fold lemmas** — no new cost calculus.
* `shor_bounded_order_residual`'s docstring said *"this tree does not have it"*. `Order_r_lt_N`
  (`ShorStatesAndHeadlineStatements.lean:118`) had been proved 2026-05-23 and is **strictly
  stronger**. A pigeonhole argument was drafted and thrown away.
* `Lookup`'s `R_holds` reused `DJ.foldl_guard_cost` / `DJ.cost_add_eq` rather than re-deriving them,
  and `Lookup.lean` §11's prescribed fix (a new `Circ` constructor) proved **unnecessary**.

**The reuse map — where to look first:**

| you need | precedent | file |
|---|---|---|
| a resource `R_count` obligation | DJ `dj_R_holds`; MeasAdder §R3; ★ Grover `grover_R_holds` (freshest) | `Spec/DJ.lean`, `Spec/MeasAdderResource.lean`, `Spec/GroverSClose.lean` §8 |
| cost folds over loops/guards | `DJ.foldl_const_cliff`, `DJ.foldl_guard_cost`, `DJ.cost_add_eq` | `Spec/DJ.lean` |
| a `pevalAt` convergence argument | `Reach` / `ConvC` algebra (early-stop fixpoint) | `Spec/LookupResource.lean` §2 |
| an induction over a RECURSIVE gadget | `seg_ConvC` (R rail) mirrors `segCall_OKb` (elab rail) | `Spec/LookupResource.lean` §3, `Spec/LookupStructure.lean` |
| order-finding / number theory | `Order_r_lt_N`, `Nat.pow_totient_mod_eq_one`, the whole `MainAlgorithm/` tree | `FormalRV/Shor/MainAlgorithm/` |
| modexp cost facts | `ExJK_ModExp` — ⚠ documented as "RED at HEAD", **it builds clean**, 2011 jobs, 42 ACCEPT | `FormalRV/QParam/ExJK_ModExp.lean` |
| a coherent QROM channel ∀α | `qromXCoh_channel_parametric` — ⚠ right STRENGTH, wrong SHAPE (§4.1) | `.../GE2021/QROM/CoherentReader.lean:389` |
| record-aware density folds | `dSemR`, `rMass`, `dFragR`, `dSafeR` (14/18 `Circ` arms) | `.../BaseCom/RecordFragment.lean` |
| ASAP depth / layer width | ★ THE canonical walk, one extractor, metric as a parameter | `FormalRV/QParam/Layering.lean` §5 |

⚠ **ASAP DEPTH EXISTED FOUR TIMES** with three schedulers before it was merged. `Layering.lean` §5
is now the one rail (`tickOf`/`readyAfter`/`asapFrom`/`asapDepth`/`circDepth?`), and `toffoliDepth`
vs `circDepth?` are **two readings of ONE walk**. Do not add a fifth. `ExE.circLayerDepth` is a
proved-divergent offender — do not bridge to it.

---

## §4 THE REMAINING OBLIGATIONS, and what is known about each

### 4.1 Lookup `S` — statement CORRECTED, proof OPEN
`lookupSpec.S` is now `lookupS_recorded`. The old `lookupS` was **FALSE of the shipped program**
(structurally: `2^d − 1` measurements, one index space ⇒ rank ≥ 2 on the record band, while
`lookupS` demanded rank-one). It survives only as the target of four refutations.
⚠ Correcting it **removed a vacuity**: `lookup_A_holds_of_S` had been discharging `A_holds` off an
uninhabited hypothesis.
**The one missing object is named:** an off-diagonal (pair-strength) analogue of
`RecordFragment.rMass`/`dSemR` — a `dFragR` fold carrying `outerOf g h`, not only `pureOf g`.
⚠ `qromXCoh_channel_parametric` has the right ∀-superposition strength but concludes a **unitary
conjugation** (rank-preserving) because its release is at the ALIASED slot; importing it would
price a different circuit. Do not.
★ Non-vacuity is guarded: `lookupS_recorded_fails_at_the_old_lowering` refutes the corrected line at
`(1, demoTbl)`, an index where `lookupW_is_inhabited` holds.
⚠⚠ **THE `d = 0` TRAP.** `LookupW` carries `hd : 1 ≤ d`, so `lookupW 0 tbl dim env` is EMPTY and the
`S` obligation is *vacuously* inhabited at `d = 0`. An inhabited Lookup `GadgetSpec` obtained there
is worth NOTHING. Proved: `lookup_S_at_d_zero_is_vacuous`, `lookupW_at_d_zero_is_empty`.

### 4.2 Lookup `R_depth` — OPEN, and it is a scheduler induction
Not a missing lemma and not a false statement. `lookupRdepth` goes through `elabAt` (not `pevalAt`),
so its object is a GROUND circuit with the leaf loop unrolled `W` times, and `Layering.layerWidths`
runs an ASAP scheduler over an `Array Nat` sized `Circ.wireBound + 1`, doing `Array.modify` at
∀-quantified wire indices, through a `2^d`-node tree. DJ's `dj_R_depth` is **not** a precedent — it
is on `pevalAt` with `circDepth` over a linear chain.

### 4.3 Shor `R` — the cost model, not the program
`shor_R_holds` asks `∃ ce, costSym (pevalAt … shor) = some ce ∧ …`. It was FALSE because
`costSymN`'s `.ctrl` arm over a `CCX` asks `xCtrlCost 3 = none`.
⚠ **THE PROGRAM IS INNOCENT.** `xCtrlCost`'s docstring pins it to `Gate.ctrlBy`'s domain, and
`Gate.ctrlBy` **left the correctness rail on 2026-08-13** — `toBaseCom` lowers the body then applies
`Com.control?` per leaf over `{R, CNOT}`, which IS closed under one control. Four compiled facts on
`ctrl c (CCX x y z)`: `toGate?` none (dead rail) · **`toBaseCom` isSome** (live rail) · `cost?` none
· `costSym` none. ⇒ the resource walk is OVER-EAGER.
`shor_lowers_holds` is NOT endangered.
**Owner has approved the fix and chosen the decomposition: price what `Com.control?` EMITS.**
⚠⚠ Do NOT price `Descent/CtrlElim.lean`'s `ctrlOne`/`R_CtrlCCX` 3-CCX form — `toBaseCom` does not
call it, and costing one decomposition while lowering through another re-creates the two-rail
failure inside the cost model.
The target is the INCLUSION `CostTotalOnLowerable` (lowerable ⇒ costable), never an equality:
`Com.control?` refuses when the control lies in a leaf's support, and `costSymN` takes no env so it
cannot express that test. That side condition is a `W`-level obligation.
⚠ `costN?` and `costSymN` MUST stay arm-for-arm identical — `costSymN_sound` holds only because
they are.

#### ★ DONE 2026-08-20 — the cost model now prices what `Com.control?` emits
`xCtrlCost` is **TOTAL**. New in `GateLang.lean` §9a:
```lean
def ctrlBlocks : Nat → Nat × Nat → Nat × Nat   -- (r,x) ↦ (4r+9x, 2r+6x), k times
def blocksCost : Nat × Nat → Cost              -- {t := 7x, toff := x, cliff := 2r, rot := 4r}
def xCtrlCost  | 0 | 1 => {cliff:=1} | n+2 => some (blocksCost (ctrlBlocks n (0,1)))
def hCtrlCost , rzCtrlCost                     -- the .H and .Rz arms, likewise total
```
One control maps leaf censuses by `M = [[4,9],[2,6]]` (eigenvalue ≈ **9.36× per control**), because
`control (app1 R) = controlled_R` (4 `app1` + 2 `app2`) and `control (app2 CNOT) = CCX` (9 + 6).
★ `xCtrlCost 2` is now the `k = 0` INSTANCE of the recursion, not a special case — `xCtrlCost_two`
is `rfl` at the frozen `{t := 7, toff := 1}`. That is the structural evidence the new formula
*extends* the old rather than replacing it.

★★ **`cost_is_total_on_lowerable` IS NOW A THEOREM** (`FormalRV/QParamSpec/Norm.lean` §1b.3) — a term the
compiler accepts has a cost. It replaces `cost_is_not_total_on_lowerable`,
`controlled_toffoli_refutes_CostTotalOnLowerable` and `shor_R_blocker_is_the_cost_model` in one.
The bridge is `measFree_of_control?`: the two refusals the cost walk keeps (`.measure`/`.cif` above
depth 0) are the two the LOWERING keeps.

⚠ **NO PREVIOUSLY-`some` COST MOVED.** Pure `none → some` widening at three leaf arms; every
combinator is monotone. `expanded_gOnePrime_cost`, the `GidneyPrograms` census, GE2021 / Gidney2025
/ CainXu / FTQ-VM traces all byte-identical.
⚠ **BUT DEPTH NUMBERS DID.** `Layering.supportsOf = (opSupports …).getD []` returned `[]` ⇒ depth 0
for any program with a controlled Toffoli. Those are now real. **Any depth number previously read
off such a program was a claim about an untraversed circuit** — this closes the
`supportsof-getd-makes-every-depth-claim-refusal-satisfiable` vacuity on shipped lanes.
DJ/Grover/Lookup/MeasAdder are unaffected (already `isSome`).
⚠ `Layering.opSupports` is a **THIRD paired walk** and moved in lockstep — precedent: the
2026-08-17 `.inv` widening moved all three together. `GroverDepth.opSupports_reverse` was NARROWED
to `ctrls = []`; the `∀ ctrls` form is FALSE and the counterexample is in its docstring.
⚠ Declared approximation: a `controlled_R` block is charged uniformly `{cliff := 2, rot := 4}`.
Two of its four `app1`s are `R θ φ λ` with `θ ≠ 0`, which `rzCost` cannot classify. Over-charges
`rot`, under-charges `cliff` on `H`/`X`/`S` leaves.

#### ⚠⚠ `shor_R_holds` DID NOT CLOSE — AND THE BLOCKER IS NOW THE SPEC'S
The `∃ ce` conjunct is satisfied; `shor_R_count` is REACHED for the first time, and fails at a
`W`-admitted point `m = bits = 3, N = 15, a = 2, ainv = 8`:

| clause | wants | is | |
|---|---|---|---|
| R1 `meas = m` | 3 | 3 | ✅ |
| R2 `toff ≤ m·16·bits²` | ≤ 432 | **3675** | ❌ 8.5× |
| R3 `rot = (m−1)(m−2)` | 2 | **15554** | ❌ |
| R4 `2(m−1) ≤ t` | ≥ 4 | 25729 | ✅ |

`shor_R_holds_is_false` SURVIVES with an entirely new proof — it now dies at R2, not at `∃ ce`,
backed by three kernel `rfl`s. **R2/R3 are closed forms for the UNCONTROLLED multiplier**
(`modMulToffoli bits = 16·bits²` is exactly right for that cell — its census guards still pass) —
a correct count of a different circuit. R3 is worse than a constant factor: it asserts the
arithmetic contributes NO rotations, but every `controlled_R` block carries four, so a controlled
Clifford+T circuit is no longer Clifford+T.
⇒ **NEXT ACTION: re-derive R2 and R3 over the CONTROLLED cell.** That is a spec change and was
deliberately not made. `shorSpec` remains uninhabitable; `ShorNF4`'s two theorems survive.

### 4.4 Shor's other slots
`shorSpec_structuralSlotsFilled (hBridge) (hA) (hR) (hRd) (hN)` — re-derive from the assembler's
argument list, never from a ledger. `hN` is discharged (`ShorNF4.shor_N_refuted_holds`); the
`OF_post`-uninhabitability note is **STALE**, closed 2026-08-16.

### 4.5 The transplant is only done for `requires`
`assumes` / `ensures` / `outcomes` / `resource` are still Lean-side. Extending the surface to them
needs a STATE layer, which is where `GExpr`'s ℕ-monus and floor division collide with the grammar's
exact numeric tower — **an owner decision under R3, not an agent decision.**
Also unreconciled: `QParamSpec/*.prog` versus `Exercise/programs/*.prog`.

---

## §5 TRAPS THAT HAVE ALREADY COST TIME

1. ⚠⚠ **`lake env lean` READS STALE OLEANS FOR IMPORTS.** A `ParserCheck` run printed the OLD
   refusal message off a stale `Parser` olean. The two checks are COMPLEMENTARY: `lake build` gives
   import correctness but REPLAYS stale `.prog`-derived definitions; `lake env lean` gives `.prog`
   freshness but stale oleans. **Use both.** After editing an import, `lake build` it before any
   downstream `lake env lean` green means anything. Report JOB COUNTS — a fast green is a replay.
2. ★ **THE ACCESSOR TRICK — use it on every lane.** `obtain ⟨…⟩ := hw` takes hypothesis types from
   the WHNF of the parsed precondition, which names `GExpr.eval (("dim",dim)::env) …`. Defeq, but
   `omega` matches atoms SYNTACTICALLY. Keep the old field names as **theorems at bare-variable
   types** projecting through `(…_eq _ _).mp`: Grover paid 6 sites and left ~25 consumers untouched;
   MeasAdder, lacking the indirection, paid 18 — **four of them in the `.mpr` direction**, because
   construction sites break too.
3. ⚠ **A hand-written `Circ` term is legal IFF PINNED to the canonical source by `rfl`.**
   GOOD: `groverProg := FormalRV.QParamSpec.Programs.grover`; `segCohE_defines : ∃ g, lookupGenv.find … ∧
   g.body.substE … = segBodyE … := ⟨_, rfl, rfl⟩`; `lookupProgOLD` (a deliberate counterfactual).
   BAD: `modexpCellUncontrolled` — a MODIFIED circuit an obligation was stated over. It priced
   `toff ≤ 16·bits²`, the count for an UNCONTROLLED multiplier, while the program runs it under
   `ctrl j`. ⚠ `check_prog_sole_source.py` does NOT catch this; it guards only five names.
4. `spec_def` cannot carry a `/-- … -/` docstring — use `/-! … -/`. Lean block comments **nest**, so
   a comment-opener inside that block is an `unterminated comment` at EOF.
5. The `.prog` expression parser uses `·` for multiply and ` mod ` for modulus — **not** `*`, not
   `%`. A `define` cannot be appended at EOF: the header pass breaks at the first `gadget`.
6. `.prog` edits must be **PURE APPENDS** — the program section is the sole source of the shipped
   `Circ`. Verify `git diff --numstat` shows insertions only, and that `ProgramsQ` still passes.

---

## §6 ⚠⚠ DO NOT TRUST DOCSTRINGS, LEDGERS, OR `SPECS.md`

**Five documented blockers were refuted in a single day.** Every one cost real time:

| the claim | the truth |
|---|---|
| `grover_R_count_symbolic` is FALSE (3 prose sites) | TRUE and provable; the notes predated a widening, and the file's own §7 already contradicted its §8 |
| `shor_bounded_order_residual` — "this tree does not have it" | `Order_r_lt_N`, proved 2026-05-23, strictly stronger |
| `ExJK_ModExp.lean` is "RED at HEAD, sorryAx-tainted" | builds clean, 2011 jobs, 42 ACCEPT — its theorems were DELETED by its own retraction |
| `Lookup.lean` §11 item 3 — needs a new `Circ` constructor | not needed; closed with no new node and no second cost model |
| `shorSpec` uninhabitable via `OF_post` at outcome 0 | STALE — discharged 2026-08-16 |

★ **RE-DERIVE THE OPEN LIST FROM THE ASSEMBLER'S ARGUMENT LIST**, never from prose:
```
grep -n "GadgetSpec :=" FormalRV/QParamSpec/*.lean
```
An obligation is OPEN **iff** the assembled term still takes it as an argument.
⚠ Known stale and unfixed: `FormalRV/QParamSpec/SPECS.md:353,380,654` still says `lookup_S_holds_at_demo` is
PROVED and that `S` is `lookupS`. Both false.

---

## §7 THE NEXT MILESTONE, AND THE ORDER TO DO IT IN

**Goal: all five Exercises closed, and vanilla Shor proved, on the QParamSpec design.**

1. **Finish the `xCtrlCost` domain fix** (§4.3) — approved and in flight at handoff time. Prove the
   agreement (`xCtrlCost 0/1/2` unmoved) BEFORE changing anything, keep `costN?`/`costSymN` paired,
   and **pin the blast radius**: `costN?`/`costSymN` feed GE2021, Gidney2025, FTQ-VM and Descent, and
   the GE2021 undercount headline rides on this machinery. A number that moves silently in another
   column is worse than the bug. Then attempt `shor_R_holds` **as stated**, with no surrogate.
2. **Shor `hRd`, `hA`, `hBridge`** — re-derive from the assembler first (§6).
3. **Lookup `R_depth`** (§4.2) — the scheduler induction. Reuse `Layering.lean` §5; do not add a
   depth walk.
4. **Lookup `S`** (§4.1) — the off-diagonal `dFragR` fold. This is the one item that is genuinely
   new mathematics; everything else above is reuse.
5. **Only then** consider extending the surface past `requires` (§4.5) — and ask first (R3).

**The measure of success is not a green build.** It is: every `GadgetSpec` inhabited with zero
hypotheses, every obligation stated over `lower (elab p)` for the parsed program, no surrogate
circuit, no second rail, and no clause that is vacuously satisfied. A lane that closes at a vacuous
index (§4.1's `d = 0`) has not closed.
