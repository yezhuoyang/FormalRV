# PLAN — port every `FormalRV/Arithmetic/` gadget to a `.prog`, prove it on the canonical path

Companion to `PLAN_CORPUS_PROOFS.md` (which covers the six *design* corpora).  That plan's law
applies here verbatim:

> A row is DONE only when the Lean obligation **is** the parse of the block named here — a
> `qparmspec_def` constant read out of a `.prog` file — and the theorem discharging it is
> `#verify_clean` with no `sorry` and no new axiom.  A theorem that proves the same mathematics
> beside the block does **not** close the row.

Measured 2026-08-23 on `refactor/vanilla-shor-program-layer`.  Every number below was produced by a
command; where a figure is a name-match rather than a proof it says so.
⚠ **Nothing here was `lake build`-ed.** All counts are source scans plus live runs of
`scripts/survey_basis_rows.py` and `scripts/check_specs_parsed.py`.

---

## §0 STARTING STATE

### The corpus rail today

```
python scripts/survey_basis_rows.py
file             blocks  basis proved   OPEN basis rows
01_primer.prog       12      4      4   -
10_DJ.prog            1      0      0   -
20_Grover.prog        8      2      2   -
30_MeasAdder.prog    13      6      6   -
40_Lookup.prog        3      0      0   -
50_Shor.prog         26     22     19   modMulMCP, modMulInPlace, modMulConst
TOTAL                63     34     31   3 basis rows OPEN; 29 blocked on PHASE/SUM/MEASUREMENT
```

`CorpusRail.lean` — 1,617 lines, **91** theorems (not 93; two are pseudo-declarations inside §3's
doc comment at `:108`/`:111`), 22 numbered sections, 13 anti-vacuity witnesses, no `sorry`.
Its whole semantic content is **one** theorem, `c_eval_pure_of_basis_action` (`:57`), plus **three**
gate corollaries — `X`, `CX`, `CCX`.  Nothing else has a basis action.

### `FormalRV/Arithmetic/` — the thing to be ported

247 `.lean`, 64,756 lines, **16** subdirectories, 2,183 theorem/lemma declarations, **zero** live
`sorry`/`axiom`/`native_decide`.  **237 circuit-valued defs** across four IRs:

| IR | count | basis-reachable? |
|---|---:|---|
| `Gate` (`Core/Gate.lean:28`, closed inductive `I \| X \| CX \| CCX \| seq`) | 192 | **all of them, by typing** |
| `EGate` (`Shor/MeasUncompute.lean:42`) | 13 | no — measurement |
| `BaseCom` (`Core/QuantumGate.lean:243`) | 25 | 6 yes / 19 no |
| `BaseUCom` (`Core/QuantumGate.lean:63`) | 7 | no — matrix layer |

`RCIRGate` (`RCIR.lean:17`) is a dead alias, 0 uses.  No `Circ` and no `QParamSpec` import appears
anywhere under `Arithmetic/`; the dependency runs the other way (`CorpusShor.lean:42-50`).

### 237 defs is **not** 237 rows

| exclusion | count | why |
|---|---:|---|
| deliberately-wrong / count-only twins | 16 | e.g. `RippleCarryAdderCostSkeleton` — right T-count, **wrong logical action**, its own header says "Do NOT build on anything in this file". A state spec over one is false or vacuous. → **`resource:` line only** |
| `Gate → Gate` transformers / optimisers | ~10 | `Cuccaro.lean:230,263,322,349,378,721,807,848` + 2. These are circuit **rewrites**, not circuits. No `.prog` production expresses one, and none needs a spec. |
| index relabellers | 5 | `GateShift.lean:28`, `ObliviousRunwayAdder/ParallelDepth/Shift.lean:28`, `Adder/Gidney.lean:37`, `ModMult/ModMultDef.lean:84`, `Adder/ContiguousTransport.lean:40`. In QParam these **are** `@ map` — a placement, not a gadget. |
| already carried by the corpus | ~49 | ⚠ only **7** verified body-for-body (`MAJ`,`UMA`,`majChain`,`umaChainRev`,`adder` vs `50_Shor.prog:216-292`; `cxCascade`,`accYSwap` vs `60_GE2021.prog:312,316` — and those two are affine **monomorphisations**, not copies). The other ~42 are name-and-shape only. |

⇒ **~130–140 genuinely new `.prog` gadgets.  Of those, ~52–60 are provable on today's rail.**

---

## §1 THE FIVE HOLES — this is the spine of the plan

Each was verified by a command.  Each blocks a named set of families.  **Nothing else is the
bottleneck** — not proof effort, not directory size.

### H0 ⚠⚠ THE DRIVER THE WHOLE REFACTOR RIDES ON IS GREEN-AND-DEAD

```
grep -rn 'specTriple_of_gate_transplant' --include=*.lean --include=*.md .
  CorpusRail.lean:1284   (its own definition)
  QParam/TRANSPLANT.md:26 (one sentence of prose)
```

§12c is the transplant driver — the theorem that turns an existing `Gate.applyNat` fact into a spec
row without re-proving arithmetic.  **It has zero consumers.**  The repo's own vacuity pattern
(`a-green-module-can-be-dead-only-a-consumer-reveals-it`) says a module is not known to work until
something consumes it.  Every cost estimate below assumes §12c reduces a row to `TRANSPLANT.md`'s
two obligations.  **That assumption is untested and it is tested first (S1).**

### H1 THE PARSED `requires` IS NEVER THE SIDE CONDITION

```
grep -rn "SProp'.holds" FormalRV/QParamSpec/Corpus*.lean   →  0 hits
```

`SpecBlock.pre` (`QParamAst.lean:226`) parses into `SProp'.holds`, and **no row consumes it**.
Instead every row takes a hand-written hypothesis — `adder_correct`'s
`hdim : B + 2*N + 1 ≤ dim` (`CorpusShor.lean:1191`) is not derived from `shAdderReq.requires`.
This is a live, existing violation of **THE OBLIGATION MUST BE THE PARSE**, at 31 rows.  Porting
130 gadgets before fixing it multiplies it by three.  Related: `specSat` (`QParamMeaning.lean:746`)
bundles requires + lowering + `specTriple` + `specCostOK` and has **zero** discharging consumers.

### H2 NO PLACEMENT RULE (`@ map`)

Zero proved rows exercise a non-identity placement — no `MapExpr` other than `idM`, no nonzero
`off`, in any `Corpus*.lean`.  ⚠ And `Circ.place` can **refuse**, after which `elabAt` returns
`none` and a row can be satisfied by a circuit that was never built.  Blocks: `Windowed/` transport,
`Adder/` `contiguousAdderCircuit`/`relocatedAdderCircuit`, and `modMulMCP` (one of only two
`@ shift(` sites in `50_Shor.prog`).

### H3 NO MEASUREMENT RULE — **and the two channels differ**

`CorpusRail` has no `Com.meas` rule at all.  Worse than absent: `EGate.mz` lowers to `measReset`
(`EGateToUnitaryBridge.lean:106`) while `Circ.measure` lowers to measure-and-XOR-into-a-record-wire
(`GateLangLower.lean:108-110`).  **So `eGate_toCom_basis` cannot be quoted by any `.prog` row** —
the Arithmetic measured proofs are about a different channel.  Blocks: `MeasuredAdder/` (7 EGate),
`ModularAdder/GidneySubtractFixup/` (4 EGate), and `30_MeasAdder`'s 7 open blocks.
⚠ And `MeasUncompute.lean:52` defines `EGate.applyNat (.mz q) f = Function.update f q false`, so
"register released = `false`" conjuncts hold **partly by definition**, not by an uncompute argument.

### H4 NO PHASE / SUPERPOSITION DRIVER

`c_eval_pure_of_basis_action` demands an exact basis relabelling, so `H`, `CZ`, `Rz` can never have
a `gate_*_acts_on_basis`.  §11 ships `toVec_smul`/`toVec_sum` but **no driver is built on them**.
§4's own scope note (`CorpusRail.lean:142`) excludes `|±⟩`, `.smul`, `.sum`.  Blocks 29 of the 63
existing blocks plus `Phaseup/`, `MeasuredSqrtUnlookup/`, `BabbushQROM/`, `40_Lookup`.

### H5 NO `SExpr.idx` ARM IN THE ℕ-VALUE CALCULUS

§8 has arms for `lit/var/add/mul/sub/pow/mod/shr/xor/iteCmp/sum` and **none for `.idx`**, so a spec
that reads `T[k]` cannot be evaluated.  Blocks every table-driven family: `UnaryLookup/`,
`BabbushQROM/`, `PowerProductLookup/`.

### The language limit — not a hole, a **wall**

**68 of 237 defs take a non-`Nat` parameter**: 24 take the `Adder` record (`Adder.lean:38`, 5 index
fields + 4 *proof* fields), 48 take a bare `Nat → Nat`, 9 take a `Gate`.  QParam gadget formals are
`Nat`-valued only (`00_GRAMMAR.md` §4; `arrays T` is *file*-level, not a formal).  **NEVER ADD SPEC
SYNTAX** forbids the obvious fix.  So each such def is either
(a) **monomorphised** to affine `base`/`stride` arithmetic — which `60_GE2021.prog:312` already did
for `cxCascade` — or (b) **refused**, with the reason recorded.
⚠ Monomorphising fights **PROVE PARAMETRICALLY**: one parametric Lean theorem becomes two rows
(`cuccaroAdder`, `gidneyAdder`).  `Windowed/` is 31-of-48 affected and is therefore *last*, not
first, despite being the biggest directory.

### Two things that are **not** holes (both designs got these wrong)

* ✅ **`use` IS real file inclusion.** `Core/SourceLoad.lean:79 expandUses`, called at `:129`:
  recursive, cycle-refusing, fuel 8, sibling-relative path first then repo-root, and it **hoists
  headers above bodies** (a flat concatenation was tried and broke `10_DJ`).  The file layout below
  depends on this and it works today.
  ⚠ What it does *not* do is enforce `00_GRAMMAR.md` §9.6's "a name declared in two files in scope
  is an error".  **21 gadget names are declared twice** across the corpus right now — see S2.
* ✅ **Adding a `.prog` needs no manifest, no lakefile entry, no `include_str`.** The path is a
  plain string resolved at elaboration time. The only Lean edits are the new binding module and one
  `import` in `FormalRV/QParamSpec.lean`. Verified empirically: a brand-new `.prog` bound cleanly
  through `prog_def`/`prog_env`/`qparmspec_def`/`qparmspec_defs` with green `rfl` pins in 14 s.

---

## §2 THE STAGES

Ordered by **capability**, not by directory size.  Every stage after S1 is gated on exactly one
named hole, so a stage never half-builds two things.

### S0 — MEASURE AND FREEZE.  No `.lean` or `.prog` edit.

Partition all 237 circuit-valued defs into four disjoint lists, one row per def, with evidence:

| list | meaning |
|---|---|
| `PORT` | gets a `.prog` gadget **and** a state spec |
| `RESOURCE-ONLY` | the 16 wrong/count-only twins — `resource:` line, no `assumes`/`ensures` |
| `EXCLUDED-BY-RULE` | transformers, relabellers (→ `@ map`), dead aliases |
| `ALREADY-CARRIED` | has a corpus twin — each marked `PINNED` (rfl) or `CLAIMED-UNPINNED` |

**Deliverables**
- `FormalRV/QParamSpec/QParam/ARITH_PORT_LEDGER.tsv` — `name, file:line, IR, list, evidence`
- `scripts/check_arith_prog_pairing.py` — fails if a `PORT` row has no gadget, or a gadget has no
  ledger row
- `scripts/check_prog_no_dup_gadget.py` — fails if a name is declared in two `.prog` files after
  `use` expansion.  **Today it reports 21.**

**Acceptance** — both scripts run and their counts are recorded as the baseline.
**Blocked by** nothing.  This stage starts immediately.

> ⚠ The ~42 `CLAIMED-UNPINNED` correspondences are the highest-risk item in the whole plan.
> `CorpusShor.lean:17-26` records that **six** `50_Shor` gadgets carried a *silently wrong* circuit
> until 2026-08-23 — they passed bare `q`/`c` where formals were expected, and a free name in a
> gadget body elaborates to `0`.  Every claimed correspondence is diffed body-for-body or demoted.

### S1 — GIVE §12c ITS FIRST CONSUMERS (the smoke test).  **Reversible by design.**

Re-derive **one already-proved row** through `specTriple_of_gate_transplant` and measure the delta
against the hand-rolled version.  Candidate: `prepConst_correct` (`CorpusShor.lean:2676`) — it
already quotes `cuccaro_prepareConstRead` via `abbrev ccPrep` (`:3804`), so `TRANSPLANT.md`'s
obligations (A) and (B) are the only new work.

Then close the **3 OPEN basis rows**: `modMulConst`, `modMulInPlace` (both today's rail),
`modMulMCP` (deferred to S6 — it needs H2).

**Acceptance** — `grep -c specTriple_of_gate_transplant` over `Corpus*.lean` ≥ 1;
`survey_basis_rows.py` reports `50_Shor 26 / 22 / 21`.
**Decision gate** — if the transplant does *not* reduce the row, **stop and re-plan.** The entire
economy of this refactor is "the row quotes and proves no arithmetic". If that is false, 130
gadgets is the wrong shape and we find out here, at the cost of one row, not fifty.

### S2 — CORPUS SELF-DEDUPLICATION.  `.prog` only; no Arithmetic touched.

21 gadget names are declared in two files today:

```
accYSwapG cxCascade finalCxCascade gidneyAddMeasured gidneyFirst gidneyForward
gidneyForwardProp gidneyInterior gidneyLast gidneyMeasFirstRev gidneyMeasInteriorRev
gidneyMeasLastRev gidneyMeasReverse MAJ maskedPhaseFlips nparH powerProduct
powerProductRelease prepConst qubitSwap unaryQROMSegCoh
```

Create `05_cells.prog` (every LEAF cell — so no other file may declare one) and `15_chains.prog`
(the chains over them); the eight existing files `use` them and drop their copies.

⚠ **Diff every pair before collapsing.** Some are body-identical (`nparH`) and some **diverge**
(`MAJ`, `qubitSwap`). A divergence is an adjudication, not a merge.
⚠ Turning duplicate-name detection *on* may make the existing corpus refuse. That is the point;
it is also why this stage precedes the port rather than following it.

**Acceptance** — `check_prog_no_dup_gadget.py` exits 0; `survey_basis_rows.py` totals unchanged at
`63 / 34 / 31`.

### S3 — H1: THE PARSED `requires` BECOMES THE SIDE CONDITION

`CorpusRail.lean` **§14** (a new numbered section *in the existing file* — a separate file would be
a second rail), with its own `_is_satisfiable` witness. Retrofit the existing 31 rows.

**Acceptance** — `grep -rn "SProp'.holds" Corpus*.lean` ≥ 31; a new
`scripts/check_row_requires.py` reports 0 rows carrying a free hand-written arithmetic hypothesis.

### S4 — THE ZERO-NEW-RAIL HARVEST — ~50 rows

Everything that is `Gate` IR + a class-A `Gate.applyNat` theorem + `Nat`-only formals + contiguous
or stride-2 bands + identity placement + no measure/phase.

| new `.prog` | covers | new gadgets | proof module |
|---|---|---:|---|
| `80_Cuccaro.prog` | `Cuccaro/` remainder (const-add, mod-reduce, bounded-reduce, compare) | ~11 | `CorpusCuccaro.lean` |
| `81_RippleCarry.prog` | `RippleCarryAdder/` faithful defs not in `30_MeasAdder` | ~14 | `CorpusRipple.lean` |
| `82_ModularAdder.prog` | `ModularAdder/Gidney/Def.lean` (17 unitary; 4 EGate → S7) | ~21 | `CorpusModularAdder.lean` |
| `83_ModMult.prog` | `ModMult/` spine, `_qstart` clone family collapsed via a `base` formal | ~8 | `CorpusModMult.lean` |

★ **S4 also repays a debt.** `CorpusMeasAdder.lean` (2,052 lines, 6 rows) imports **no** Arithmetic
module and contains zero occurrences of `gidney_adder` — those six rows were **re-derived**, not
transplanted, while `RippleCarryAdder/` proves the same facts in 7,413 lines. Re-point them at
`gidney_adder_correct_full` (`RippleCarryAdderCorrectness.lean:78`). Expected: `CorpusMeasAdder`
shrinks by ~1,300 lines. This is the largest single consolidation in the plan.

★ `83_ModMult` is the clearest demonstration of the whole thesis: `ModMult/Internal/QStart.lean`
holds 6 defs that are verbatim ports of `ModMultDef.lean`'s 6 with `q_start`/`flagPos` lifted to
parameters. **One QParam formal replaces a parameter-point clone family**, and `QStart.lean` (79
lines + ~62 shifted theorems, ~671 lines across 9 files) is deleted in the same commit.

**Acceptance, per file** — the file is added to `survey_basis_rows.py:29` `FILES` **and**
`check_gadget_body_scope.py:20` `DESIGN` (⚠ both have hardcoded lists — a new file is silently
uncovered otherwise), and reports `basis == proved`.

### S5 — H5: the `.idx` arm → `UnaryLookup/` (~11 gadgets), `PowerProductLookup/` (~13)

★ `PowerProductLookup/` is the **cheapest per row in the plan**: it was written on the `BaseCom`
rail from the start and its 20 `c_eval` theorems (`SplitLookup6Correctness.lean:189` + siblings)
**are** the rail's endpoint — §12's `gateCom` bridge is not needed at all. It also ships its own
anti-vacuity witnesses (`SplitLookup6Def.lean:392`, `MultiTargetWrite.lean:223`).
⚠ Gated on one experiment that can fail: whether `(elabAt …).toBaseCom` is `rfl`-equal to the
hand-built `seqOf` fold (`SplitLookup6Def.lean:44`). If not, the repo rule forbids proving the row
about the hand-built term and the family needs a lowering pin first.

### S6 — H2: the placement rule → `Windowed/` (~48), `Adder/` transport, `modMulMCP`

The rail section must ship **both** a `c_eval_embed_basis` and a **refusal lemma** pinning that a
rejected placement lowers to `none` — otherwise a refused placement satisfies a row vacuously.
After this stage `survey_basis_rows.py` should report **0 OPEN basis rows across 01–50** for the
first time.

### S7 — H3: the measurement rule → `MeasuredAdder/`, `GidneySubtractFixup/`, `30_MeasAdder` 13/13

Must first reconcile the two channels (`measReset` vs measure-and-XOR). Each measured row states
explicitly which conjuncts are definitional (`mz` = `Function.update … false`) and which are proved.
⚠ `MeasuredAdder/` has **zero** occurrences of `WellTyped` in the entire subdirectory; §12's bridge
requires one, so that stock is **built**, not transplanted.

### S8 — H4: the phase / superposition driver → `Phaseup/`, `MeasuredSqrtUnlookup/`,
`BabbushQROM/`, `40_Lookup` (which no `Corpus*.lean` binds today), `20_Grover`'s `mcz`

⚠ Gated on a **satisfiability audit**: `babbushQROMRead_word_action`
(`BabbushQROMCorrect.lean:446`) and `babbushLookupAdd_value_roundtrip`
(`BabbushLookupAddValue.lean:419`) each carry ~10 pairwise-disjointness hypotheses over four index
families with **no witness layout constructed anywhere in the subdirectory**. Build one on the model
of `PowerProductLookup`'s `witnessLayout` (`SplitLookup6Def.lean:372`) *before* writing a spec —
an unsatisfiable hypothesis passes every gate.

### S9 — SWEEP: deletions, the resource-only column, the refusal table

- 16 `RESOURCE-ONLY` blocks — re-homes the T-counts in ~15 `*Resource.lean` files onto the parse.
  ⚠ Blocked on infrastructure: `specCostOK` checks **5 of 10** keys and takes a bare `Cost`, so a
  column needs the ∃-witness weld first. `depth`/`toffdepth`/`width`/`ops`/`qubits` have no home.
- `REFUSALS.md` — every gadget that parses but gets no row, with a FILE:LINE reason.
- Deletions, **each by consumer count**: `RCIR.lean:17` (0 uses); `MCPBridge.lean:831,864`
  (documentation-anchor theorems proved by `unfold; ring`); `ControlledModAdd/` (1,649 lines, one
  circuit-valued def which is `A.circuit` projected) and `ModAddReg/` (897 lines, **zero**).
  ⚠ **The blast radius is 5 files, not 1**: `Instances.lean:28` is the only direct import, but
  `ForallCertificates.lean:43` and `Shipped.lean:53` carry `open FormalRV.Arithmetic.ModAddReg`
  (which breaks on namespace deletion), and `Keystone.lean:8` and `Program/Spec.lean:19` reference
  the subtree. Deletion happens **after** S4 proves `ModularAdder/` is the real owner of the
  semantics these two merely re-project.

---

## §3 WHAT CANNOT BE PROVED AT ALL, AND NEEDS AN OWNER RULING

**`ObliviousRunwayAdder/`'s headline theorems are deviation BOUNDS** —
`faithful_total_deviation_le` (`RunwayDeviationFaithful.lean:229`) and
`faithful_per_add_deviation_le` (`:176`).  `specTriple` has exactly two arms: projector
stabilisation (`QParamMeaning.lean:713`) and exact density equality (`:720`).  **Neither expresses a
bound**, and **NEVER ADD SPEC SYNTAX** forbids inventing a third.  No stage of this plan fixes it.
Either the grammar gains an approximation relation — an owner decision, not a proof-agent one — or
the family ports its *exact* sub-results only and the deviation bounds stay in `Arithmetic/` with a
`REFUSALS.md` entry saying so.

`ModExp/`'s probabilistic headlines and `ModMult`'s `MultiplyCircuitProperty` (a `uc_eval`-on-basis
statement, class B) are in the same category to a lesser degree: the transplantable facts are the
class-A ones in `ModMult/Internal/`, not the capstone.

---

## §4 HONEST TOTAL

| | |
|---|---:|
| new `.prog` files | ~11 |
| new gadget bodies | ~130–140 |
| new spec blocks | ~110 |
| rows provable **today** (through S4) | ~52–60 |
| rows provable after all five holes close | ~93 |
| rows that cannot be proved under the current grammar | ~10 + the deviation family |
| new `CorpusRail` sections | 5 (§14–§18) |
| new `Corpus*.lean` modules | ~11 |

**Line budget — the refactor probably GROWS the repo, and that should be said plainly.**
Measured cost per row: `CorpusShor.lean` is 6,060 lines for 19 rows (~319/row); `CorpusMeasAdder`
2,052 for 6 (~342/row); the `adder` row alone is ~229 row-specific lines.  ~55 rows ⇒ **~14,000–18,000
new Lean lines**.  Against that, S2/S4/S9 delete ~1,300 (`CorpusMeasAdder`) + ~820 (clone collapses)
+ ~2,550 (`ControlledModAdd` + `ModAddReg`) ≈ **4,700**.  Net **+10,000 or more**.  The win is that
the specifications become parses instead of Lean prose — not that the tree shrinks.

---

## §5 STANDING TRAPS — check on every stage

1. **A `.prog` edit does not invalidate the `.olean` of the module that parses it, and `touch` does
   not either** (lake hashes content). Every acceptance run explicitly rebuilds
   `QParamFromProg.lean`, `FromProg.lean` and every `Corpus*.lean`. This is why CI already uses
   `lake env lean`, not `lake build`, for `ParserCheck.lean`.
2. **`lake build … | tail` reports *tail's* exit code.** Read the build's own status.
3. **A rename or an addition silently disables `scripts/check_*.py`** — three have hardcoded file
   lists. Read the COUNTS, never the verdict.
4. **Free names in gadget bodies elaborate to `0`** and pass `parseChecked`. Run
   `scripts/check_gadget_body_scope.py` on every new file.
5. **`@ map` injectivity and image-in-range are NOT enforced** — `map collapse()(i) = 0` and
   `map blast()(i) = i+1000` both parse-and-check clean today. S6 must not assume the parser
   caught what the grammar requires.
6. **Other sessions edit this worktree**, and a duplicate tree at
   `.claude/worktrees/agent-a590d1db036e4f30b/` doubles raw grep counts unless excluded. Commit to
   defend; `git log -3` before blaming your own change.
7. **Verify on every rail the edit touches.** Byte-identical output only covers what that output
   depends on.
