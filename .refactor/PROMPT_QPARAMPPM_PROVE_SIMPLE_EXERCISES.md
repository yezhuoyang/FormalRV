# NEXT SESSION — prove the specs of the SIMPLE exercises in `FormalRV/PPM/Examples`

**Your job in one line: make a `.qppm` `assumes`/`ensures` into a PROPOSITION, then discharge the
33 that exist among the simple exercises by TRANSPORT from the already-proved `.prog` triples.**

⚠⚠⚠ **READ §1 BEFORE PLANNING ANYTHING.** The specs are not provable today and the blocker is not
proof effort — it is that there is no proposition. Anyone who opens a `.qppm`, sees
`ensures {{ … }}`, and starts writing a proof is about to write a Lean definition over a *comment*.

---

## 0. RUN THESE FIRST — all green as of 2026-08-24, each with firing self-tests

```
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmRoundTrip.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmSpecs.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmClauseTransfer.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckGateDictionaryBridge.lean
PYTHONIOENCODING=utf-8 python3 .recycle_design/validate_ppm_clifford_and_magic.py
PYTHONIOENCODING=utf-8 python3 .recycle_design/validate_ppm_quarter_arm.py
PYTHONIOENCODING=utf-8 python3 .recycle_design/validate_ppm_leaf_circuits.py
PYTHONIOENCODING=utf-8 python3 .recycle_design/validate_ppm_composite_gate.py
```
```
ALL 14 ARTIFACTS ROUND-TRIP EXACTLY — render (parse t) = t
ALL SPECS AGREE WITH THEIR PROGRAMS — 227 units across 14 files
EVERY .qppm SPEC IS ITS .prog SPEC, VERBATIM — 227 units, 128 with a full triple
THE SYMBOLIC DICTIONARY IS THE VERIFIED ONE across 38 cases
VERDICT: ALL PASS   (×4)
```

Four more, worth running when you touch the lowering or the arrow:
```
scripts/CheckCliffordsSurviveLowering.lean   scripts/CheckPPMToCircCoverage.lean
scripts/CheckFreshSlotsDisjoint.lean         scripts/CheckMSlotSingleAssignment.lean
```

⚠ **A GREEN GATE HERE IS NOT A PROVED SPEC.** `CheckQppmSpecs` checks the **resource** column only
(`meas`, `frame`, `magicT`, `synthEps`, `within` — its own header lists exactly those five).
`CheckQppmClauseTransfer` checks that the semantic clause **TEXT** is byte-identical to the
`.prog`'s. Neither touches semantics. See §1.

---

## 1. ⚠⚠⚠ THE BLOCKER — a `.qppm` `assumes`/`ensures` IS RAW TEXT

```
QppmFile.specs : List (String × List String)          -- FormalRV/QParamPPM/Ast.lean:76
```

Its only two consumers in the whole tree are `File.lean:371` (splitting the block into strings) and
`Render.lean:195` (printing them back). There is **no `specTriple`, no `specSat`, no `SpecAST`,
no obligation of any kind** anywhere in `FormalRV/QParamSpecPPM/`. Verify it yourself in one
command — do not take this on faith:

```
grep -rn "\.specs" --include=*.lean FormalRV/ | grep -i ppm
grep -rn "specTriple\|SpecBlock\|SpecDecl" --include=*.lean FormalRV/QParamSpecPPM/   # empty
```

⇒ **THE SEMANTIC CLAUSES ARE COMMENTS.**

★★ **AND THAT WAS A DELIBERATE, CORRECT DECISION — FOR ITS PURPOSE.** `SourceSpecs.lean:28` states
the rationale, and it is a good one:

> *"WHY TEXT AND NOT `parseSpecBlock`. The clauses are transferred UNCHANGED, so re-parsing them
> into `Assertion` only to print them back would need an `Assertion` printer that agrees with the
> reader exactly — a round-trip this corpus has already been bitten by nine times. Reading the
> lines out and writing the same lines cannot disagree with itself."*

⚠ **THAT ARGUMENT IS ABOUT EMISSION, AND IT IS RIGHT ABOUT EMISSION.** It is not an argument about
PROVING. ⇒ **Do not "fix" it by making the emitter parse-and-reprint** — that would reintroduce
exactly the printer round-trip the comment is defending against, and `CheckQppmRoundTrip` would
start failing. **Add a parse ALONGSIDE the text, do not replace it:** the emitted `.qppm` keeps
carrying verbatim lines, and the READER additionally parses those lines into a `SpecBlock` for the
obligation. The two are then checked to agree — which is what `CheckQppmClauseTransfer` already
does at the text level.

⚠⚠ **AND THEREFORE THE FIGURE "128 UNITS WITH A FULL TRIPLE" COUNTS TEXT, NOT OBLIGATIONS.** The
previous session repeated that number three times as though it measured provable content. It does
not. Same error, same session, as reporting "199/227 units translate" when only 14 were sound.
**Reach is not correctness; a count of clauses is not a count of theorems.**

★ CONTRAST — the `.prog` rail does this right, and is what you reuse:
`QParamSpec/Parser.lean` produces structured `SpecBlock`s, and
`QParamSpec/QParamMeaning.lean:696` `specTriple (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)`
is a genuine Prop. This is the repo's own standing rule
([[the-obligation-must-BE-the-parse-not-a-lean-def]]) satisfied on one rail and absent on the other.

---

## 2. THE `QParamPPM` LANGUAGE — CONSOLIDATED

### 2.1 Where it lives

| what | file |
|---|---|
| the IR, all passes, the ground lowering, the allocator | `FormalRV/Descent/CoherentPPM.lean` (~1700 lines) |
| file AST | `FormalRV/QParamPPM/Ast.lean` |
| reader / printer / whole-file reader | `Parser.lean`, `Render.lean`, `File.lean` |
| bit-VALUE denotation | `Denote.lean` |
| symbolic-vs-verified gate dictionary | `DictBridge.lean` |
| ★ **`PPMSymN → Circ`, the semantic arrow** | `ToCirc.lean` |
| ★ gadget correctness | `QuarterRotAlgebra.lean`, `QuarterRotChannel.lean` |

### 2.2 The IR — `PPMSymN`, 17 constructors

```
nop  gate g  rot r  meas q c  measP P dst  frameP P  frameC r  prepMagic sp dst
ppmRot axis exp magic ancLo ancHi cLo cHi
cond c body   app a b   embed off body   ite p x y
forRange v lo hi b   forRangeH v lo hi b   forRangeDown v hi b
call nm args m
```

★ **TWO QUBIT REGISTERS AND TWO CLASSICAL ONES, AND THE REGISTER RIDES ON THE SITE.**
`PReg = q | anc` — `PReg.offset` **discards** a placement offset for `anc`, because a resource site
is not one of the program's own qubits. `CReg = c | m` — `c` is the SOURCE program's records, `m`
is the PPM outcome register, and `CSite.eval` adds `mBaseOf aenv` for `m`.
⚠ Conflating the two classical registers is a named trap: [[ppm-has-two-classical-registers]].

`PFactorS = ⟨qubit : GExpr, kind : PKind, reg : PReg⟩`, `RotSym = ⟨neg : Bool, exp : GExpr, axis⟩`
where `exp` is the `e` in `π/2^e`: **1 = Pauli, 2 = S-type Clifford, 3 = T-type**.
`MagicSpecies = tState | cczState | yState`; ⚠ **`isMagic` is the single place that decides cost**
and answers `false` for `yState` (a `|Y+⟩` is a stabiliser state — charging it would roughly triple
every T count).

### 2.3 The compilation pipeline — one direction, no branches

```
.prog ──Circ.toPPMSymN──▸ PPMSymN ──compileGates──▸ ──synthesise──▸ ──injectT──▸ .qppm
```
* `toPPMSymN` keeps STRUCTURE (`call → call`, loops stay loops) and lowers only leaves.
* `compileGates` turns each gate into its Pauli ROTATIONS (`CX` = 3 π/4, `H` = 3 π/4 — Z,X,Z).
* `injectT` removes every rotation: **π/2 → `frameP`; π/4 → `quarterRot`; π/8 → `injectTRot`**.

⚠⚠ **`injectT` MUST NOT EMIT `frameC`.** `events`/`eventsIn` map `.frameC _ => []`, so a `frameC`
is DELETED on the way down — that was the defect fixed in `3ee49872` (DJ: 12 Cliffords in, 0 out,
while both shipped counters read CLEAN). `frameRefusals` is the standing detector; it must stay 0.

### 2.4 The two semantics

**(a) the bit-VALUE column** — `Denote.lean`. ⚠ Erases `rot`, `ppmRot`, `prepMagic`, and `frameC`
at `exp ≥ 2`; `basisDefinedN` names the fragment where it is faithful. **Not enough for a spec**:
DJ leaves that fragment at its first `H`.

**(b) ★ THE ONE THAT MATTERS — `ToCirc.lean`.** `PPMSymN → Circ`, then the repo's existing
`Circ.toBaseCom`. ⚠ **NOT a second lowering**: a previous `toBaseComP` mirrored `toBaseCom` arm for
arm and was deleted (`c33d42e5`) because a mirror agrees with its original by construction. Every
arm here is either a LEAF INTERPRETATION (the physics) or a structure-preserving passthrough.

Leaf dictionary, each validated numerically **before** the Lean was written
(`.recycle_design/validate_ppm_leaf_circuits.py`):

| leaf | `Circ` realisation | evidence |
|---|---|---|
| `measP P dst` | basis-change (`X↦H`, `Y↦S†;H`) ; CNOT ladder onto a `\|0⟩` ancilla ; measure it ; undo | 216/216 vs the exact projector `(I±P)/2`, Born to 5.6e-16, ancilla back to `\|0⟩` exactly |
| `prepMagic .tState/.yState a` | `H;T` / `H;S` from `\|0⟩` | §H |
| `frameP P` | the Pauli product itself | §I |

⚠ **`Circ` HAS NO `Z`, `Y`, `S` OR `T` GATE, and `Rz q k`'s angle is always NEGATIVE** (`−π/2^k`).
So `Z ≐ Rz 0`, `S† = Rz 1`, `T† = Rz 2`, `S ≐ Rz 0;Rz 1`, `T ≐ Rz 2;Rz 0;Rz 1`, `Y ≐ Z;X` — all up
to GLOBAL phase, which is fine, and fine under a `cif` too because branches are distinguished by a
classical record.

★★ **CALL `toCircFresh`, NEVER plain `toCirc`.** `toCircFresh` allocates the `m` slots: a distinct
slot per site and a distinct BLOCK per loop trip, so the index is an expression in the binder,
`mBase + base + (v − lo)·w + j`. ⚠ Plain `toCirc` does not freshen; `Circ.toBaseCom` writes a record
as an **XOR into a slot presumed `|0⟩`**, so a program writing `m[0]` twice yields a circuit whose
second `when m[0]` reads the XOR of both outcomes. Measured before the fix: **1428 `m` writes into
30 slots**; after: **1118 into 1118**, verified by unrolling.

⚠ `toCirc` REFUSES five leaves — `rot`, `ppmRot`, `frameC`, `prepMagic .cczState`, `call`. Census
over all 227 units: `rot 0`, `frameC 0`, `cczState 0`, **`ppmRot 13`**, **`call 316`**;
199/227 translate once `inlineCalls` resolves calls. `call` is structural (`toBaseCom` refuses one
too); `ppmRot` is PHYSICAL and must stay refused — a symbolic-depth rotation has no exact
Clifford+T form, so any circuit for it would be fabricated.

---

## 3. THE `QParamSpecPPM` DESIGN — what exists, and the hole

| file | what it does |
|---|---|
| `Spec.lean` | `lowerAt`, `refusalsAt`, `specPPMCostOK`, and the three refusal counters |
| `FromQppm.lean` | `qppm_def name from "…"` — makes a Lean constant BE the parse of a file |
| `SourceSpecs.lean` | the ONE source slicer, shared with the emitter |
| `Pins.lean` | `#guard` pins for the passes |
| `DJTransport.lean` | DJ's artifact IS the compilation of its `.prog`; DJ's error budget is 0 |
| `CliffordBranches.lean` | the H correction table + the `outputB` trap |
| `SynthError.lean` | ⚠ the artifact's `within` bound denotes **0** — `GExpr` is ℕ-valued |

⚠ **THREE REFUSAL COUNTERS AND NO TWO ARE SOUND.** `refusals` takes a `List Event`, so anything the
elaboration DROPS is invisible to it. `callRefusals` catches dropped calls; `frameRefusals` catches
dropped `frameC`. `refusalsAt` is the sum and `specPPMCostOK` requires it to be 0.

⚠⚠ **`specPPMCostOK` COMPARES A CEILING WITH `==`.** The emitter scores `.ite` as `x + y` (a
documented resource CEILING) while `eventsIn` takes the branch that runs, so **any unit with a
compile-time `if` fails a gate it should pass**; the right relation is `actual ≤ declared`.
A second, separate gap: ground `magicT` is structurally 0 (`.prepMagic _ _ => []`).
Both were invisible while a Clifford scored 0 on both sides — **two counters agreeing on zero is
not agreement.** Diagnosed in `scripts/BisectMeasCounters.lean`.

### ⇒ THE HOLE: there is no semantic obligation. Fill it like this.

1. **Make the `.qppm` spec block PARSE — ALONGSIDE the text, never instead of it** (§1: the text
   is load-bearing for the emitter's round-trip). ★ The reuse is nearly free:
   `QParamSpec/Parser.lean:1490`
   `parseSpecBlock (ctx : DefCtx) (unit : String) (ls : List String) : ExpM SpecDecl`
   takes **exactly** the `(unit, lines)` pair `QppmFile.specs` already stores.
   * ⚠ It is `private` — it needs a public wrapper, and that file is HEAVILY SHARED by other
     sessions. Get quiescence and a restore point first.
   * ⚠⚠ **TWO SPEC STRUCTURES EXIST AND THEY ARE NOT THE SAME TYPE.** `parseSpecBlock` yields
     `SpecDecl` (`QParamSpec/Core/SpecAst.lean:284`); `specTriple` takes `SpecBlock`
     (`QParamSpec/QParamAst.lean:194`). Both rails are live —
     [[specast-is-the-live-rail-sprop-prime-is-not]]. Find the producer of `SpecBlock` and reuse
     THAT, or the bridge between them. Landing in the wrong one gives you a parse no obligation
     consumes.
   * ⚠ **DO NOT SHORTCUT** by reusing the `.prog` file's already-parsed spec on the grounds that
     `CheckQppmClauseTransfer` proves the text identical. That gate is a `lake env lean --run`
     SCRIPT, not a Lean theorem. Parsing the `.qppm`'s own text is what makes the obligation BE
     the parse.
2. **State `specTriple` over the PPM program's denotation** — i.e. over
   `toCircFresh … ▸ Circ.toBaseCom`, §2.4(b).
3. **Discharge by TRANSPORT**, §4.

---

## 4. ★★★ THE UNIQUE CANONICAL PROOF PATH

**There is exactly ONE lowering into `BaseCom` in this repo, and it is `Circ.toBaseCom`.**
Everything else routes into it. Do not add a second; the last attempt was deleted for it.

```
 .prog ──parse──▸ Circ ──────────────────────Circ.toBaseCom─────────────────▸ BaseCom
   │                │                                                            ▲
   │                └──toPPMSymN;compileGates;synthesise;injectT──▸ PPMSymN ──────┘
   │                                                                 toCircFresh
   └── SpecBlock ──specTriple──▸ the PROVED .prog obligation  ──TRANSPORT──▸ the .qppm one
```

★ **THE COMPOSITE IS NOT THE IDENTITY, which is what gives the transport content.**
`toPPMSymN;compileGates;injectT` turns an `H` into a measurement gadget against a `|Y+⟩` ancilla;
`toCircFresh` sends THAT to measurements and conditional Paulis, not back to `H`. Proving the two
agree IS the H-teleportation identity.

### The agreement theorem factors in four, and three parts are done

| piece | status |
|---|---|
| **(a) the DICTIONARY** — the product of the symbolic rotations IS the gate | ✅ already proved: `gateRots_denote_applyNat`; `CheckGateDictionaryBridge` shows the symbolic dictionary IS the verified ground one |
| **(b1) the CORRECTION ALGEBRA** — two independent `when`s = the parity `.correct [c,c+1] P` | ✅ `f16c5fef`, `QuarterRotAlgebra.lean`, 6 theorems, axiom-clean |
| **(b2) the CHANNEL IDENTITY** — the 4-branch gadget IS `exp(∓iπP/4)` | ✅ at the `Z` and `X` axes (`3bbbb0da`, `687e445f`), `QuarterRotChannel.lean`, 14 theorems, axiom-clean. **Z + X are both halves of `H`.** ⚠ the MULTI-FACTOR axis (`Z⊗X`, what `cxRotsSym` emits ⇒ every `CX`) is **numeric-only** |
| **(c) COMPOSITION** along the gadget chain | ⚠ open, but ordinary — `unitaryChannel_comp` exists |

★ **`QuarterRotChannel.lean` §5 is a worked, numerically-checked DERIVATION of the general axis** —
it shows the parity correction falls out of `P² = I` alone, with no dependence on how many factors
the axis has. It is a SKETCH, not a theorem; the file says so. Use it as the route for the
multi-factor case.

⚠ **THE COMPOSITE IS VALIDATED END-TO-END**
(`.recycle_design/validate_ppm_composite_gate.py`): `H` on 384/384 outcome branches, `CX` on
256/256, Born exactly 1, three negative controls firing. §M checks the DICTIONARY separately on
purpose — a dictionary error and a gadget error look identical downstream.

---

## 5. THE ORDER OF WORK — SIMPLEST FIRST (owner's instruction)

⚠ **`70_Gidney2025` IS THE LAST TARGET, NOT THE FIRST** — 51 units, 120 calls, 4 that do not even
translate. Likewise `60_GE2021`.

### The real target among the simple exercises: **33 units**

| file | spec blocks | **with a full `assumes`+`ensures`** | translates (`toCircFresh`) |
|---|---|---|---|
| `01_primer` | 13 | **12** | 11/13 (`ppmRot` 4) |
| `10_DJ` | 13 | **13** | 11/13 (`ppmRot` 4, `call` 1) |
| `20_Grover` | 8 | **8** | 8/8 |
| `30_MeasAdder` | 13 | **0** | 13/13 |
| `40_Lookup` | 3 | **0** | 0/3 — `unaryQROMSegCoh` self-recursion |
| `ex_DJ` / `ex_Grover` / `ex_Lookup` / `ex_MeasAdder` | 2/4/3/12 | **0** | 2/2, 1/4, 0/3, 12/12 |

⚠⚠ **`30_MeasAdder`, `40_Lookup` AND THE WHOLE `ex_` LINEAGE STATE ZERO TRIPLES.** There is nothing
to prove there and no transport theorem can conjure one — that is a `.prog`-lane job. **Do not
count them as targets.** Verify with `grep -c '^  ensures' FormalRV/PPM/Examples/<f>.qppm`.

### Suggested order

1. **The parse (§3).** Without it nothing below is a proof task.
2. **`10_DJ`** — 13 triples, magic-free (`dj_program_prepares_no_magic`), its program translates,
   its 54 record writes are all distinct, and its artifact is already proved to BE the compilation
   of its `.prog` (`dj_artifact_is_the_compilation`). ⚠ its `H` band needs (b2) at Z and X — **both
   already proved**.
3. **`01_primer`** — 12 triples, but ⚠ pick units whose rotations are SINGLE-QUBIT. `probe` and
   `kickbackCX` are CNOTs ⇒ multi-factor axis ⇒ blocked on (b2)'s open case. `nparH`,
   `hLayerCollapsed`, `qubitSwap` are better first targets.
4. **`20_Grover`** — 8 triples, 8/8 translate.
5. Then the multi-factor axis, then `60_GE2021` / `70_Gidney2025`.

---

## 6. ⚠ TRAPS — ALL PAID FOR, DO NOT RE-PAY

* **THE CORPUS IS DERIVED.** Any `.prog` spec fix silently ages every `.qppm`, and ONLY
  `CheckQppmClauseTransfer` can see it. The previous session had to re-run `EmitQppmExamples` TWICE
  for other sessions' `.prog` edits. **Re-run it after any `.prog` change.**
* **OTHER SESSIONS EDIT THIS TREE** — quiescence + a restore point before bulk edits; `git log -3`
  before blaming yourself; commit to defend. `QParamSpec/` is actively worked.
* **`lake env lean --run` READS STALE OLEANS.** `lake build` the changed modules first. A `.qppm`
  edit rebuilds nothing — `touch` the `.lean` that reads it.
* **`lake build … | tail` REPORTS TAIL'S EXIT CODE.**
* **`ring` CLOSES AN EQUATION WHOSE TWO SIDES ARE WRONG THE SAME WAY.** Every constant asserted in
  `QuarterRotChannel.lean` was computed numerically first. Do the same.
* **A CHECK DISAGREEING WITH A FORMULA DOES NOT SAY WHICH IS AT FAULT.** §5's step 2 "failed" its
  first numeric check; the formula was right and the CHECK was off by a factor of 2.
* **`decide` GETS STUCK ON WELL-FOUNDED RECURSION.** `inlineCalls` decrements fuel on EVERY arm,
  including structural ones, precisely to stay structural. Price: fuel bounds AST DEPTH.
* **`partial def` IS OPAQUE TO `rfl`/`decide`** — `eventsIn`, `callRefusals`, `frameRefusals` can
  only be `#guard`-evaluated.
* **PER-NODE RECURSION OVERFLOWS THE INTERPRETER** on corpus-sized ASTs — worklist everything.
  `40_Lookup` cannot be lowered by `eventsIn` at all (pre-existing).
* **A `∃ c` STATEMENT IS SATISFIED BY `c = 0`** — a gadget that ANNIHILATED the state would pass.
  Always pair it with the Born/modulus line, as `quarterRot_born_weights` does.
* **A `✅` ON AN EMPTY PROGRAM IS EVIDENCE OF NOTHING** — `cuccaro`/`gidney`/`modmult` are
  LIBRARIES with no top-level program. Label, do not count.

---

## 7. THE STANDARD

> **Don't cheat — the proof must be non-vacuous, built on a correct quantum circuit model, and it
> must model measurement / frame update correctly.**

⚠⚠ **THE FAILURE MODE THIS LANE KEEPS HITTING IS REPORTING REACH AS CORRECTNESS.** In one session
it happened three times: "199/227 units translate" (only 14 were sound), and "128 units with a full
triple" (twice — it counts TEXT). Each number was true; each implied claim was false.

**Two audits that would have caught all three, and cost minutes:**
1. **List the leaves your model refuses.** If the interesting ones are on that list, you have not
   proved what you think.
2. **Ask what your green gate actually COMPARES.** Two counters agreeing on zero is not agreement,
   and a gate is only as sharp as the numbers it is given.

★ Write the audit as a SCRIPT, not a sentence. Every one of this lane's real findings came from
running a check; none came from re-reading prose — including the prose I had just written.
