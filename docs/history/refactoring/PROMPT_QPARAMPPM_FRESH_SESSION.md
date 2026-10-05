# NEXT SESSION — close the `.qppm` Examples, and build the PPM semantics properly

Your job in one line, AS OF 2026-08-24: **prove the π/4 gadget at a MULTI-FACTOR Pauli axis, then
compose along the chain and instantiate at `DJ`.** Everything below is a green gate you can rely
on, a defect that is measured and pinned, or a design decision already settled with evidence.

⚠ The original one-liner — *"give the PPM leaves a real interpretation on `Circ.toBaseCom`, fix the
pass that deletes Cliffords, then prove the corpus"* — is kept in the sections below as HISTORY.
Its first two clauses are done; the third is the remainder above.

---

## ✅ STATUS 2026-08-24 — §4 STEPS 1, 2, 3, 3b DONE; STEP 4 IS PARTLY DONE

Commits `3ee49872`, `94ce6e01`, `c2f0646e`, `da9b801d`, `6e4840c6`, `3f2505b2`, `f16c5fef`,
`3bbbb0da`, `687e445f`. Read this before §1, which is now history rather than a live defect.

⚠ **THE ONE REMAINING TASK IS AT THE BOTTOM OF THIS SECTION** (step 4, "what is still not
covered"). Everything above it is a record of what is already true.

* **§1's Clifford deletion is FIXED.** `injectT`'s π/4 arm emits `CoherentPPM.quarterRot`, the
  measurement gadget. `MagicSpecies.yState` / `prepare |Y+>` exists, appended at the end of the
  inductive, and is **not** charged as magic (`MagicSpecies.isMagic` is the single decision point;
  `approxSources` and `prepMagics` route through it too).
* **Corpus regenerated.** Zero `frame(pi/2^k)` lines remain; 1032 S-type rotations became 2064
  measurements + 1032 `|Y+>` preparations. All five gates green (unit count 217→227, of which
  **+10 is another session's `.prog` edits to `cuccaro`/`modmult`, not this repair**).
* **⚠⚠ A SECOND DEFECT WAS FOUND UNDERNEATH, and §1's "half of every T-injection" UNDERSTATES it.**
  The NEGATIVE π/8 rotation was wrong on **every** branch: `injectTRot` prepares `|T>` whatever the
  sign, so it performs `exp(-iπP/8)`, and letting `r.neg` enter only as the sign of the
  S-correction fires on the branch that is already `T†`. Measured **0 of 120** branches correct,
  Born sums exactly 1 throughout. **108 of the corpus's 252 T-injections are negative.** Fixed by
  one unconditional `S†` (`exp(-iπP/8)·exp(+iπP/4) = exp(+iπP/8)`).
  ⇒ **THE RULE: a SIGN is a BRANCH.** The old validator's "all four branches ✅" meant all
  *outcome* branches; the sign is a *parameter*, and nothing ranged over it.
* **VERIFIED END-TO-END, not just by a counter.** `scripts/lean_checks/CheckCliffordsSurviveLowering.lean`:
  DJ **7 → 119 ground events** (57 meas, 62 frameP, 0 rot), Grover 970, MeasAdder 564.
  `refusalsAt djQppm djEnv` 12 → 0.
* **⚠ TWO GATES NOW FAIL THAT USED TO PASS, and neither is a regression** — bisected in
  `scripts/probes/BisectMeasCounters.lean`. (a) `specPPMCostOK` tests `declared == actual` while the
  emitter computes `.ite` as `x + y`, a documented resource CEILING ⇒ any unit with a compile-time
  `if` fails; the relation should be `actual ≤ declared`. (b) ground `magicT` is structurally 0
  (`.prepMagic _ _ => []`). ★ Both were invisible while a Clifford scored 0 on *both* sides —
  **two counters agreeing on zero is not agreement.**
* **⚠ `Lookup` cannot be lowered at all**: `eventsIn` dies with `deep recursion detected at
  'interpreter'`. PRE-EXISTING — the pre-repair artifact overflows identically, so it is
  `unaryQROMSegCoh`'s self-recursion, not the larger gadgets. `eventsIn` needs a worklist rewrite.
* **NEW VALIDATOR**: `scripts/validation/legacy/validate_ppm_quarter_arm.py` — general Pauli-product axis at
  1/2/3 data qubits, both signs, the nested S-correction with the ancilla site REUSED, the signed
  π/8 both shapes, and the reuse precondition (ancilla unentangled when handed back, worst defect
  8.9e-16). Seven negative controls, all firing.

* **STEP 3 IS ALSO DONE** (`c2f0646e`) — `FormalRV/QParamPPM/ToCirc.lean`, the `PPMSymN → Circ`
  arrow that `Circ.toBaseCom` then lowers. See §4 step 3 for the leaf dictionary and the measured
  refusal census. ⚠ Use `toCircFresh` (step 3b) — plain `toCirc` reaches 199/227 units but is
  SOUND on only 14 of them.

⇒ §2 (the semantics design) is unchanged and still correct; §2(b)'s leaf table now needs a fifth
row,
`prepMagic .yState a ↦ H a ⨾ S a`, and the `frameC` row is dead in practice since nothing emits
one any more.

**3b.** ✅ **DONE** (`6e4840c6`) — `toCircFresh` allocates the slots. Every site gets a distinct
slot and every LOOP TRIP its own block, so the index is an expression in the binder:
`mBase + base + (v - lo)·w + j`. Sound reach back to **199/227**.
* ⚠ Only `m` is freshened; the source `c` records are single-assigned by construction.
* ⚠ Three places drop bindings rather than guess (leaving a loop, leaving an `.ite`, an unbound
  site) — each REFUSES rather than resolving a `when` to a wire that may never have been written.
* ★ VERIFIED by unrolling the produced circuit (`scripts/lean_checks/CheckFreshSlotsDisjoint.lean`):
  **1118 record writes into 1118 distinct slots**, against 1428-into-30 before. The self-test
  distinguishes a binder-free slot from a binder-indexed one, and the three LIBRARY files are
  labelled VACUOUS rather than counted as passes.
* ⚠ STILL A CALLER OBLIGATION, uncheckable inside the arrow: data qubits, `ancBase`, `measAnc` and
  the `mBase` band must be pairwise disjoint.

**4. THE AGREEMENT THEOREM — mostly proved; the open part is flagged ← START HERE below.**

★ The composite has been validated end to end
(`.recycle_design/validate_ppm_composite_gate.py`): `H` on **384/384** outcome branches, `CX` on
**256/256** (two of its three rotations negative), Born exactly 1, three negative controls firing.
That run also factors the problem, and the factoring is the useful part:

| piece | status |
|---|---|
| (a) the DICTIONARY — the product of the symbolic rotations IS the gate | ✅ **already proved in the repo** (`gateRots_denote_applyNat`; `CheckGateDictionaryBridge` shows the symbolic dictionary IS the verified ground one). §M re-checks it numerically so a dictionary error and a gadget error cannot be confused. |
| (b) each `quarterRot` realises `exp(∓iπP/4)` **as a channel** | ⚠ **PARTLY OPEN** — see the split below. |
| (c) composition of (b) along the gadget chain | ⚠ open, but ordinary — `unitaryChannel_comp` exists. |

**(b) SPLITS IN TWO, and the algebraic half is DONE** (`f16c5fef`,
`FormalRV/QParamPPM/QuarterRotAlgebra.lean`, six theorems, all axiom-clean):

* ✅ **(b1) THE CORRECTION ALGEBRA.** `condCorr P m₁ * condCorr P m₀ = condCorr P (m₀ ⊕ m₁)` — the
  two independent `when`s ARE the `.correct [c, c+1] P` that `lowerRotN` writes, and they agree
  for a REASON (`P·P = I`) rather than by construction. Plus `neg_arm_flips_parity` (the `neg`
  arm is a third, unconditional factor) and `condCorr_odd_is_not_identity` (⚠ anti-vacuity —
  without it the compose theorem reads as "the corrections never matter").
* ✅ **(b2) THE CHANNEL IDENTITY — PROVED at the single-qubit `Z` axis** (`3bbbb0da`,
  `FormalRV/QParamPPM/QuarterRotChannel.lean`, seven theorems, all axiom-clean). All four
  measurement branches leave the data in `S|ψ⟩`; amplitudes `1/2, 1/2, i/2, −i/2`, each of
  modulus `1/2`, so every branch is reachable and the four Born weights sum to 1
  (`quarterRot_born_weights` — ⚠ the anti-vacuity line, since `∃ c` is satisfied by `c = 0`).
  ⚠ The amplitudes were cross-checked numerically: `ring` will close an equation whose two sides
  are wrong the same way.
* ✅ **(b2) ALSO PROVED AT THE `X` AXIS** (`687e445f`) — which is the other half of `H`, since
  `hRotsSym` compiles it to **Z, X, Z**. Amplitudes `(1+i)/4, (1+i)/4, (−1+i)/4, (1−i)/4`.
  ★ The target is written UNNORMALISED on purpose: `exp(-iπX/4) = (I - iX)/√2`, and a normalised
  one would put a second `1/√2` against `yKet`'s — `√2·√2 = 2` is not something `ring` knows.
  Folding it into the amplitude keeps `1/√2` linear and the amplitudes rational.
  ⚠ The Born line is correspondingly harder (`‖SXdataU ψ‖² = 2‖ψ‖²`, so a branch weighs `‖c‖²·2`)
  and is stated via `normSq` so no `√2` appears.
⚠⚠⚠ **AND BEFORE ANY OF THAT — READ THIS. A `.qppm` `assumes`/`ensures` CANNOT BE PROVED TODAY.**

`QppmFile.specs : List (String × List String)` (`QParamPPM/Ast.lean:76`) is **RAW TEXT**, and its
only consumers are the reader that splits it and the renderer that prints it back. There is **no
`specTriple`, no `SpecAST`, no obligation of any kind** in `FormalRV/QParamSpecPPM/`.
⇒ the semantic clauses are COMMENTS. `CheckQppmSpecs` checks the **resource** column only;
`CheckQppmClauseTransfer` checks **text** identity. **"227 units, 128 with a full triple" counts
units that HAVE THE TEXT, not units with a provable obligation.**

★ THE ROUTE, AND THE REUSE IS ALMOST FREE:
1. `QParamSpec/Parser.lean:1490` `parseSpecBlock (ctx) (unit) (ls : List String)` takes EXACTLY the
   `(unit, lines)` pair `QppmFile.specs` already stores. ⚠ It is `private`, and that file is
   heavily shared — get quiescence. ⚠⚠ It yields `SpecDecl` (`Core/SpecAst.lean:284`) but
   `specTriple` takes `SpecBlock` (`QParamAst.lean:194`) — TWO LIVE RAILS, do not conflate them.
   ⚠ Do NOT shortcut via the `.prog`'s already-parsed spec on the grounds that clause-transfer
   proves the text identical: that gate is a SCRIPT, not a Lean theorem.
2. The denotation is BUILT — `toCircFresh` then `Circ.toBaseCom`.
3. State `specTriple` over it; 4. prove by TRANSPORT from the proved `.prog` triple.

★ **SIMPLEST UNITS FIRST (owner, 2026-08-24).** `Gidney2025` is the LAST target — 51 units, 120
calls, 4 that do not translate. Start at `DJ`, or a single `primer` gadget whose rotations
are single-qubit. ⚠ `probe` is a CNOT ⇒ multi-factor axis ⇒ blocked on the item below.

* ⚠ **← START HERE. WHAT IS STILL NOT COVERED — the honest remainder.** Both proved axes are
  **single-qubit**.
  The MULTI-FACTOR axis (`Z⊗X`), which is what `cxRotsSym` emits and therefore what every `CX` in
  the corpus needs, is still validated numerically only (680/680 at 1/2/3 data qubits, both
  signs). Generalising means redoing §2/§4 with `pauliProj` at `Fin (2^n)` rather than concrete
  `Fin 4` matrices — ★ or, better, proving it once abstractly for any Hermitian `P` with `P² = I`,
  which is what the two concrete instances suggest is available.

★ Then instantiate at `DJ`: magic-free (`dj_program_prepares_no_magic`), its program translates
under `toCircFresh`, and its 54 record writes are all distinct.

⚠⚠ AND THE STANDING TRAP FOR WHOEVER DOES IT: **the corpus is DERIVED.** Any `.prog` spec fix ages
every `.qppm`, and only `CheckQppmClauseTransfer` can see it. I had to re-run `EmitQppmExamples`
TWICE this session for other sessions' `.prog` edits. Re-run it after any `.prog` change, not just
after a compiler change.

---

## 0. RUN THESE FIRST — four Lean gates and four validators, all green, all with firing self-tests

```
LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/CheckQppmRoundTrip.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/CheckQppmSpecs.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/CheckQppmClauseTransfer.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/CheckGateDictionaryBridge.lean
PYTHONIOENCODING=utf-8 python3 scripts/validation/legacy/validate_ppm_clifford_and_magic.py
PYTHONIOENCODING=utf-8 python3 scripts/validation/legacy/validate_ppm_quarter_arm.py
PYTHONIOENCODING=utf-8 python3 scripts/validation/legacy/validate_ppm_leaf_circuits.py
PYTHONIOENCODING=utf-8 python3 .recycle_design/validate_ppm_composite_gate.py
```

```
ALL 14 ARTIFACTS ROUND-TRIP EXACTLY — render (parse t) = t
ALL SPECS AGREE WITH THEIR PROGRAMS — 227 units across 14 files
EVERY .qppm SPEC IS ITS .prog SPEC, VERBATIM — 227 units, 128 with a full triple
THE SYMBOLIC DICTIONARY IS THE VERIFIED ONE across 38 cases
VERDICT: ALL PASS  (×4, one per validator)
```

⚠ **227, NOT the 217 this file used to say.** The extra ten are other sessions' `.prog` edits to
`cuccaro`/`modmult`, not anything in this lane. `128 with a full triple` is unchanged.

★ FOUR MORE, WORTH RUNNING WHEN YOU TOUCH THE LOWERING OR THE ARROW:
```
LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/CheckCliffordsSurviveLowering.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/CheckPPMToCircCoverage.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/CheckFreshSlotsDisjoint.lean
LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/CheckMSlotSingleAssignment.lean
```

⚠ **A green gate here is not a proved corpus.** These check text, counts and clause transfer. The
SEMANTIC column is what you are building — and it is now partly built: see the status block.

---

## 1. ✅ (HISTORY, FIXED `3ee49872`) THE BLOCKING DEFECT — the ground lowering DELETED every Clifford

⚠ KEPT FOR THE PATTERN, NOT AS A LIVE DEFECT — see the status block at the top of this file.
The measurements below are what the repair was made against.

`PPMSymN.events` and `eventsIn` both carry `| .frameC _ => []`, and `injectT` turns **every π/4
rotation into a `frameC`**. A CNOT is three π/4 rotations; an H is three more.

**MEASURED on DJ at `n = 3`: 12 Cliffords in, 0 out.** The two shipped counters reported it CLEAN —
`refusals` takes a `List Event`, so a dropped `frameC` produces nothing to count.

* `QParamSpecPPM/Spec.lean` now ships **`frameRefusals`**, the third member of the
  `refusals`/`callRefusals` pair, so `specPPMCostOK` REFUSES rather than pricing a gutted program.
* ⚠ It also breaks the MAGIC path: `injectTRot`'s S-correction is a `frameC`, so **half of every
  T-injection** loses its correction. (`injectTRot` is otherwise CONFIRMED correct — §2c.)
* ⚠ CONTRAST: `prepMagic` is also dropped, but that is **documented and deliberate** (ground
  `PPMStmt` records consumption via `useT`, not supply). `frameC` has no comment, no counter, no
  compensating path. Design decision vs defect.

### ★★★★ `injectT` IS A SECOND, LOSSY ROTATION RAIL

`Descent/LowerRotN.lean`'s `lowerRotN` already compiles **every** depth into ground PPM:

```
exp = 1 (π/2)  →  [.frame axis]                                   a Pauli frame
exp = 2 (π/4)  →  measure (P⊗Z_a) ; measure X_a ; correct [c,c+1] P
exp = 3 (π/8)  →  .useT ; measure ; .measureSel [c] (c+1) Y_a X_a ; correct
exp ≥ 4        →  headBlock ++ cascTail
```

`PPMStmt.measureSel` exists for exactly this — its docstring: *"the π/8 teleport block's two
branches need corrections differing by a π/4 rotation, which no outcome-affine Pauli frame can
express."* `lowerRotN` uses it; `injectT` reaches for the one constructor the lowering drops.

**Validated replacement arm** (validator §6, 32/32, no new constructor):

```
measP (r.axis ++ [anc .z]) -> m[0]
measP [anc .x]             -> m[1]
cond m[0] (frameP r.axis)
cond m[1] (frameP r.axis)
(if r.neg) frameP r.axis
```

★ `PPMSymN` has no parity condition (`.cond` takes one site; nesting gives AND, not XOR) — **but a
Pauli applied twice is the identity, so two independent `cond`s ARE the XOR parity.**

⚠ **ONE UNWRITTEN PRECONDITION**: the ancilla must be `|Y+⟩` — validator §5 pinned it (`|0⟩` 4/28,
`|+⟩` 8/32, `|Y−⟩` 8/32, **`|Y+⟩` 32/32**). `MagicSpecies` has `tState`/`cczState` and **no
`yState`**. Append one AT THE END of the inductive (never mid-inductive), teach
`MagicSpecies.pretty` and `File.lean`'s `prepare` production, and **do NOT count it in `magicT`** —
`|Y⟩` is a stabiliser state, so `CoherentPPM.lean:610` and `:761` must discriminate on the species
instead of matching `.prepMagic _ _`.

---

## 2. ★★★ THE SEMANTICS — settled design, do not re-litigate

### (a) It must be the CHANNEL column, not stabiliser

A distilled `|T⟩` is **not a stabiliser state**, so `StabilizerState` dead-ends at `prepMagic` —
which is the whole point of the layer. `CliffordPPMRules`' `hGadget`/`cnotGadget` are verified over
`StabilizerState` and are therefore **not** the general target.

Already built, do not re-derive:

| need | what exists | where |
|---|---|---|
| measurement | `pauliProj`, `_idem`, `_herm`, **`pauliProj_resolution`** (Σ = 1), `_orthogonal` | `PPM/Semantics/PPMDenote.lean` |
| T-injection | `tKraus_eq_smul_U`, **`tBorn_normSq_sum`**, **`tChannel_eq_unitaryChannel`** | `PPM/Semantics/GadgetChannel.lean` |
| T, both outcomes | `tGadget_denote_outcome_0`/`_1`, **`tGadget_outcome1_correction_bridge`** | `PPM/Semantics/PPMDenote.lean` |
| CCZ | `injectCCZ`, `cczKraus000_eq_smul_U` | `PPM/Semantics/GadgetChannel.lean` |
| Clifford leaves | `hGate_denote` (H, phase `−i`), `gateRots_denote_applyNat` | `PauliRotation/Correctness/` |
| composition | `unitaryChannel`, `unitaryChannel_comp` | `PPM/Semantics/GadgetChannel.lean` |

### (b) ⚠⚠ NO SECOND RAIL — extend `Circ.toBaseCom`; `BaseCom` needs NO extension

I built a parallel `PPMSymN → BaseCom` lowering (`toBaseComP`) by mirroring `Circ.toBaseCom` arm for
arm. **It is deleted** — rationale in commit `c33d42e5`; ⚠ the removal itself was swept into another
lane's `4962cb80`, so don't be confused finding it there. Two things were wrong and they are the
same thing: it breaks *one canonical path*, and **a mirror agrees with its original by
construction**, so its agreement theorem carried almost no physics — its own audit had to record
that it interpreted NO PPM-specific leaf at all.

★ **`Com` has exactly four constructors — `cskip`, `useq`, `embedU`, `meas` — and every PPM leaf
fits:**

| leaf | as `BaseCom`, no new constructor |
|---|---|
| `frameP P` | `embedU` of the Pauli product. ⚠ Semantically the frame IS applied; deferring it is an implementation choice that does not change the channel. |
| `frameC r` | `embedU` of the S-type Clifford (CNOT ladder ∘ `Rz` ∘ CNOT ladder for a product axis) |
| `measP P dst` | conjugate by a Clifford `V` with `V P V† = Z_q`, then `Com.meas q (embedU (X dst)) cskip`, then conjugate back — the record-wire trick `Circ.toBaseCom`'s own `measure` arm already uses |
| `prepMagic .tState a` | `embedU (H a ⨾ T a)` under a STATED `\|0⟩` precondition on `a` |

`Com.meas` taking two branches is what makes measurement honest — **both outcomes, never one lucky
branch.**

⇒ **Extend `Circ.toBaseCom`'s domain.** Those interpretations are the PHYSICS, so an agreement
theorem stated against them has content.

### (c) The branch/correction tables — derived and independently validated

From `scripts/validation/legacy/validate_ppm_clifford_and_magic.py` (state vectors + exact projectors, sharing
no code with the stabiliser machinery), each with a firing negative control:

```
H-teleport   X_dX_a = −1 → X on b        Z_dZ_a = −1 → Z on b          (40 cases)
CNOT         X on t = (Z_cZ_a) ⊕ (Z_a)   Z on c = (X_aX_t)             (8/8 branches)
T-injection  Z_dZ_anc = −1 → S           X_anc = −1 → Z    Born = 1    (all 4 branches)
```

★ The T table **confirms `injectTRot` on the nose** (`.cond m[0] (.frameC exp=2)` = S,
`.cond m[1] (.frameP r.axis)` = Z). The emitter's T-injection is correct; the LOWERING breaks it.
★ The H table also matches `QParamSpecPPM/CliffordBranches.lean`, derived independently in Lean.

⚠ **`CliffordPPMRules.outputB` IS A TRAP** — it reads a generator that still acts on `d` and `a`, so
it returns the **same value on all four branches**: right on one, wrong on three.
`hRule_truth_table` is fine (it is about the `+/+` branch), but anyone EXTENDING it gets silently
wrong answers. Use `CliffordBranches.effectiveB`, which searches the generated GROUP for an element
that is identity on `d`,`a`.

---

## 3. WHAT IS PROVED AND SAFE TO BUILD ON

| theorem | file | content |
|---|---|---|
| `toPPMSymN_denote` | `QParamPPM/Denote.lean` | `toPPMSymN` preserves the bit-VALUE column exactly, incl. measurement + feed-forward. ⚠ Both rails erase `H`/`Rz` — agreement is not faithfulness; `basisDefinedN` names the faithful fragment |
| `bridge_I`/`_X`/`_CX` | `QParamPPM/DictBridge.lean` | the symbolic dictionary IS the verified ground one. ⚠ `CX` needs `c ≠ t` — that is `opsOK`, and `bridge_CX_needs_distinct` exhibits the self-loop failure |
| `dj_artifact_is_the_compilation` | `QParamSpecPPM/DJTransport.lean` | `DJ.qppm`'s program IS `(toPPMSymN djProgC).compileGates.synthesise.injectT` |
| `dj_program_has_no_approximation_source` | same | DJ's error budget is ZERO, syntactically, with anti-vacuity |
| `synthEps_lt_one`, `nat_bound_unsound_or_trivial` | `QParamSpecPPM/SynthError.lean` | ⚠ the artifact's `within` bound denotes **0** — `GExpr` is ℕ-valued and `synthEps[·]` unbound. A ℕ bound is UNSOUND (0) or TRIVIAL (≥1); nothing between |
| H correction table + `outputB` trap | `QParamSpecPPM/CliffordBranches.lean` | 16 entries, all `[propext]` |

⚠ **`parse ∘ render` is NOT the identity on terms**: the reader collapses `PPMSymN.meas` into
`.measP` (both print the same line) and re-associates `.app`. So **`PPMSymN.meas` is unreachable on
the `.qppm` rail** — two constructors for one concept. Deleting it is a mid-inductive edit; read the
stale-olean memory first.

---

## 4. THE ORDER OF WORK

1. ✅ **DONE** — `injectT`'s π/4 arm is `quarterRot`; `|Y+⟩` added and not counted as magic.
2. ✅ **DONE** — corpus regenerated, five gates green, `refusalsAt` 12 → 0, Cliffords verified to
   reach the ground layer (DJ 7 → 119 events).
3. ✅ **DONE** (`c2f0646e`) — but read the shape, because it is NOT what §2(b) literally said.
   The arrow is **`PPMSymN → Circ`** (`FormalRV/QParamPPM/ToCirc.lean`), and `Circ.toBaseCom` is
   reused VERBATIM. Extending `toBaseCom` itself would have been a second lowering; going through
   `Circ` keeps one canonical path and still puts all the physics in the leaves.
   * Leaf dictionary, all validated in `scripts/validation/legacy/validate_ppm_leaf_circuits.py` BEFORE the
     Lean was written: `measP` = basis-change ; CNOT ladder onto a `|0⟩` ancilla ; measure ; undo
     (216/216 vs the exact projector `(I ± P)/2`, Born to 5.6e-16, ancilla back to `|0⟩` exactly);
     `prepMagic .tState/.yState` = `H;T` / `H;S`; `frameP` = the Pauli product. Four negative
     controls fire; the `|0⟩` ancilla is a stated PRECONDITION (`MeasAncZero`).
   * ⚠ `Circ` has **no Z, Y, S or T gate**, and `Rz q k`'s angle is always NEGATIVE. `Z ≐ Rz 0`,
     `S ≐ Rz 0 ; Rz 1`, `T ≐ Rz 2 ; Rz 0 ; Rz 1`, `Y ≐ Z ; X` — all up to global phase.
   * **REFUSAL CENSUS, measured over all 227 units** (`scripts/lean_checks/CheckPPMToCircCoverage.lean`):
     `rot 0`, `frameC 0`, `cczState 0`, `ppmRot 13`, `call 316`. `call` is structural — `toBaseCom`
     refuses one too; `ppmRot` is PHYSICAL and must stay refused (no exact Clifford+T form exists).
   * ★ **CALL `toCircFresh`** (step 3b below), which allocates the `m` slots. **199/227 units, and
     sound.** ⚠ Plain `toCirc` does NOT freshen: it reached the same 199 while only **14** were
     sound, because `recOf` sends `m[k]` to a FIXED wire and `Circ.toBaseCom` writes a record as an
     XOR into a slot presumed `|0⟩` — its own docstring says a slot must be written at most once.
     The corpus wrote **1428 `m` slots into 30 distinct ones** (`DJ` ×27, `Grover` ×161).
     ⚠⚠ I reported that 199 as if reach were correctness. It was not. The census now prints both
     columns so the two can never be confused again — **do not repeat that mistake.**
3b. ✅ **DONE** (`6e4840c6`) — `toCircFresh` allocates the `m` slots; see the status block.
4. **The agreement theorem — PARTLY DONE.** (a) dictionary already proved; (b1) correction algebra
   proved (`f16c5fef`); (b2) channel identity proved at the `Z` and `X` axes (`3bbbb0da`,
   `687e445f`). ⚠ **← THE OPEN PART**: the MULTI-FACTOR axis (`Z⊗X`, what `cxRotsSym` emits), and
   (c) composition along the chain. Full detail in the status block at the top.
5. **Then prove the corpus.** Start with DJ (magic-free: `dj_program_prepares_no_magic`), then
   Grover, then GE2021/Gidney.
   ⚠ **THE CEILING IS 128, NOT 227**: only 128 units have BOTH an `assumes` and an `ensures`, and
   `specTriple` reads a missing `ensures` as **False**. The other 99 have no triple to prove —
   `Lookup` (3) and the whole `ex_` lineage state **zero** of each. That is a `.prog`-lane job,
   not a PPM one. ⚠ The figure was `128 of 217`; the corpus is now 227 units after other sessions'
   `.prog` edits, and 128 is unchanged.
6. **Quantum control** still blocks `Shor`/`ShorLegacy` — one site each,
   `ctrl a (embed off (call …))`. Neither has a `.qppm` at all.

---

## 5. ⚠ TRAPS — all paid for; do not re-pay

* **`lake env lean --run` READS STALE OLEANS.** `lake build` the changed modules first.
* **`lake build … | tail` reports TAIL's exit code.** A FAILED build announces "exit 0".
* **`python3 - <<'PY'` EATS `\n`** — bit me twice, once TRUNCATING a file's tail. Use Write/Edit for
  source. Windows consoles also need `PYTHONIOENCODING=utf-8` for `✅`/`§`.
* **`mutual` ⇒ well-founded recursion ⇒ every `decide` gets stuck** (`WellFounded.fix` does not
  reduce in the kernel). Write normalisers as ONE structural recursion.
* **`partial def` is opaque to `rfl`/`decide`** — `eventsIn`, `callRefusals`, `frameRefusals` can
  only be `#guard`-evaluated. The lowering the spec layer actually calls cannot be reasoned about
  definitionally.
* **A self-test can test a FICTION.** `CheckQppmSpecs` asserted its bound reader against a unicode
  spelling nothing emits — passed while seeing no bound in the whole corpus. Lift fixtures from REAL
  artifact lines.
* **A tally is not a text.** The emitter's gadget-COUNT gate was blind to a reader that dropped every
  statement after a call.
* **Test EVERY branch.** My first T-injection probe fixed the ancilla readout to `+1`, tested half
  the branches, and printed a pass — caught only by its own `Born … (want 1)` line reading `0.5`.
  **Always print the normalisation and say what it should be.**
* **OTHER SESSIONS EDIT THIS TREE.** Commits landed interleaved with mine all session, every corpus
  `.prog` changed under me, `FormalRV.lean` held 49 lines of someone else's uncommitted work, and one
  lane's `git commit -a` swept up my staged deletion. `git log -3` before blaming yourself; commit to
  defend.
* ⚠ **The whole PPM layer is OUTSIDE the build graph** — `FormalRV.lean` imports neither `QParamPPM`
  nor `QParamSpecPPM`, and CI never runs `lake build`. Wire it in (2 lines) once
  `Shor/ProgramAdapters/Semantics/Core/CircGround.lean` is fixed — it fails pre-existing on missing
  `ifLt` alternatives + six `sorryAx`.

---

## 6. THE STANDARD

The owner's words, and they are the bar for this lane:

> **Don't cheat — the proof must be non-vacuous, built on a correct quantum circuit model, and it
> must model measurement / frame update correctly.**

I failed that once this session: I proved a channel-agreement theorem against a mirrored lowering and
headlined it "DJ AT PPM, PROVED". It was neither vacuous nor wrong, but it modelled no PPM leaf and
did not reach the artifact.

**Audit your own model before you headline it**: list the leaves it refuses, and if the interesting
ones are on that list, you have not proved what you think.
