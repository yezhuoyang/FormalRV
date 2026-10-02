# FormalRV/QParamSpec/ SPECIFICATIONS — the human-readable face of `FormalRV/QParamSpec/*.lean`

**This file is NOT a source of truth.** The specs are Lean objects: five instances of
`FormalRV.QParamSpec.GadgetSpec` (`FormalRV/QParamSpec/Norm.lean`, `structure GadgetSpec`), one per exercise.
Prose cannot be discharged by a proof; a record field can. Every line below therefore **CITES a
declaration by name** and adds only what the record cannot carry (the paper, the honest status, and
the defects found while writing it). *One gadget, one spec, one place* — where this file and the
Lean file disagree, **the Lean file wins** (`SPEC_NORM.md` rule 6), and the disagreement is a defect
to be reported, not resolved by reading harder.

Norm: `FormalRV/QParam/SPEC_NORM.md` — **W → S → A → R → N**, priority-ordered, every line present,
`none` a legitimate value, **a missing line is a defect**. All ∀-parametric; no spec names a
reference circuit; instantiation is `#guard` at small scale and never the claim.

**Review status:** the gate is RELEASED. The owner has said to finish the specs and proceed to
proofs. What used to be the REVIEW GATE at the bottom of this file is now
[§B WHAT CHANGED SINCE REVIEW](#b-what-changed-since-review) — every spec change from every lane, in
one place, each marked STRONGER / SHARPENED / CORRECTED / ⚠ WEAKENED / RECORDED.

**⚠⚠ BUILD STATUS — §D IS STALE AND ITS REPLACEMENT IS HERE. Measured 2026-08-17:
`lake build Exercise` is EXIT 0 at **8663 jobs**, ~14 min wall clock (a real build, not a replay),
0 `error:`, 0 `declaration uses 'sorry'`, 0 verifier REJECTs. The frozen-tree breakage §D/D12
describes is FIXED and every `FormalRV.QParamSpec.*` module now compiles. §D below is kept as history;
do not plan around it.**

**⚠ AND THE LEDGER BELOW IS STALE IN THE PESSIMISTIC DIRECTION on three rows.** Read the RECORD,
not this table: an exercise is closed when `GadgetSpec` is an inhabited term with no remaining
hypotheses. Measured 2026-08-17 — DJ `djSpecProved` **CLOSED**; MeasAdder `measAdderSpecProved`
**CLOSED (10/10, not 8/10)**; Grover `groverSpec_modulo_R_symbolic` has **one** hypothesis left
(`grover_R_count_symbolic`) because `grover_S` and `grover_A` are both discharged; Lookup **three**;
Shor **five**, one of them provably false. Full derivation:
`docs/history/refactoring/EXERCISE_CONSOLIDATION_PLAN_2026-08-17.md` §0.3.

**⚠ THE SURFACE SYNTAX CHANGED, 2026-08-17, AND NO `Circ` TERM MOVED.** The programs are now
`Exercise/programs/*.prog` in the one grammar of `FormalRV/QParamSpec/LANGUAGE.md` (`..<`, `at offset`,
`forH`, `if c[q]:`, `measure(q) → c[k]` and `prims` all deleted; declared widths, declared
classical widths and `@map` placement added). Every `.qprog` citation below should be read as
`.prog`. The rewrite was proved free by five `rfl`s against the old parser before it was removed,
so every spec in this file is about the same circuit it always was.

---

## §A THE LEDGER — exercise × {W, S, A, R, N} × status

A missing line must be visible **as** a missing line. This table is that view. Every cell names the
Lean declaration that carries the line; if a cell says `— MISSING —`, the norm says that is a
defect and it is one.

Legend:
`STATED` the obligation exists at the record's field type and `<x>Spec` typechecks against it.
`+PROVED` something about the line is discharged in the file (named in the notes).
`⚠FALSE` the line is provably false **of this program** — stated at full strength anyway, deliberately.
`⚠SLOT` the line has no field in `GadgetSpec` and rides in another slot as a named conjunct.
`⚠DEAD` the line is stated but its witness no longer discriminates — needs re-derivation.
`⚠ELAB` the `R` line goes through `elabAt`, which `FormalRV/QParamSpec/Norm.lean`'s own header forbids.
`✅DISCHARGED` the obligation is PROVED at the record's own field type, and a `*Spec`-slot pin
compiles it into that slot (which is what distinguishes a discharge from a lookalike).
`⚠REFUTED` the line is proved FALSE — a theorem, not an argument.

⚠ STATUS DATE **2026-08-16**. This table has been stale before; if you are reading it after a
build, re-derive it from `#verify_clean` output rather than trusting the cells.

| # | exercise | Lean object | W | S | A | R count | R depth | R space | N moves | N false-at |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | Deutsch–Jozsa | `FormalRV.QParamSpec.DJ` | `dj_W` ✅ | `dj_S` ✅ | `dj_A` ✅ (A1/A2/A3) | `dj_R_count` ✅ | `dj_R_depth` ✅ | — MISSING — | `dj_N_moves` ✅ | `dj_N_false_at` ✅ | 
| 2 | Grover | `FormalRV.QParamSpec.Grover` | `grover_W` **✅DISCHARGED** | `grover_S` STATED — **the suite's last open line** | `grover_A` **✅DISCHARGED** (`GroverAncilla.lean`) | `grover_R_count` ✅ ⚠ELAB; `grover_R_count_symbolic` **⚠FALSE** at `rknown := []` | `grover_R_depth` **✅DISCHARGED** ⚠ELAB | — MISSING — | `groverNmoves` STATED | `groverNfalse` STATED (3+3 disjuncts) |
| 3 | Measured adder | `FormalRV.QParamSpec.MeasAdder` | `measAdder_W` STATED | `measAdder_S` STATED (basis-only) — **OPEN, the hard one** | `measAdder_A` STATED (A1/A2) **+PROVED A2's Born reading** — OPEN | `measAdder_R_count` **✅DISCHARGED** (`hR_discharged`) | `measAdder_R_depth` ⚠ELAB — **conjuncts 1 and 3 DISCHARGED**, one open (the ASAP depth equation) | `measAdder_R_space` ⚠SLOT; `_split` stated beside it | `measAdder_N_moves` STATED (an instance of `S`) | `measAdder_N_false_at` **⚠ONE DEAD, ONE LIVE** |
| 4 | Lookup / QROM | `FormalRV.QParamSpec.Lookup` | `lookup_W` ✅ | `lookup_S` **⚠REFUTED — `lookup_S_false_at_demo`** | `lookup_A` STATED (implied by `S` — see §4) | `lookup_R_count` STATED | `lookup_R_depth` STATED ⚠ELAB | — MISSING — | `lookupNmoves` STATED | `lookup_N_refuted` ✅ |
| 5 | Vanilla Shor | `FormalRV.QParamSpec` (`shor_*`) | `shor_W` STATED — **⚠ADMITS A DEGENERATE BASE** | `shor_S` STATED | `shor_A` STATED (A1/A2 + one non-claim) | `shor_R_count` STATED — **`shor_R_holds` ⚠FALSE** | `shor_R_depth` STATED | — MISSING — | `shor_N_moves` STATED | `shor_N_false_at` **⚠HOLDS ⇒ `shor_N_refuted` REFUTED** |

### ⇒ WHERE THE FIVE STAND, AS A SENTENCE EACH

* **DJ — CLOSED, 9/9.** `djSpecProved` is an INHABITED `GadgetSpec`. The template for the rest.
* **Grover — 5 of 6.** `W`, `A`, `R_count`, `R_depth`, `N` discharged; **`grover_S` is the only
  open line in the exercise.** ⚠ `grover_R_count_symbolic` is separately FALSE at `rknown := []`
  and is a `costSymN`-DOMAIN problem, not a Grover problem.
* **MeasAdder — 8 of 10** (2026-08-16). `hLowers`, `hLoopsLive`, `hR`, `hRdepth`, `hRspace`,
  `hRsame`, `hNmoves` and — new today — `hNrefuted` are discharged; `measAdderSpec` itself is down
  to NINE hypotheses because `N_refuted` is now a field filled by `measAdder_N_refuted_holds`, and
  `measAdderSpec_sixSlotsFilled` is down to TWO. `hS`/`hA` are the hard semantic pair and **no
  proof in any MeasAdder column mentions `c_eval` yet**. ⚠ The `N` discharge required REPAIRING
  the field's CONTENT first — the shipped `N_false_at` was true of the corrected program. See §3.
* **Lookup — COMPLETE, as a REFUTATION.** `S` is false and now PROVED false, so
  `LookupObligations` is uninhabitable. That is the honest completion, not a failure.
* **Shor — COMPLETE, as a REFUTATION.** `NF4` HOLDS (`ShorNF4.shor_NF4_holds`), so
  `shor_N_refuted` is FALSE and `no_shorSpec_can_be_assembled`. ⚠ The cause is a shipped claim
  being false, not the program: `Shor.lean:500-503` asserts `OF_post` cannot return a positive
  order from outcome `0`, and `ofPost_at_zero` refutes it.

**What this table says out loud, and each item is expanded in its section:**

* **`R space` is MISSING in four of five.** `GadgetSpec` has `R_count`, `R_holds`, `R_depth`,
  `R_depth_holds` and **no `R_space` field**, while `SPEC_NORM.md`'s format is
  `count | depth | space`. §3 noticed and worked around it (`measAdder_R_space` rides in the
  `R_depth` slot as a named conjunct); §§1, 2, 4, 5 carry the space line in prose only. ⇒ The
  record itself has a missing line, and it propagates. **This is the highest-priority repair to
  `FormalRV/QParamSpec/Norm.lean`.**
* **THREE lines are ⚠FALSE and are stated at full strength anyway** — §4's `S`, §5's `R_holds`,
  and (new, 2026-08-16) §5's `N_refuted`. Each makes its `GadgetSpec` uninhabitable. That is the
  honest outcome of spec-first and it is not repaired by weakening the line.
  ⚠ Two of the three are now THEOREMS rather than arguments: `lookup_S_false_at_demo` and
  `ShorNF4.shor_N_refuted_is_false`. A refutation that is only argued is not a refutation.
  ⚠⚠ AND DO NOT "FIX" §5 BY NARROWING `shor_W` to exclude `a ≡ 1 (mod N)`. Narrowing `W` admits
  FEWER configurations, which WEAKENS every `W`-conditioned line (`S`, `A`, `R`) — the one
  forbidden direction. The conditional repair is supplied BESIDE as
  `shor_N_refuted_of_W_excluding_the_degenerate_base`; moving `W` is a spec change and the
  owner's call.
* **Three of five `R` lines elaborate**, which `FormalRV/QParamSpec/Norm.lean`'s own header forbids the
  `R` column outright. Structural, not chosen: `Layering.opSupports` has no symbolic form. See D3.
* **ONE `GadgetSpec` record is inhabited** — DJ's `djSpecProved`. The other four ship as ASSEMBLER
  FUNCTIONS (`groverSpec`, `measAdderSpec`, `lookupSpec`, `shorSpec`) taking their obligations as
  hypotheses; typechecking one proves the *shapes* are right, nothing about the circuit.
  ★ THE DEVICE THAT MAKES PARTIAL PROGRESS HONEST is a **slot pin**: a `def` that applies the
  assembler with the DISCHARGED obligations supplied and the rest still hypotheses. Then "4 of 10"
  is a TYPE, not a tally, and a discharge cannot be a lookalike. Examples now in the tree:
  `measAdderSpec_fourSlotsFilled`, `measAdderSpec_ofDepthEq`, `grover_A_fills_the_record`.
  Prefer these to prose whenever a lane closes some-but-not-all of a record.
* ⚠ **Two of the five exercises are now COMPLETE AS REFUTATIONS** (§4, §5). A refuted exercise is
  finished work: the deliverable was the truth about the program, and the truth is that the spec
  cannot be inhabited. Do not re-open them looking for a proof.

---

## §1 DEUTSCH–JOZSA

*Justifies:* `call` as oracle abstraction; the loop rules; phase kickback on the canonical path.

* **Program:** `FormalRV.QParamSpec.Programs.dj` (`FormalRV/QParamSpec/Programs.lean`, `def dj`).
* **Spec object:** `FormalRV/QParamSpec/DJ.lean`, namespace `FormalRV.QParamSpec.DJ`, assembled by `djSpec`.
* **Proof file (planned, does not exist yet):** `FormalRV/QParamSpec/DJ.lean` — today that file holds the
  elaboration demo, not the proofs. See D5.

| line | declaration | notes this file adds |
|---|---|---|
| W | `dj_W` (5 clauses) | ★ satisfiable: `dj_W_is_satisfiable`. Attributable negative control: `djEnvOverflow_violates_exactly_W5` proves W1–W4 hold there, so the falsification is caused by the absence of `a < 2ⁿ` and nothing else. |
| S | `dj_S`, read off by `probAllRecordsZero` | ★ `dj_decides_constancy` is the line that makes the word "Deutsch–Jozsa" appear in an obligation: at every `W`-admitted point, *record band all-zero* ⟺ *`f_a` constant*, in one query. |
| A | `dj_A` (A1 inputs `|0⟩`, A2 target `|−⟩`, A3 target ≠ `|0⟩`) | ⚠ A3 is **not** an independent guard — given A2 and `Tr ρ = 1` it follows. Kept for its documentary role; must not be counted as a third clause. A1/A2 **do** survive the *A-folded-into-S* probe: `dj_S` constrains only the record band. |
| R | `dj_R_count` / `dj_R_depth`, closed form `djCost` | see the divergence note below |
| N | `dj_N_moves` (incl. `CB ≠ CC`) / `dj_N_false_at` | |

**The oracle is a DEFINITION, so the promise is a THEOREM.** `FormalRV.QParamSpec.Oracles.djOracle` makes
`f_a(x) = a·x mod 2` a linear functional on 𝔽₂ⁿ, and `dj_promise` proves the dichotomy **as an
`↔`** — constant iff `a = 0`, otherwise `|f_a⁻¹(1)| = 2ⁿ⁻¹` exactly (`djF_balanced`, by the
fixed-point-free involution `x ↦ x ^^^ 2ʲ`). That is stronger than the textbook promise, which is a
disjunction *assumed* of an opaque box: here the decision problem is *identified*.

**⚠ `meas = n` IS THE COST MODEL'S COUNT, NOT THE PROGRAM'S.** `Circ.mzRecord` is
`measure q q ⨾ cif q (CX q rec ⨾ X q)`. `Circ.costSymN` prices `.cif` at its **body only**
(`CostSym.lean`, arm `| n, .cif _ b => if n == 0 then Circ.costSymN 0 b else none`), while
`Circ.toBaseCom` lowers `cif c b` to `Com.meas c b cskip` (`GateLangLower.lean`, docstring at the
head of the file) — a real measurement node. So the `S`-path lowering of this program holds `2n`
measurement nodes against the `R`-path's `n`. **`dj_R_count` as stated is TRUE** — it is an equation
about `Circ.costSym`'s output — **but it may not be read as "the program measures `n` times".**
This is the one place the norm's two independent paths disagree about the same program. `costSymN`
is frozen; recorded, not repaired.

**⚠ Zero-trip guard.** `GadgetSpec.loopsLive` is vacuous here (D3), compiled as
`loopsLive_is_vacuous_on_the_elaborated_term`. The lane's repair is the extra obligation
`DJObligations.loopsLiveSource`, which is **also** blind to the oracle's own
`forRange i ∈ [0,n)` — `loopsRun` has no `.call` arm. It is `W1` (`0 < n`) that actually excludes
the degenerate point, and `djEnvZero_is_a_real_degeneracy` compiles that the point is a real
degeneracy (two Clifford gates, zero measurements) rather than assuming it.

**⚠ Nothing is discharged.** `DJObligations` has nine fields and zero are proved; the four payoff
theorems of §8 are statements about a hypothesis. `#verify_clean` accepting them says nothing about
the circuit until the bundle is inhabited.

**Paper.** Deutsch–Jozsa 1992 (textbook). Internal purpose: the `call` mechanism as oracle
parameter.

---

## §2 GROVER, ONE SOLUTION

*Justifies:* nested loops; `inv` (compute–uncompute); a parametric (n−1)-controlled gate built from
`CCX` chains + ancillas — multi-control as a GADGET, not new syntax.

* **Program:** `FormalRV.QParamSpec.Programs.grover` (with `groverDiffusion`), oracle closure
  `groverOracle → mcz → andChain` in `FormalRV.QParamSpec.Oracles.exerciseGadgets`.
* **Spec object:** `FormalRV/QParamSpec/Grover.lean`, namespace `FormalRV.QParamSpec.Grover`, assembled by
  `groverSpec`.

| line | declaration | notes this file adds |
|---|---|---|
| W | `grover_W` / `groverW` / `GroverW` | inhabited twice — `grover_W_is_inhabited` (`n = 2`) and `grover_W_is_inhabited_with_a_live_chain` (`n = 4`, where the chain, the ancillas and the `.inv` are all live). `grover_W_separates` keeps it from being trivial. |
| S | `grover_S` / `groverS`, exact `sin²((2k+1)·θ)` with `sin θ = 2^(−n/2)` | read as the record-band **marginal** `tr(P_s · ρ_out)`, not as a diagonal entry — the diagonal reading is stronger but true only if `A` holds, and an `S` that needs conditions absent from `W` is forbidden. |
| A | `grover_A` / `groverA` | ⚠ **not literally "after every diffusion"** — it is "after `t` diffusions and a full record readout", read off the program run at `k := t`. The implication *(stated `A`) ≥ (prose `A`)* is ARGUED in the file's header and is **neither compiled nor proved**. |
| R | `grover_R_count`, `grover_R_count_symbolic`, `grover_R_depth`, closed form `groverCost` | see the two traps below |
| N | `groverNmoves` / `groverNfalse` | |

**⚠ The `R` trap, and it is the sharpest thing in this exercise.** `grover_symbolic_cost_is_blocked`
proves `Circ.costSym` is `none` at `rknown := []` — `mcz` uncomputes its chain with `.inv`, and
`costSymN` is `none` on `.inv`. `grover_rknown_pin_reopens_the_symbolic_cost` proves the escape
hatch is a **permissive constant**: at `rknown := [("n", 2)]` — a value the record's own `rknown`
field admits — partial evaluation folds `mcz`'s compile-time `ite` to the chain-free `CZ 0 1` branch,
no `.inv` survives, and `costSym` SUCCEEDS. The file then pins `Circ.costN?` of that term at an
environment claiming `n = 5` to `{toff := 0, meas := 5}` — **a five-qubit Grover with zero
Toffolis**. ⇒ Pinning the LOOP BOUND in `rknown` buys a green `R_holds` for a content-free cost
claim. `Norm.lean` forbids it in prose and nothing enforces it.

**⚠ The prose count under-counted by a factor of two, and the correction is in the record.** The
defined `groverOracle` contains a SECOND `mcz`, so the true per-iteration cost is `4(n−2)` Toffoli,
not `2(n−2)`, and the X-mask cost is `2·zeroBits(s,n)` — `s`-dependent. `groverCost` carries the
closed form; §7 pins it at five parameter points.

**⚠ `hs : s < 2^n` is DECORATIVE.** The elaborate reads `s` only through `GPred.testBit s i` for
`i < n`, and so does `recProj`; the file's `#guard` block pins
`groverElab 3 2 5 3 6 = groverElab 3 2 13 3 6`. Every obligation at `s` is the same proposition as
at `s % 2^n`. Kept (rule 8 forbids silent deletion) but no longer advertised as load-bearing.

**⚠ The `n = 2` configuration compiles the exercise away.** At `n = 2` the `ite` erases the AND
chain, the ancilla band, the `.inv` and every Toffoli; `groverA` becomes `∀ j < 0`; and `W`'s
`hanc`/`hrec` constrain a parameter the circuit never reads. `groverNmoves` is **still stated at
`n = 2`**, because that is the point where Grover is exact and provable by hand — so the movement
claim exercises no ancilla. This is the weakest-evidenced line in §2.

**⚠ `N` did not guard `S`, and the repair is three real obligations.** Literal deletion test in the
file's header: replace `groverProb n k` by `groverProb n (k+1)` inside `groverS` — a formula wrong at
every `k` — and the original `grover_N` was UNCHANGED and still true. `groverNfalse_S_shifted`,
`groverNfalse_A_band` and `groverNfalse_R_blind` are the added disjuncts that name configurations
where the spec is false **on the circuit**. Their refutations are real work, not free.

**Paper.** Grover 1996. Internal purpose: no multi-control primitive needed — the AND-chain gadget
suffices parametrically.

---

## §3 MEASUREMENT-BASED-UNCOMPUTATION ADDER

*Justifies:* `measure` + `cif` as first-class syntax; the measured channel on the canonical path;
`A` as its own spec category.

* **Program:** `FormalRV.QParamSpec.Programs.measAdder = call "gidneyAddMeasured" [n, cb]`, resolving in
  `GidneyPrograms.gidneyGadgets` to `gidneyForward ⨾ finalCxCascade ⨾ gidneyMeasReverse`.
  Interleaved layout, base 0: `read i = 3i`, `target i = 3i+1`, `carry i = 3i+2` (the repo's own
  `read_idx`/`target_idx`/`carry_idx`, reused).
* **Spec object:** `FormalRV/QParamSpec/MeasAdder.lean`, namespace `FormalRV.QParamSpec.MeasAdder`, assembled by
  `measAdderSpec`.

| line | declaration | notes this file adds |
|---|---|---|
| W | `measAdder_W` (`2 ≤ n`, `3n ≤ dim`) | the input-state precondition cannot live in `W` (`W : Nat → VarEnv → Prop` has no state argument); it is `Encodes`. |
| S | `measAdder_S` | stated on COMPUTATIONAL-BASIS inputs, plus the frame. Same `S` as Cuccaro; the exercise's point is a different `A` and `R`. |
| A | `measAdder_A` — A1 per-branch, A2 outcome-averaged (the channel) | ★ `measAdder_A2_gives_zero_born_probability` proves A2 has the physical reading it claims. ★★ **A2 is true at full channel strength while the coherent reading of `S` is false** — a measure-and-reset cleans the wire perfectly and destroys the coherence perfectly. That is why `A` may never be folded into `S`, demonstrated rather than asserted. |
| R | `measAdder_R_count` (symbolic, `Circ.pevalAt`), `measAdder_R_depth` (⚠ elaborates), `measAdder_R_space` (⚠SLOT, two-sided), `measAdder_R_same_object` | `R_space` and `R_same_object` ride in the `R_depth` slot as named conjuncts because `GadgetSpec` has no `R_space` field. `measAdder_R_same_object` welds the two R-objects; without it "count" and "depth" are claims about two circuits nothing relates. **✅ `R_count` and `R_same_object` are DISCHARGED** (`hR_discharged`, `hRsame_discharged`); `R_depth` has conjuncts 1 and 3 discharged (`measAdder_R_depth_supports`, `measAdder_R_depth_ops`) and one open. |
| N | `measAdder_N_moves` / `measAdder_N_false_at` (a FOUR-limb DISJUNCTION at `n = 1`: count, ASAP depth, operation count, footprint) | ✅ **`N_refuted` IS DISCHARGED, 2026-08-16** — `measAdder_N_refuted_holds`, and `measAdderSpec` no longer takes `hNrefuted` (NINE hypotheses, not ten). ⚠ The field CONTENT was repaired first: the old `_coherence ∨ _width_one` disjunction is TRUE of the corrected program, so its refutation was unprovable. Both limbs survive, re-polarised, as `measAdder_coherence_at_n2` / `measAdder_S_at_width_one` (positive properties, believed true, OPEN) with `measAdder_N_retired` carrying their disjunction — see below. |

⚠ **2026-08-16 CORRECTION TO THIS SECTION'S OWN `N` ROW.** The row used to read "both disjuncts are
DEAD". That is right for `_coherence` and WRONG for `_width_one`: the width-one configuration
survives on its SECOND route (at `dim = 3` or `4` the program writes wires 3 and 4, outside the band
its own `n` licenses, and `pad_u` off the register is the ZERO matrix). What died is only that
disjunct's FIRST route, the `CX 2 2` annihilation — and `MeasAdder.lean`'s docstring asserted that
dead route for two sessions after `:657` of the same file proved it absent. Fixed there too.

★ **A NEAR-MISS WORTH CARRYING FROM THE `R` COLUMN.** `14n − 6` is the `opWires` LENGTH
(`measAdder_R_depth_ops`) **and** the `cliff` field of `measAdder_R_count`, and the two are NOT the
same claim: `Circ.costN?` charges the release's `CZ` as `cliff := 3` while `Layering.opSupports`
emits ONE entry for it. Per gadget the two columns disagree everywhere; they coincide on the total
by arithmetic accident of this program. A lane that "reuses" the cost theorem for the ops conjunct
would be proving the wrong thing.

### ⚠⚠ THE PROGRAM WAS CORRECTED (2026-08-14, with owner authorisation) AND §3's `N` LINE HAS NOT CAUGHT UP

VERIFIED IN THE SOURCE TODAY. All three release cells — `gidneyMeasLastRev`,
`gidneyMeasInteriorRev`, `gidneyMeasFirstRev` — now end in
`measANDNRelease r t c = H c ⨾ measure c c ⨾ cif c ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)`
(`FormalRV/Shor/Program/GidneyPrograms.lean`, `private def measANDNRelease`). The X-basis release
with the negated-input phase fixup that `A` always specified **is in this program now**. The
superseded Z-basis `Circ.mz` release survives only as `zBasisReleaseOLD`, a named negative control
called by nothing.

| what §3 used to say | status |
|---|---|
| `A`: the three cells end in `Circ.mz`, "no Hadamard, no `CZ`" | ☠ **CLOSED** — the fixup is in the program. |
| `R` count `8n−6` Clifford | ⚠ **MOVED to `14n−6`** (`+6` per release cell × `n`). ★ `n` Toffoli, `7n` T, `0` rotations, `n` measurements are ALL UNCHANGED — the correction is Clifford-only, so the papers' headline metric does not move. |
| `R` depth `7n−4` against `10n−6` operations | ⚠ **STALE AND NOT RE-DERIVED.** No honest number can be given until `ExH.circDepth`/`opWires` are reachable again. Flagged, not quietly kept. |
| `N` false-at (1): the shipped program decoheres a `(2,2)`/`(0,0)` off-diagonal at `n = 2` | ☠ **DEAD AS A WITNESS.** That refutation ran on the Z-basis release. ⚠ `GE2021/AdderWeldObstruction.lean` is NOT thereby refuted: it proves the FROZEN Z-basis object and the physical channel differ, and that remains true *of the frozen object*. |
| `N` false-at (2): `n = 1`, `CX 2 2` annihilates a basis half | ☠ **DEAD AS A WITNESS.** `gidneyLast`/`gidneyMeasLastRev` now guard the `3·(i−1)+2` chain `CX` with `ite (nonzero i)`; `FormalRV/QParamSpec/Core/WireCensus.lean` §7 measures `aliases (instAdder 1) = []` with two attributable negative controls. ⚠ `W`'s `2 ≤ n` still stands, on two surviving facts: the single carry is released TWICE at `n = 1`, and wires 3/4 lie outside `[0, 3·1)`. |
| "a PROGRAM defect only an owner may fix" | ✔ The owner authorised the fix; it landed in `FormalRV/`. The division of labour held: `FormalRV/QParamSpec/` stated the defect, `FormalRV/` was corrected. |

⇒ **§3's `N` line HAD no live falsifier. IT DOES NOW, AND IT IS CLOSED (2026-08-16).**

The paragraph above — "re-deriving `N` for §3 is owed before any proof of `measAdder_N_refuted`
means anything" — was correct and has been acted on. `measAdder_N_false_at` is re-derived on the
`R` COLUMN at `n = 1`, where the degeneracy is not a matter of opinion: the forward loop has zero
trips, both incoming-carry truncation guards fire `skip`, and the single carry is released TWICE.
Four limbs, all four refuted by closed `Circ` computations in `FormalRV/QParamSpec/MeasAdder.lean` §5c:

| limb | claimed at `n = 1` | actual | refutation |
|---|---|---|---|
| count | `t 7 / toff 1 / cliff 8 / meas 1` | `t 7 / toff 1 / cliff 17 / meas 2` | `measAdder_R_count_is_false_at_width_one` |
| ASAP depth | `12·1 − 5 = 7` | `15` | `measAdder_depth_false_at_width_one` |
| operations | `14·1 − 6 = 8` | `16` | `measAdder_ops_false_at_width_one` |
| footprint | `⊆ [0, 3)` | touches wire `4` | `measAdder_space_false_at_width_one` |

⇒ `measAdder_N_refuted_holds : ¬ measAdder_N_false_at`, and `measAdderSpec` supplies the field
itself — the record is down to NINE hypotheses and `measAdderSpec_sixSlotsFilled` down to TWO
(`hS`, `hA`).

**⚠ AND THE TWO OLD LIMBS ARE KEPT, NOT DELETED.** Silently dropping them would have been the spec
change rule 8 forbids, so they are re-polarised in place:
* `measAdder_coherence_at_n2` (was `_coherence`) — POSITIVE PROPERTY, believed TRUE, OPEN. Both
  branches satisfy the ANDN invariant `c = r ∧ ¬t` at every release, so the X-basis fixup sign is
  `+1` on both sides of the outer product and the branches ADD.
* `measAdder_S_at_width_one` (was `_width_one`) — POSITIVE PROPERTY, believed TRUE, OPEN. Its one
  surviving route is REFUTED, compiled: `MeasAdderSpace.measAdder_cx24_at_dim3_is_proj0` shows the
  out-of-band `CX 2 4` at `dim = 3` is `pad_u 3 2 proj0`, a PROJECTOR, and
  `cx_out_of_band_channel_is_identity` shows it is the IDENTITY on the state the program is in
  there (wire `2` just released to `|0⟩`). On basis states the `n = 1` object IS a one-bit adder,
  frame clause included.
* `measAdder_N_retired` carries their disjunction, so the retired field is still an object.

**★ A NEW, LIVE, OPEN FALSIFIER IS NAMED:** `measAdder_N_false_at_coherence_width_one`. At `n = 1`
wire `2` is released TWICE, so the ANDN invariant is BROKEN at the second release: the ket `(1,1)`
sits at `(r,t,c) = (1,0,0)` and the bra `(0,0)` at `(0,0,0)`, `c ⊕ (r ∧ ¬t)` is `1` against `0`, the
fixup signs are `−1` and `+1`, and the off-diagonal is ANNIHILATED. ⇒ COHERENCE fails at `n = 1`
even though the VALUE does not. ⚠ It is deliberately NOT a limb of `measAdder_N_false_at`: it is
argued, not proved (refuting it needs `c_eval` through two `H`s, two `measure`s, two `cif`s and a
`CZ` on an `8 × 8` complex matrix), and an unproved limb would make `N_refuted` unprovable again.

**⚠ AND `FormalRV/QParamSpec/MeasAdder.lean`'s OWN HEADER IS NOW STALE IN THE OPPOSITE DIRECTION.** Its
headline block (the "⚠★★★★★ THE ONE THING A READER MUST KNOW" section) still asserts that all three
cells "end in `Circ.mz` … No Hadamard. No `CZ`." That was true when the spec was written and is
false today. The prose in *this* file is the corrected one; the Lean header needs the same
correction. Owned by the §3 proof lane. See D14.

**⚠ Why the original defect survived so long, and this is worth keeping.** The correction is
INVISIBLE to every value-level test: `Circ.runAt` maps `.H` to the identity and `ctrl r (Rz t 0)` to
the identity, so `X t ⨾ CZ r t ⨾ X t` is exactly the identity on bit values and the corrected adder
is bit-for-bit the old one on the value rail. Two fuzz corpora (200 random inputs at `n = 10`, 100 at
`n = 24`) and three syntactic welds all passed BEFORE and AFTER. No value test could have caught it,
and none did.

**Paper.** Gidney 2018, *Halving the cost of quantum addition* (arXiv:1709.06648); GE2021
`main.tex:595` (measurement-based uncomputation).

---

## §4 WINDOWED TABLE LOOKUP / QROM

*Justifies:* the `arrs`/table mechanism; unary iteration as nested loops; the `R` exponential-count
regime.

* **Program:** `FormalRV.QParamSpec.Programs.lookup` = `X(ctrl) ⨾ call "unaryQROMCoh" […]`.
  ★ **CHANGED 2026-08-16** — was `unaryQROM`; see the adjudication below.
  ⚠ There is no `FormalRV/QParamSpec/Lookup.lean` (D5).
* **Spec object:** `FormalRV/QParamSpec/Lookup.lean`, namespace `FormalRV.QParamSpec.Lookup`, assembled by
  `lookupSpec`. ⚠ It is a **FAMILY indexed by `(d, tbl)`** — see the `rknown` residual below.

| line | declaration | notes this file adds |
|---|---|---|
| W | `lookup_W` / `lookupW` / `LookupW` | inhabited: `lookupW_is_inhabited`. Every degeneracy clause is DEMONSTRATED, not asserted — see the four compiled traps below. |
| S | `lookup_S` / `lookupS` — the COHERENT load, for every address simultaneously | ★ **PROVED AT THE DEMO POINT** (`lookup_S_holds_at_demo`), **FALSE of the SUPERSEDED program** (`lookupOLD_S_false_at_demo`), **OPEN ∀ `dim`/layout/`W`/`d`.** The line was never weakened. `lookup_S_classical` is the per-address reading and is explicitly marked NOT a substitute (rule 8). |
| A | `lookup_A` | ⚠ **`A` IS IMPLIED BY `S` HERE.** Given the `W` band clauses and `cleanInput`, the ideal output `loadAt` is `false` at every ancilla and `true` at `ctrl` for every address, so a discharge of `S_holds` would give `A_holds` free. `A` has independent content on THIS gadget only while `S` is unproved. "Never folded into `S`" is about PLACEMENT, not content. |
| R | `lookup_R_count` / `lookup_R_depth`, closed form `lookupCost`, family form `lookup_R_count_at_every_d` | ★ Unlike §2 and §5, `R_holds` here is SATISFIABLE. |
| N | `lookupNmoves` / `lookupNfalse` | ⚠ two holes, below |

### ★★★★★ THE `S` LINE: A SPEC-FIRST REFUTATION, THEN A PROGRAM REPAIR (2026-08-16)

**Until 2026-08-16 this heading read "`S` IS FALSE FOR THE PROGRAM §4 NAMES".**  It was correct.
`unaryQROM → unaryQROMSeg`'s ancilla release was `Circ.mz`, a computational-basis measure-and-reset.
At the release the ancilla holds `ctrl ∧ addr_{d−1}`, and the program opens with `X(ctrl)`, so the
top-level release **measured `addr_{d−1}` exactly**; the right-hand side of the coherent equation is
pure and the left-hand side was a mixture as soon as the amplitude had support in both address
halves.  That refutation is not deleted — it is re-run, in `FormalRV/QParamSpec/Lookup.lean` §10a-bis,
against the superseded program under the name `lookupProgOLD`.

**The adjudication was PROGRAM, not spec**, on three grounds: a QROM read is coherent by definition
(that is what unary iteration is for, and every call site feeds it a superposed address); the
Z-basis release is not paper-faithful either (GE2021 cites Gidney 2018, whose AND-uncompute is
**X-basis** plus a classically-controlled `CZ`); and the repo had already made the same call on the
same defect class for `measAdder` on 2026-08-14.

**The repair** is the gadget name in `Exercise/programs/Lookup.qprog` — `unaryQROM` ⟶
`unaryQROMCoh` — the SAME recursion and leaf with Gidney's X-basis measured AND-uncompute in place
of `Circ.mz`.  ⚠ No frozen file was edited: both corrected gadgets already existed in
`GidneyPrograms.lean`.  The two surface ports (`Core/Programs3.lean`, `Core/WireCensus.lean`) moved
with it, and `ProgramsQ.lean`'s library gate keeps the `.qprog` and the frozen library in step.

**What is now proved** (§10a-ter): `lookup_S_holds_at_demo : lookupS 1 demoTbl 4 demoEnv demoCom` —
the unweakened `S`, on the shipped lowering, for an arbitrary amplitude vector and an arbitrary
clean surrounding basis state, at the file's own admissible configuration.
`the_release_is_exactly_what_S_separates` states it beside the old program's refutation: ONE spec,
ONE configuration, TWO programs one gadget name apart.

**What is NOT proved**: `S` ∀ `dim`, ∀ layout, ∀ `W`, ∀ `d`; `LookupObligations` is still not
inhabited.  The obstruction is the elaborator (residual (a)), not the physics — the ∀-everything
channel theorem for this gadget already exists as
`GE2021/QROM/CoherentReader.qromXCoh_channel_parametric`, and the missing piece is a bridge from
`elabAt` to it.

⚠ **THE REPAIR WAS NOT FREE, AND AN EARLIER DRAFT SAID IT WAS.** The frozen gadget's own note reads
*"Clifford only … no resource claim moves"*, which is true of the Toffoli and T claims and **false
of the Clifford one**: the release goes from `measure ; cif (X)` (1 Clifford) to
`H ; measure ; cif (H ; CX ; H ; X)` (5 Clifford), the per-node tally rises `3 → 7`, and
`lookupCost.cliff` is now `7(2^d − 1) + 1 + Σ_k popcount_W(T[k])`. `toff`, `t`, `meas`, `rot`,
`toffoliDepth` and `maxLayerWidth ≤ 1` are all unchanged. ⚠ A SECOND line moved that no draft
predicted: `lookupFuel`, `6d + 7 → 6d + 10`, because the release body is longer.

**⚠ Consequence for the file's own green count.** Of its theorems, three —
`lookupSpec_prog`, `lookupSpec_aenv`, `lookupSpec_S_on_the_circuit` — are conditionals on
`LookupObligations`, whose antecedent is unsatisfiable. `#verify_clean` accepting them says nothing
about the program.

**The four `W` clauses the prose did not have, every one COMPILED rather than asserted.**
`1 ≤ d` (`d_zero_is_a_real_degeneracy` — at `d = 0` the elaborate has zero Toffoli and zero
measurement); `1 ≤ W` (`W_zero_is_table_blind` — the same term for two disjoint tables);
`∀ k < 2^d, T[k] < 2^W` (`overwide_word_is_indistinguishable` — `[5,2,3,0]` and `[1,2,3,0]`
elaborate identically at `W = 2`, because the leaf drops bits at or above `W`); `1 ≤ posStride`
(`stride_zero_collides`). The arity clause is backed too: `short_table_is_indistinguishable` —
`[1,2,3]` and `[1,2,3,0]` are the SAME TERM at `d = 2`, because `ArrEnv` is a total function and
`List.getD` pads with `0`.

**⚠ The `R` count in the earlier prose was a different construction's number.** `2^w − w − 1` is not
this gadget; the gadget this program calls costs `2^d − 1` Toffoli, which the repo's own
`toffoli_unaryQROMAt` agrees with, and `lookupCost` is pinned against `Circ.cost?` of the real
elaborate at eight points and against the symbolic rail at four more. The earlier prose also omitted
the `2^d − 1` MEASUREMENTS — the very count that would have made the `S` defect visible from the
resource side alone — and the Clifford term, the only place the TABLE enters the cost.

**⚠ Three residuals this lane could not close.**
*(a) `rknown` must carry `d`* — `unaryQROMSeg` recurses through `Circ.call` and `costSymN` is `none`
on a `.call`, so there is no loop node to sum over; `rknown_must_carry_d` compiles the necessity.
∀-`d` is recovered by quantifying over the family (`lookup_R_count_at_every_d`). ⚠ WEAKENING,
structural.
*(b) `lookup_R_depth` goes through `elabAt`* and at `d = 0` is CONTENT-FREE: `Layering.supportsOf`
swallows a failed walk with `.getD []`, so `(toffoliDepth, maxLayerWidth) = (0,0)` is both the true
answer and the failure mode, and `lookupRdepth` carries no `W` to exclude `d = 0`.
*(c) `loopsLive` is vacuous at BOTH levels here* — see D10; this file deliberately has NO
`loopsLiveSource` field, because adding one would be a field that guards nothing.

**⚠ `N` has two holes and they are not repaired.** (i) All five `false at` disjuncts are ALREADY
refuted elsewhere in the file (`lookupProg_is_not_comReady`, `lookupW_refusals_are_attributable`,
`lookupCost_sees_the_table`), yet `LookupObligations.N_refuted` still carries them as an obligation —
`N` is the one category §4 could close outright, and the ledger says otherwise. (ii) **Not one
disjunct tests the `S` line**: nothing in `N` fires if a later hand swaps `lookupS` for
`lookup_S_classical`, which is exactly the substitution rule 8 exists to block. The protection is
prose only.

**Paper.** GE2021 `main.tex` (Babbush QROM read, windowed lookup additions). ⚠ The G2025
`main.tex:991-996` citation, which supports the `2^n − n − 1` count, belongs to a DIFFERENT
construction; kept with the discrepancy named rather than deleted. The GE2021 *unlookup* variant
(release at `2√(2^w)`) is NOT this exercise.

---

## §5 VANILLA SHOR

*Justifies:* everything at once — the assembly test.

* **Program:** `FormalRV.QParamSpec.Programs.shor`. ⚠ A deliberate SIBLING of the frozen
  `FormalRV.Shor.Program.shorProgram`, not that term.
* **Spec object:** `FormalRV/QParamSpec/Shor.lean`, namespace `FormalRV.QParamSpec` (`shor_W`, `shor_S`,
  `shor_A`, `shor_R_count`, `shor_R_depth`, `shor_N_moves`, `shor_N_false_at`), assembled by
  `shorSpec`.
* **The spec is `FormalRV/QParam/SPECS_SHOR.md` §I (V0–V5), CITED NOT RESTATED.** Everything below is
  an Exercise-specific ADDITION or a correction to §I.
* ⚠ There is no `FormalRV/QParamSpec/Shor.lean` (D5).

### ⚠⚠ THE RECORD IS UNINHABITABLE, AND THAT IS THE HONEST STATUS OF §5

`shorSpec` is a FUNCTION taking eight obligations, so it typechecks with no proof — but one of them,
`shor_R_holds`, is **provably false**, so the function can never be applied and
`GadgetSpec.S_on_the_circuit` can never be instantiated for Shor. §5 delivers a well-formed
OBLIGATION SET, not a discharged object, and the block is on the RESOURCE path, in the cost model,
not in this suite. Stated here rather than left to be discovered inside a proof.

**W⁺ — the `prim` gap is CLOSED, and the LIVE gap is a different one.** *(This section previously
said "three of the four stages are `prim` names" and described a live `prim` dictionary gap. That
was true of the FROZEN `FormalRV.Shor.Program.shorProgram`, whose first stage really is
`prim "npar_H" [var "m"]`, and **FALSE of `FormalRV.QParamSpec.Programs.shor`**. Re-verified independently
today: `FormalRV/QParamSpec/Programs.lean` and `FormalRV/QParamSpec/Oracles.lean` construct **no `Circ.prim` anywhere** —
the only occurrences of the word in either file are docstring prose about the frozen program — and
`FormalRV.QParamSpec.Programs.shor`'s four stages are all `Circ.call`s into `nparH` / `qftInv` / `measurePhase`,
defined in `FormalRV.QParamSpec.Oracles`. `FormalRV/QParamSpec/Shor.lean` §11's census independently shows the
elaborate is call-free at 64 fuel with `Circ.comReady = true`. **There is no `prim` anywhere in the
exercise Shor and therefore no dictionary hypothesis.** The old text is preserved here as history,
not restored as a claim.)*

⇒ **The gap MOVED, and the replacement is worse, not better.** Consuming
`shorProgram_succeedsU_relaxed` / `shorProgram_factors_15` needs **three bridges, and none exists**:

1. **SIBLING-EQUIVALENCE.** Those results are about `shorProgram`, a *different term*. Ours agrees
   with it character-for-character on the modexp stage only.
2. **RAIL-EQUIVALENCE.** They are stated through `denoteProbU`, which denotes a `Circ` straight into
   `BaseUCom` and never touches `Circ.toBaseCom`. That is a SECOND RAIL. `shor_S` restates the same
   inequality on the one canonical path; the two are connected by no theorem in the tree.
3. **REGISTER-WIDTH EQUIVALENCE.** `bornPhaseSum` is taken at `anc = sqir_modmult_rev_anc bits =
   3·bits + 11`, total width `m + 4·bits + 11`. The exercise's `modMulMCP` occupies `4·bits + 3`
   wires (`#guard`ed for `bits ∈ [2,7]`). The two rails are not merely differently *denoted*; their
   arithmetic registers differ in width by 8, so even a `denoteU ≡ toBaseCom` theorem would not
   connect them at the same `dim`.

The real `W⁺` content is therefore the **LAYOUT**, which §I has no counterpart for (it works through
`denoteU`, where register widths are type indices, so it never has to say the bands are disjoint):
four bands `[0,m)` phase, `[m, m+bits)` accumulator, `[m+bits, m+4·bits+3)` workspace,
`[rec, rec+m)` records — pairwise disjoint, inside `dim`. Without `m ≤ rec` the lowering itself
refuses.

**W⁺ (2) — the input state is a PRECONDITION, not a stage.** §I V1 bills *"prepare `|0⟩^m|1⟩` —
inline"* with *"R. count: 1 `X`"*, and **neither `shorProgram` nor `FormalRV.QParamSpec.Programs.shor` contains
an `X` at all** (D2). The accumulator must ARRIVE holding `1`. ⚠ **CLAIM WITHDRAWN:** an earlier
draft said this is *"carried as `shor_W`'s `W5`"*. **`W5` carries nothing** — `shorInputFun` is a
definition of the spec file, not a parameter, so `W5` is a THEOREM of `0 < bits`, true at every
`env` including `m = 0`. A `W` clause provable from another `W` clause is not a precondition, and
presenting it as one is the *guard-restates-its-input* defect. The input state is pinned by
`shorInputRho`'s DEFINITION; `S` and `A` are stated on that state. `W5` is kept and RELABELLED as
what it is: a self-check that the big-endian encoding decodes to the residue `1`.

**S⁺ — THE SUCCESS EVENT CHANGED, and the draft did not declare it.** The first draft of `shor_S`
summed over a `phaseGood` predicate (continued-fraction *closeness*). §I V0's bound is not about
that set: `bornPhaseSum` sums against `r_found y m r a N`, the indicator *the classical
post-processor `OF_post` returns `r`*. The two sets are different and neither contains the other —
at the repo's own witness (`a = 2, N = 15, r = 4, m = 8`) `phaseGood`'s good set is exactly
`{0, 64, 128, 192}` and **half of it recovers no order**. ★ **The consequence was fatal:**
`shorInputRho`'s record band is all-zero, `c_eval Com.cskip ρ = ρ` by `rfl`, and
`κ/(log₂N)⁴ ≤ κ ≈ 0.0548 < 1` — so **the DO-NOTHING program satisfied the draft's `S`**. A spec the
identity channel passes is content-free. `shorSuccessProb` now uses `FormalRV.SQIRPort.r_found`, so
§5's `S` is the SAME EVENT as §I V0 and the RAIL is the only declared difference. `phaseGood` is
kept in the file, demoted, with its refutation in the docstring. ⚠ Minor, also recorded: §I V0
writes `Nat.log2 N`, `shor_S` writes `Nat.log 2 N`; they agree pointwise but are different functions
and consuming §I V0 needs the rewrite.

**A⁺ — two clauses and one deliberate NON-claim.** The arithmetic workspace returns to `|0⟩` (sound
because `modMulMCP`'s two `encodeAdapter` calls are inverse); the phase register `[0,m)` is RESET by
`mzRecord`; and the **accumulator is NOT claimed clean** — it ends holding `a^e mod N`, entangled
with the exponent, and vanilla Shor never uncomputes it. Claiming the whole arithmetic register
clean would be FALSE; saying nothing would be the omission the norm forbids.
⚠ **UNPINNED:** what the census pins is the OUTER EXTENT of the arithmetic register
(`min = m`, `max = m + 4·bits + 2`, `#guard`ed for `bits ∈ [2,7]`). It does **not** pin the boundary
at `m + bits` that separates `dataBand` from `workBand`, and that boundary is where `A1` draws its
line. If `modMulMCP` leaves the residue anywhere other than its first `bits` wires, `A1` claims clean
a band that holds it and is FALSE, with no guard in this file detecting it. The claim rests on the
`encodeAdapter`-is-an-involution argument in prose, which is not checked here.
⇒ **`A1` is the weakest-evidenced line in §5.**

**R⁺ — the resource path is CLOSED, and this is the one live blocker.** `xCtrlCost 3 = none`
(`GateLang.lean`, `def xCtrlCost`: `Gate` is `{X, CX, CCX}` with no ancilla, so a Toffoli under one
quantum control is not a gate), and the modexp cell is `ctrl j (embed m (call "modMulMCP" …))` over a
body full of `CCX`. ⇒ `Circ.costSym (Circ.pevalAt … shor) = none` at EVERY `rknown`/`rfuel`, so
`GadgetSpec.R_holds` is **FALSE for this program** — not merely unproved. Pinned three ways:
`controlled_toffoli_has_no_symbolic_cost` and `three_controls_have_no_cost` by `rfl` at abstract
indices, `embed_does_not_shield_the_control`, and `#guard` on the real program. The three non-modexp
stages DO cost, and their closed forms are pinned against `Circ.cost?` of the real elaborate:
`qftInv m` = `(m−1)(m−2)` rot, `2(m−1)` T, `m + m(m−1) + 3⌊m/2⌋` Clifford; `measurePhase m` = `m`
meas + `2m` Clifford; one **uncontrolled** `modMulMCP` = `16·bits²` Toffoli (exact at
`bits ∈ {2,3,4,8}`) ⇒ the headline `m·16·bits² = O(n³)`.

**R⁺ (depth) — the draft's `R_depth` was a FALSE `Prop`; repaired.** §I leaves depth blank; it is
stated here because a depth below the gate count is a PARALLELISM claim, and there is none to make:
all `m` trips touch the comparison flag `m+bits+1`, so no two are wire-disjoint. The draft assumed
only `0 < m ∧ 0 < bits`, and three counterexamples are `#guard`ed — at
`(m,bits,N,a,ainv) = (2,2,1,0,0)`, `(2,2,4,2,2)`, `(3,3,15,0,0)` the flag is **not** in the cell's
wire set, because with `gcd(a,N) ≠ 1` the constant `a^(2^k) mod N` is `0` and `cAddModN`'s
`ite (isZero c)` deletes the chains that touch it. The missing hypothesis is `W`, specifically `W3`
(`a·ainv ≡ 1 mod N ⇒ gcd(a,N) = 1`); a full `W3`-admitted sweep at `N = 15, bits = 5, m = 8` finds
no counterexample. Two further repairs to the same line: it went through `elabAt`, which the norm
forbids the `R` column, and now goes through `Circ.pevalAt` at `rknown = []` / `rfuel = 24`, with
`hasCall = false` `#guard`ed so `Circ.wires`' call-blindness cannot under-report; and it inlined a
hand-copy of the loop body and never named `FormalRV.QParamSpec.Programs.shor`, so deleting the program left it
provable — the copy is now `shorModexpBody`, pinned to the program's own `forRange` body by `rfl`
(`shorModexp_is_the_body`).

**N⁺ — three of the five witnesses are content-free and are DEMOTED, not deleted.** `NF1` is a closed
numeral falsehood (`256 ≤ 30`, true of the empty repo); `NF2` (`W ∧ m = 0`) is contradicted by `W1`'s
own `0 < m` and again by `W2`; `NF3` (`W ∧ rec < m + arithWidth bits`) is contradicted by `W4`'s own
`≤`. Each is refuted without mentioning the program, `S`, `A` or `R_count`. They are KEPT and
relabelled `W`-consistency checks. The strict-bundle observation itself stands (odd `N` really is
excluded by `BasicSetting` + `VerifiedCircuitSizing`); it is the *encoding of it as a bare numeral
inequality* that carries no gadget content. ★ **Two disjuncts that DO discriminate are added.**
`NF4`: `∃ dim env, W ∧ shor_S dim env Com.cskip` — the do-nothing program must FAIL `S`. This was
TRUE under the draft's `phaseGood` and is the defect that forced S⁺; refuting it under `r_found` is
real work about the real success event. `NF5`: `shor_R_count` must reject the ZERO cost (it reports
`meas = 0` against `W1`'s `0 < m`). ★ The `m = 0` degeneracy is still DEMONSTRATED — at `m = 0` the
elaborated program touches **no wire at all** — but demonstrating that a `W`-excluded point would be
degenerate is a sanity check on `W`, not a falsification of the spec.

**Paper.** `FormalRV/QParam/SPECS_SHOR.md` §I (V0–V5); Shor 1994; GE2021 for the arithmetic.

---

## §B WHAT CHANGED SINCE REVIEW

*(This section REPLACES the former "REVIEW GATE". The owner has released the gate: finish the specs,
proceed to proofs. Every spec change from every lane is listed here so the sharpening or weakening of
a line is visible in one place. Direction is marked on every row. Nothing was weakened silently.)*

### B.1 §1 Deutsch–Jozsa — 7 changes (lanes SPEC:DJ, ATTACK:DJ)

| # | line | change | direction |
|---|---|---|---|
| 1 | `W` | + two BAND-FITS-`dim` clauses (`n+1 ≤ dim`, `rec+n ≤ dim`) that the prose omitted; `proj q dim b` at `q ≥ dim` is not the projector `S`/`A` speak about | **STRONGER** |
| 2 | `W` promise | the disjunction becomes a proved **`↔`** (`dj_promise`); the `DJObligations.promise` field is DELETED because it is now a theorem | **STRONGER** |
| 3 | `S` | "probability" made precise as `probAllRecordsZero` = `Tr(P ρ Pᴴ)` over the record BAND; `probAllRecordsZero_one` proves it agrees with the shipped one-wire `outcomeProb`, so this is a MERGE and not a second rail | **SHARPENED** |
| 4 | `S` | `dj_decides_constancy` added — nothing compiled previously said the program decides Deutsch–Jozsa; `dj_S` was about the NUMBER `a`, `dj_promise` about `f_a`, and the composition was PROSE ONLY | **NEW / STRONGER** |
| 5 | `A` | A1 (inputs return to `|0⟩`) was not stated at all; A3 (target ≠ `|0⟩`) makes the honesty refutable | **STRONGER**, with the honesty note that A3 is not independent |
| 6 | `R` | count `2n+2` H ⟶ `2n+1`; the `2n` Clifford fixup gates inside `mzRecord` were MISSING entirely; the oracle's cost is not "a parameter" but the closed form `popCountBelow n a`; depth `4 + depth(U_f) + 1` ⟶ `if p = 0 then 5 else p + 6` | **CORRECTED** (was wrong and incomplete) |
| 7 | `N` | `false at: n = 0` REPLACED by `n = 1, a = 2, rec = 2` — at `n = 0` the spec is VACUOUSLY TRUE, not false; and `N moves` gains `CB ≠ CC`, without which the whole `N` line was an INSTANCE of `S` and guarded nothing; plus `dj_W_is_satisfiable`, without which all five `W`-guarded fields could have been vacuous | **REPAIRED + STRONGER + NEW GUARD** |

Also **RECORDED, not fixed**: `R`'s `meas = n` is the cost model's count, not the program's (§1);
`loopsLiveSource` is blind to the oracle's own loop; a false "load-bearing" convention note claiming
`dj_S` reads through big-endian `funbool_to_nat` was **deleted as false** — `funbool_to_nat` is not
in the file and `recProj` is a product of per-wire projectors, so no endianness bridge is owed.
Leaving it standing would have invited the proof lane to insert a conversion that changes the spec by
one bit.

### B.2 §2 Grover — 7 changes + 1 correction of the file's own header

| # | line | change | direction |
|---|---|---|---|
| 1 | `W` | "ancilla band disjoint" ⟶ an ORDERED LAYOUT (`n ≤ anc`, `anc+(n−2) ≤ rec`, `rec+n ≤ dim`) | ⚠ **WEAKENED** (refuses interleaved layouts) — but the `dim` bound was MISSING entirely, so net stronger on that clause |
| 2 | `W` | "the oracle realises the phase flip for exactly ONE `s`" DELETED as a hypothesis — `groverOracle` is DEFINED and `s` is a NUMBER; what survives is `s < 2^n` | **STRONGER** |
| 3 | `S` | "P(measure = s)" made precise as the record-band MARGINAL `tr(P_s ρ_out)`, not a diagonal entry | **SHARPENED** (the diagonal reading needs `A`, which `W` does not carry) |
| 4 | `R` count | the oracle's own cost is COUNTED; `groverOracle` contains a SECOND `mcz`, so per-iteration Toffoli is `4(n−2)`, not `2(n−2)` | **CORRECTED** (the prose under-counted by 2×) |
| 5 | `R` depth | `O(n)` ⟶ exact in the shipped Toffoli-layer model: `toffoliDepth = 4·k·(n−2)` AND `maxLayerWidth ≤ 1` | **SHARPENED** |
| 6 | `N` | the prose's *"false at `k = 0`"* IS ITSELF FALSE — at `k = 0` spec and program agree at `2^{−n}`; likewise `n = 1` and `n = 0`. Replaced by three disjuncts that name configurations where the spec is false ON THE CIRCUIT | **REPAIRED** |
| 7 | `A` | encoded as "after `t` diffusions AND a full record readout" rather than literally "after every diffusion" | **STRONGER** in direction, ⚠ but the implication is PROSE — argued, not compiled |

⚠ **The file's own header was corrected against itself.** Two assertions — that `R_holds` is
"UNSATISFIABLE for this program" and that "the guard that DOES bite here is `N`" — were **both
FALSE, and false in the direction that hides a defect**. `R_holds` is unsatisfiable only at
`rknown := []`, and the escape hatch is a permissive constant; and no disjunct of the original
`grover_N_false_at` mentions `k` at all. Both replacements are fenced by compiled controls
(`grover_rknown_pin_reopens_the_symbolic_cost`, `grover_zero_trip_guard_is_alive_at_source`), not by
prose.

### B.3 §3 Measured adder — 5 statement repairs + 1 program correction + 1 line now stale

| # | line | change | direction |
|---|---|---|---|
| 1 | `R` space | the line was **MISSING** from the Lean spec; added as `measAdder_R_space`, stated TWO-SIDED (an upper bound alone is met by a gadget touching one wire) | **NEW — a missing line restored** |
| 2 | `R` | the two R-objects (`pevalAt` count, `elabAt` depth) were UNWELDED; `measAdder_R_same_object` added | **NEW GUARD** |
| 3 | `N` | `n = 1` was claimed as a falsifying configuration and was not one — `measAdder_n_one_is_degenerate` is a SYNTACTIC term equality and refutes nothing. Replaced by the semantic `measAdder_N_false_at_width_one`; `N_false_at` made a DISJUNCTION so `N_refuted` must refute both | **REPAIRED** |
| 4 | `N` | the cited annihilation lemma did not apply as written — operands swapped so `meas_annihilates_disagreeing_offdiagonal` applies verbatim | **CORRECTED** |
| 5 | `R` count | fixed `cb := 0`, a permissive constant in an otherwise ∀-parametric spec ⟶ `∀ n cb` | **STRONGER** |
| 6 | `A`, `R` count | ★ **THE PROGRAM WAS CORRECTED** (owner-authorised): the three release cells now use `measANDNRelease` (X-basis + phase fixup). `A`'s headline demand is CLOSED. Clifford count moves `8n−6 ⟶ 14n−6`; Toffoli/T/rot/meas UNCHANGED | **SPEC SATISFIED BY FIXING THE PROGRAM** |
| 7 | `N`, `R` depth | ⚠⚠ consequence of #6: **both `N` false-at witnesses are DEAD** and the `R` depth number `7n−4` is **STALE and not re-derived** | ⚠ **REGRESSION — two lines now owe work** |
| 8 | `R` depth | ✅ **PAID (2026-08-15)** — re-derived as `12n−5` depth against `14n−6` operations, ∀-parametrically (`measAdder_R_depth_holds`) | **DEBT CLEARED** |
| 9 | `N` | ✅ **PAID (2026-08-16)** — `measAdder_N_false_at` re-derived at `n = 1` on the `R` column (count, depth, operations, footprint), all four limbs refuted, `measAdderSpec`'s `N_refuted` filled by `measAdder_N_refuted_holds`. The two dead witnesses are KEPT, re-polarised as `measAdder_coherence_at_n2` / `measAdder_S_at_width_one` (positive, believed true, OPEN) with `measAdder_N_retired` carrying their disjunction; a NEW live falsifier `measAdder_N_false_at_coherence_width_one` (coherence fails at `n = 1`, from the double release) is named and left OPEN | **DEBT CLEARED — and the spec CONTENT changed, visibly** |

### B.4 §4 Lookup — 9 changes, three of them weakenings

| # | line | change | direction |
|---|---|---|---|
| 1 | `W` | "table of length exactly `2^w`" kept and shown load-bearing: `short_table_is_indistinguishable` compiles that `ArrEnv`'s totality silently zero-pads | **KEPT + BACKED** |
| 2 | `W` | + `∀ k < 2^d, T[k] < 2^W` — a second truncation trap the prose missed; without it `S` would have to read `y ⊕ (T[k] mod 2^W)` | **STRONGER** |
| 3 | `W` | + `1 ≤ posStride` (at stride 0 every word bit XORs onto one wire) | **STRONGER** |
| 4 | `W` | + `1 ≤ d`, `1 ≤ W`, both degeneracies DEMONSTRATED | **STRONGER** |
| 5 | `W` | general disjointness ⟶ an ORDERED LAYOUT | ⚠ **WEAKENED** (refuses the segmented layouts `unaryQROMSeg` exists for) |
| 6 | `W` | the input-state precondition moved into `S`/`A` as `cleanInput` — `GadgetSpec.W` has no state argument | ⚠ **PLACEMENT CHANGE**, not a weakening |
| 7 | `A` | + the held-control clause: `X(ctrl)` is never undone, so `ctrl` ends `|1⟩`; stated with the DJ `A3` pattern so the omission is refutable. Also: `lookupA` was `∀ C, lowering = some C → …` with no existence witness — TRUE the moment the lowering is `none`; an `∃ C` conjunct was added | **STRONGER + VACUITY CLOSED** |
| 8 | `R` count | `2^w − w − 1` ⟶ `2^d − 1` Toffoli, plus the `2^d − 1` MEASUREMENTS and the Clifford term the prose omitted | **CORRECTED** (wrong construction's number) |
| 9 | `R` | `rknown` must carry `d`; the record becomes a FAMILY indexed by `(d, tbl)` | ⚠ **WEAKENED**, structural |
| — | `S` | **NOT weakened.** `lookupS` is stated at full coherent strength and is FALSE of the program; `lookup_S_classical` is present and explicitly marked NOT a substitute | ★ **HELD** |
| — | repair cost | the earlier claim that `unaryQROM ⟶ unaryQROMCoh` is free ("Clifford only … no resource claim moves", copied from the frozen gadget) **overclaimed**: `cliff` goes `3(2^d−1) ⟶ 7(2^d−1)` | **CORRECTED** |

### B.5 §5 Vanilla Shor — 6 changes

| # | line | change | direction |
|---|---|---|---|
| 1 | `W⁺` | the `prim` gap text was STALE; rewritten against `FormalRV.QParamSpec.Programs.shor`, which contains no `prim`. The live gap is three missing bridges, not a dictionary hypothesis | **CORRECTED** |
| 2 | `W⁺(2)` | *"carried as `shor_W`'s `W5`"* **WITHDRAWN** — `W5` is a theorem of `0 < bits`, not a precondition; presenting it as one is the guard-restates-its-input defect | ⚠ **CLAIM WITHDRAWN** |
| 3 | `S` | the SUCCESS EVENT changed from `phaseGood` (CF closeness) to `FormalRV.SQIRPort.r_found`, because the draft's `S` **was satisfied by the do-nothing program** | ⚠ **A REAL SPEC CHANGE, declared** — the new event is §I V0's own; `phaseGood` kept and demoted |
| 4 | `R` depth | the draft's `R_depth` was a FALSE `Prop` (three `#guard`ed counterexamples); the missing hypothesis is `W3`. It also elaborated, and it inlined a hand-copy of the loop body so deleting the program left it provable | **REPAIRED ×3** |
| 5 | `N` | NF1–NF3 refuted without mentioning the program — DEMOTED to `W`-consistency checks; NF4 (`cskip` must FAIL `S`) and NF5 (zero cost must be REJECTED) added | **STRONGER** |
| 6 | `A1` | *"§8 pins it"* is UNPINNED — the census pins the outer extent, not the `m + bits` boundary `A1` draws its line at | ⚠ **EVIDENCE WITHDRAWN** — `A1` is the weakest-evidenced line in §5 |

---

## §C STALENESS AND DEFECT REGISTER

Staleness in a spec file is a defect of the same class as a missing line. Entries D1–D11 are carried
forward from the review draft, **each re-verified today**; D12–D14 are new.

**(D1) `FormalRV/QParam/ExJK_ModExp.lean` IS RED AT HEAD, and its headline result is REFUTED.** That
module is the repo's own W/S/A/R/N column for §5's modexp stage. Its four "THE BLOCKER" theorems
(`toBaseCom_ctrl_eq_none`, `ctrlCell_toBaseCom_eq_none`, `modExpStage_toBaseCom_eq_none`,
`ctrl_majCell_toBaseCom_eq_none`) claim a controlled Toffoli-carrying body does not lower — i.e.
that `S` is unreachable on the canonical path. The 2026-08-13 rewire of `toBaseCom`'s `.ctrl` arm
(`toGate?`/`Gate.ctrlBy` ⟶ `Com.control?`) **repaired that** and left the module broken:
`toBaseCom_ctrl_general` fails to typecheck, the four theorems are `sorryAx`-tainted, and
`#verify_clean` REJECTS them. ⇒ **`S` for §5 is now REACHABLE**, and the module that would say so
cannot be imported. Its still-valid `costN?_eq_none_of_hasToffoli` is unreachable for the same reason
and had to be re-derived in `FormalRV/QParamSpec/Shor.lean` §6, at abstract indices, with provenance.

**(D2) `FormalRV/QParam/SPECS_SHOR.md` §I V1 specifies a stage that does not exist.** V1 bills
*"prepare `|0⟩^m|1⟩` — inline"* with *"R. count: 1 `X`"*. `ShorFull.lean`'s first stage is the
`npar_H` layer, and the program contains no `X` at all. V1's count is a count of nothing.

**(D3) `FormalRV.QParamSpec.GadgetSpec.loopsLive` IS VACUOUS AS SHIPPED — universally, for all five
lanes.** The field asks `loopsRun aenv env (elabAt … prog) = true`. But `Circ.instantiate` UNROLLS
every `forRange`/`forRangeH`/`forRangeDown` into a `seq` chain — or into `.skip` at zero trips — so a
fully-fuelled elaborate contains **no loop node at all** and `loopsRun` returns `true` for free, for
every program and every environment. The field cannot exclude the zero-trip point it was built to
exclude. §§1 and 5 repair it with an EXTRA source-level obligation (`DJObligations.loopsLiveSource`,
`shor_loopsLive_source`), stated rather than substituted silently; §4 deliberately does not (D10).
⚠ Even at source level `loopsRun` has no `.call` arm and returns `true` there, so it never sees a
loop inside a gadget body.

**(D4) `FormalRV/QParamSpec/*.lean` IS NOT IN THE BUILD.** `lake build Exercise` builds `FormalRV.QParamSpec.lean` and
its imports; `FormalRV.QParamSpec.lean` imports **none** of `FormalRV/QParamSpec/*`, not even the tracked
`FormalRV/QParamSpec/Norm.lean`. RE-VERIFIED today: `Exercise` is EXIT 0 at 843 jobs and reaches no Spec
module. The M10 lesson applies verbatim — *an unbuilt suite protects nothing*. Wiring them in is an
owner/root-file edit and is deliberately not taken from inside `FormalRV/QParamSpec/`.

**(D5) FOUR OF THE FIVE PROOF FILES DO NOT EXIST.** `FormalRV/QParamSpec/Grover.lean`, `FormalRV/QParamSpec/MeasAdder.lean`,
`FormalRV/QParamSpec/Lookup.lean` and `FormalRV/QParamSpec/Shor.lean` are absent; only `FormalRV/QParamSpec/DJ.lean` exists, and it
holds an elaboration demo rather than proofs. `FormalRV.QParamSpec.lean`'s own header table lists all five as if
they were present. These are FORWARD references to the proof phase, so this is a plan rather than a
false statement — but the citations do not resolve today. Section headings in this file have been
rewritten to cite the **spec** object (`FormalRV/QParamSpec/<X>.lean`), which does resolve.

**(D6) §1's `R` LINE WAS WRONG AND ITS `N` LINE WAS A VACUITY** — three defects, all corrected; see
B.1 rows 6 and 7.

**(D7) §1's LEAN SPEC FAILED FIVE OF EIGHT ANTI-VACUITY PROBES** (lane ATTACK:DJ). It PASSED the
deletion test (`S`/`A`/`R`/`N` all name the lowering or the `pevalAt` of `djProg`, and `lowers`'s
`0 < comOps C` blocks the `cskip` reading), the reference-circuit probe, and the *`R` must not
elaborate* probe. It failed on: `N` being an INSTANCE of `S`; `W` never shown satisfiable; nothing
compiled saying the program decides DJ; a false load-bearing endianness note; and the `meas = n`
cost-model divergence. All five are in B.1. ⚠ **STILL OPEN and not a probe failure:**
`DJObligations` has nine fields and zero are discharged.

**(D8) §4's `S` IS FALSE OF THE PROGRAM §4 NAMES — a spec-first refutation.** Not a prose defect: the
PROGRAM is wrong. Full argument in §4. `LookupObligations.S_holds` is undischargeable and
`lookupSpec` can never be applied — deliberately left that way rather than repaired by weakening `S`.
The fix is one word in `FormalRV/QParamSpec/Programs.lean`, and it is NOT free (B.4, last row).

**(D9) §4's `R` COUNT WAS WRONG AND ITS `R` LINE WAS INCOMPLETE** — see B.4 row 8.

**(D10) `loopsLive` IS VACUOUS AT *BOTH* LEVELS FOR §4 — a strictly worse instance of D3.** §§1 and 5
repair D3 with a source-level obligation and both of those bite (`n = 0`, `m = 0`). §4's does not:
`lookup`'s only loop lives inside a gadget BODY and `loopsRun` returns `true` on `.call`, so the
source guard is `true` at `d = 0` and at `W = 0` too. Compiled as `lookup_loopsLive_is_vacuous`. ⇒
`FormalRV/QParamSpec/Lookup.lean` deliberately has NO `loopsLiveSource` field — adding one would be a field
that guards nothing. The guard that carries the load there is `W`, and its degeneracy clauses are
demonstrated rather than assumed.

**(D11) ⚠ PARTIALLY RESOLVED — the `Circ.call` placement refactor.** A concurrent workflow gave
`Circ.call` a third field, `place : MapExpr`. The `FormalRV/QParamSpec/` half **has landed**: every construction
site now passes it (`FormalRV/QParamSpec/Programs.lean`'s `gc` helper is
`Circ.call nm args MapExpr.idM`). The earlier note that *"every `FormalRV/QParamSpec/` file needs the same
one-token update"* is therefore **DISCHARGED**. ⚠ **The frozen half has not**: `FormalRV/` is still
red at HEAD on exactly this change — see D12. Recorded rather than deleted because a red tree that
appears mid-session is precisely the situation the project's own rule says to attribute BEFORE
theorising.

**(D12) ⚠⚠ NEW — THE FROZEN TREE IS RED, AND IT BLOCKS ALL SIX SPEC MODULES.**
`FormalRV/Shor/Program/CostSym.lean` does not compile: `:118:7` **Type mismatch** on the arm
`| _, .call _ _ => none`, a two-field pattern against the now three-field `Circ.call`, followed by
seven `unsolved goals` at `:183–:205` and a **`declaration uses 'sorry'`** at `:166`.
`FormalRV/QParam/Elab.lean` is red too (`:201`, `:203`, `:210`, `:338`, `:352`, `:357`, plus a kernel
`declaration has metavariables` at `:209`). ⇒ **Every one of the six `FormalRV.QParamSpec.*` modules exits
1 today, and zero of the errors originate in `FormalRV/QParamSpec/`.** Consequence for this file and for all six
Lean files: **every "builds green", "`#verify_clean` ACCEPTS" and "`#guard` pins" claim is a claim
about a LAST GREEN BUILD, not about today's tree.** They are not deleted — they were true when
written and the lanes recorded them honestly — but they may not be relied on until D12 clears. Full
numbers in §D.

**(D13) ⚠ NEW — LINE-NUMBER CITATIONS THROUGHOUT THE SUITE HAVE DRIFTED.** The same refactor added
~450 lines to `GateLang.lean` and moved much else. Verified drifts, all of them citations this suite
makes: `Circ.mz` `:226 ⟶ :437`; `Circ.mzRecord` `:239 ⟶ :450`; `xCtrlCost` `:1142 ⟶ :1414`;
`Circ.pevalAt` `:507 ⟶ :782`; `Circ.instantiate` `:1261 ⟶ :1518`; `Circ.call` `:361 ⟶ :394`;
`costSymN`'s `.cif` arm `:118 ⟶ :121` — and `:118` is now the `.call` arm, which is D12's compile
error, so that one citation now points at a *different construct that fails to build*. In
`FormalRV/QParamSpec/Programs.lean` the five program `def`s have each shifted by one line. ⇒ **This file now
cites by DECLARATION NAME, not by line**, and the Lean files should be migrated the same way.
Severity: low individually, high in aggregate — a citation that silently retargets is how a reader is
told the wrong thing by a document that was once right.

**(D14) ⚠⚠ NEW — `FormalRV/QParamSpec/MeasAdder.lean`'s HEADLINE BLOCK IS STALE IN THE OPPOSITE
DIRECTION.** It still asserts that all three release cells "end in `Circ.mz` … No Hadamard. No `CZ`"
and that "the phase fixup §3 calls the star of the exercise is exactly what is missing from the
program". VERIFIED FALSE TODAY: the cells call `measANDNRelease`, which is
`H c ⨾ measure c c ⨾ cif c ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)`. The old Z-basis release survives only as
the never-called negative control `zBasisReleaseOLD`. ⇒ §3 of *this* file is now the corrected text
and the Lean header is not; and, more seriously, **both disjuncts of `measAdder_N_false_at` are dead
as witnesses**, so §3's `N` line owes a re-derivation (B.3 row 7). Not patched here: inventing a
replacement witness from outside the proof lane would be the silent spec change rule 8 forbids.

✅ **RESOLVED 2026-08-16, IN THE PROOF LANE.** Both halves are closed. The Lean header of
`FormalRV/QParamSpec/MeasAdder.lean` now carries the correction (its "⚠⚠⚠ AND THE PROGRAM HAS SINCE BEEN
CORRECTED OUT FROM UNDER THAT PARAGRAPH" block), and the `N` line is re-derived at `n = 1` on the
`R` column with all four limbs refuted — `measAdder_N_refuted_holds`, §3 above. The two dead
witnesses were kept and re-polarised rather than deleted, which is what rule 8 asks for.

**(D15) ⚠⚠ NEW — FIVE OF THE SIX SPEC FILES ARE UNTRACKED BY GIT.** `git status` reports
`FormalRV/QParamSpec/DJ.lean`, `Grover.lean`, `Lookup.lean`, `MeasAdder.lean` and `Shor.lean` as `??`.
Only `FormalRV/QParamSpec/Norm.lean` is staged. (`FormalRV/QParamSpec/ScratchLookup.lean` and
`ShorScratch.lean` are staged-added but deleted from the worktree, which will resolve on commit.)
This repo has already shipped this exact failure twice — an artifact believed green that was never
committed. Combined with D4 (not in the build) it means the five specs are, from CI's point of view,
**neither built nor stored**. Tracking them is an owner action; recorded here because it is the
cheapest defect on the list and the most expensive to discover later.

**Two line-number imprecisions found while checking the above, neither affecting a claim:**
`FormalRV/QParamSpec/Norm.lean` gives `CircBaseComCongr.lean`'s path as `Semantics/BaseCom/…`; the real
path is `FormalRV/Shor/ProgramAdapters/Semantics/BaseCom/…`. And D1's `:623` names the *declaration*
`toBaseCom_ctrl_general`, while the error surfaces inside its proof.

### ✅ RESOLVED — the pretty-printer's ambiguous index expressions

*(Was: "⚠ FINDING FOR THE OWNER — the pretty-printer's index expressions are AMBIGUOUS". Kept as a
resolved entry rather than deleted: the history is the point.)*

**FIXED UPSTREAM, RE-VERIFIED TODAY.** `GExpr.prettyP` now parenthesises the right operand of `+`/`-`
whenever it is itself an `add`/`sub` (`b.prettyP b.isAddSub` in both the `.add` and `.sub` arms), so
`add anc (sub j 1)` prints `anc+(j-1)` and `sub (add anc j) 1` prints `anc+j-1` — two trees, two
strings. The same fix is applied to `Rz`'s angle index in both `Circ.render` and `Circ.renderG`
(`k.prettyP true`). The fix is deliberately minimal: only the right operand is wrapped, because
`+`/`-` read left-associatively, so a LEFT-nested `sub (add a b) c` still prints bare, correctly.
⚠ The line numbers this entry used to carry have drifted twice (D13) and are omitted on purpose.

---

## §D BUILD STATUS — exit codes and wall clock

Measured 2026-08-14, this session, `LEAN_NUM_THREADS=2`, Lean 4.29.1.

| target | EXIT | wall clock | verdict |
|---|---|---|---|
| `lake build Exercise` | **0** | **~2–3 s**, `Build completed successfully (843 jobs)` | ⚠⚠ **CACHE REPLAY, NOT A BUILD.** Nothing recompiled. A green here means only that a previously-built trace was replayed, and (D4) it reaches **no** `FormalRV/QParamSpec/*` module. |
| `lake build FormalRV.QParamSpec.Norm` | **1** | ~2 s | fails upstream |
| `lake build FormalRV.QParamSpec.DJ` | **1** | ~2 s | fails upstream |
| `lake build FormalRV.QParamSpec.Grover` | **1** | ~2 s | fails upstream |
| `lake build FormalRV.QParamSpec.MeasAdder` | **1** | ~2 s | fails upstream |
| `lake build FormalRV.QParamSpec.Lookup` | **1** | ~2 s | fails upstream |
| `lake build FormalRV.QParamSpec.Shor` | **1** | ~2 s | fails upstream |
| all six together (cold-ish) | **1** | **36.5 s**, stops at `✖ [1984/1990] FormalRV.Shor.Program.CostSym` | 1983 of 1990 jobs succeed; the failure is 7 jobs from the end |

**Attribution — the failure is entirely in the FROZEN tree, and zero errors originate in
`FormalRV/QParamSpec/`.** Grepping every one of the six logs for `error: Exercise` returns nothing. The
blockers are D12's `FormalRV/Shor/Program/CostSym.lean` and `FormalRV/QParam/Elab.lean`.

⇒ **No `#verify_clean` result, `#guard` pin or "EXIT 0" claim anywhere in `FormalRV/QParamSpec/*.lean` can
be reproduced today.** The right reading of every such claim in those files is *"true at the last
green build, unverified now"*. The next lane to obtain a green tree must re-run them before believing
them — and this is exactly the situation the project rule about fast greens exists for: the one green
number in the table above is the one that means the least.

---

## §E HONEST BOTTOM LINE

**Are the five specs provable as written?** Three of five, conditionally; two, no.

* **§1 DJ — YES, and it is the closest to dischargeable.** `W` is satisfiable, the promise is a
  theorem, `S` is defined on the canonical path, the negative control is attributable, and the whole
  obligation set is `DJObligations`. Nothing is discharged yet, but nothing in it is known false.
* **§2 Grover — YES for `W`/`S`/`A`/`N`; `R_holds` is a trap rather than a wall.** It is satisfiable
  only by pinning the loop bound in `rknown`, which buys a green field for a content-free cost claim.
  The dischargeable rail is `grover_R_count` on the elaborate, at the price of elaborating.
* **§3 Measured adder — YES for `W`/`S`/`A`; `N` and `R depth` now owe work** because the program
  correction killed both `N` witnesses and invalidated the depth number (D14, B.3 row 7).
* **§4 Lookup — NO. `lookup_S` is FALSE of the program**, provably, and the spec keeps it at full
  strength. `LookupObligations` is unsatisfiable and `lookupSpec` can never be applied. This is a
  successful spec-first refutation, not a failure of the spec.
* **§5 Shor — NO. `shor_R_holds` is FALSE**, because `xCtrlCost 3 = none` makes the symbolic cost of
  a controlled Toffoli `none` at every parameter point. The record is uninhabitable on the resource
  path. `W`/`S`/`A`/`N` are all reachable.

**The single line across all five most likely to fail: §5's `A1` — "the arithmetic workspace
`[m+bits, m+4·bits+3)` returns to `|0⟩`".**

It is the only line in the suite that is (i) claimed true, (ii) not known false, and (iii) supported
by **no compiled evidence at the boundary it actually draws**. §5's census pins the OUTER EXTENT of
the arithmetic register (`min = m`, `max = m + 4·bits + 2`); it does **not** pin the `m + bits`
boundary separating `dataBand` from `workBand`, which is precisely where `A1` cuts. If `modMulMCP`
leaves the residue anywhere other than its first `bits` wires, `A1` claims clean a band that holds
the residue and is FALSE — and **no guard in the suite would detect it**. The whole claim rests on a
prose argument that `modMulMCP`'s two `encodeAdapter` calls are inverse.

The runners-up, for the record: §3's `measAdder_R_depth` (a stale number nobody can currently
re-derive, and it elaborates), and §2's `grover_A` (whose "≥ the prose `A`" direction is argued in a
docstring and compiled nowhere). Note the shape all three share — **the failure candidates are `A`
and `R depth`, the two categories with the least compiled backing**, which is the same ranking
`SPEC_NORM.md` predicts when it insists `A` can never be folded into `S` and that depth is a
parallelism claim in its own right.
