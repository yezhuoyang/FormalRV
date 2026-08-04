# PLAN — Formalizing Gidney 2025 (arXiv 2505.15917)

**Status:** authored 2026-08-02, after a full re-read of `Library/2505.15917/source/main.tex`
and `assets/gen/detailed_example_code.py`.

---

## 0. THE TARGET, PRECISELY

The object is `approx_modexp` (`detailed_example_code.py:7-100`), of which
`FormalRV/Shor/Program/Gidney2025Direct.lean` is the frozen transcription:

```
Q_dlog   := alloc(len_dlog_accumulator)
Q_result := alloc(len_accumulator + 1, scatter=True, range=2^mask_bits)   # superposition MASK
for i in range(len(conf.periods)):            # per prime p
    loop1   : Q_dlog += dlog contributions        (windowed lookups over exponent windows)
    loop2   : compress Q_dlog preserving mod (p-1)
    loop3   : Q_residue := g_p^Q_dlog mod p       (windowed exponentiation)
    loop4   : Q_result += Q_residue * u_j         (TRUNCATED modular accumulation)
    unloop3 : uncompute Q_residue
    unloop2 : uncompress Q_dlog
loop1(i=|P|) ; Q_dlog.del_by_equal_to(0)      # uncompute the dlog accumulator
for j: qpu.z(loop1_vent[j, Q_k])              # discharge accumulated lookup phase corrections
return Q_result
```

### 0.1 What MUST be proved (no assumptions permitted)

Everything in the quantum circuit:

1. **Value.** `Q_result` ends in `(s + Ṽ) mod 2^(len_acc+1)` where `Ṽ` is the residue-arithmetic
   approximation of `g^e mod N >> t` defined in `main.tex:195-406`, and `s` is the mask.
2. **Cleanliness.** `Q_dlog → 0`, `Q_residue` uncomputed, every ancilla returned.
3. **Phase / vent closure.** Every measurement-based uncomputation's phase kickback is corrected.
4. **Frequency-basis measurement.** Semiclassical inverse QFT via phase-gradient kickback
   (`main.tex:1592-1660`), including its two quantified error terms:
   * rotation rounding: shot-failure `<= n * pi / 2^g`;
   * phase-gradient infidelity, charged ONCE not per use (the gradient is an eigenstate of
     addition, so it may be projected).
5. **Mask preparation** (`scatter`).

### 0.2 ⚠ WHY 3 IS THE HEART OF THIS PROJECT

`main.tex:1300`, the author on his own verification:

> "the simulator works by tracking the value and phase of a few randomly sampled classical
> trajectories. **This isn't sufficient to verify interference effects, or to verify that
> information wasn't incorrectly revealed** (e.g. it can't verify that masking was done
> correctly), but it fuzzes that the classical output is correct and that phase kickback from
> measurement based uncomputation is being fixed."

⇒ The author has NOT verified the interference/phase behaviour of this circuit. That is exactly
the vent machinery, and it pervades the program. This is where formalization adds value the paper
does not already have — **and where a real defect is most likely to be found.** Do not treat it as
bookkeeping.

### 0.3 THE ASSUMPTION LEDGER (permitted — these are DELIVERABLES, not excuses)

Circuit-independent number-theory / probability facts may be taken as explicit, named, typed
hypotheses. Each must carry its paper citation and, where the paper gives one, its numerical
evidence. The ledger is a primary output of the project.

| id | statement | source | paper's own status |
|----|-----------|--------|--------------------|
| A1 | a prime set `P` with `prod P >= N^m` and `Delta_N(prod P) < 2^-f` is findable in `O(2^f poly)` | `main.tex:346` | explicit, numbered Assumption 1 |
| A2 | masked period finding costs `1/(1-S)` shots | `main.tex:789` | explicit, numbered Assumption 2 |
| A3 | the randomized-`R` analysis applies to the actual `R` arising in factoring | `main.tex:614` | called a **conjecture**; Monte Carlo evidence only |
| A4 | mod-`2^m` behaviour approximates mod-`MP` behaviour | `main.tex:538-545` | cited to Coppersmith; error asserted exp. small in `m`, **not quantified here**. NOT one of the numbered two — discovered on re-read |
| A6 | EH post-processing succeeds in `s+1` shots | `main.tex:860` | deferred to Ekera 2020 table 1 |

**A5 (ideal QFT) is NOT on this list** — the QFT is implemented and its error quantified. It is
circuit work.

### 0.4 What is proved IN the paper and must therefore be formalized, not assumed

* deviation of a truncated sum: `Delta_N <= O(A * 2^-f)` (`main.tex:315-340`)
* infidelity bound `1 - |<psi_1|psi_1~>|^2 <= eps/S` (`main.tex:495-505`)
* `E(|beta_k|^2) = (P-w)/(P(P-1))` by binomial counting (`main.tex:630-730`)
* `P_deviant <= 2 sqrt(eps)` at `S = sqrt(eps)` (`main.tex:800-825`)

---

## 1. RAIL DECISION

**Primary rail: the density rail (`c_eval` / `BaseCom`).** It is the only semantics in this repo
that can express phase kickback, interference, and mask correctness — i.e. exactly the properties
the author's simulator cannot check. `Circ.applyNat` and `Circ.denote` are strictly weaker and may
be used only as *auxiliary* rails for value/cleanliness sublemmas, never for a headline.

⚠ Use the **feed-forward-faithful** lowering. `Circ.toBaseCom`'s `.measure` arm discards the
classical slot, which severs the program's adaptive conditionals; `CircBaseComFF.toBaseComFF` is
the repaired version. See memory `tobasecom-feedforward-unfaithful`.

---

## 2. MILESTONES

Each milestone states its **completion criterion** and its **risk**. Do not start `M(n+1)` until
`M(n)`'s criterion is met, except where marked parallel.

### M0 — Survey, audit, and target spec  *(no new theorems)*
* **M0.1** Inventory the density column: `DensityParametric`, `DensityStepChannels`,
  `Direct/Release.lean`, `BaseComFold`, `BaseComCPTP`, `BandMarginal`, `CircBaseComFF`.
  Output: table of what exists per gadget per rail.
* **M0.2** Inventory the analysis layer: `FormalRV/Shor/CFS/` — `EkeraSuccess`,
  `EHTwoRegBornMarginal`, `CoherentMaskedMeasure`, `EHFlatLadderEndToEnd`. How much of §0.4 exists?
* **M0.3** **Adversarial audit of the 2026-08-02 session output** (`CircGround.lean`,
  `Direct/CascadeCircuitValue.lean`, ~123 gates) before reusing any of it. That session found
  overclaims in its own output twice; assume more. Classify each theorem: reusable / retarget /
  discard.
* **M0.4** Write the assumption ledger (§0.3) as a Lean file of named `Prop`s with citations, so
  every later theorem quotes them by name rather than restating them.
* **Criterion:** three tables + the ledger file exist; every subsequent milestone can name the
  objects it will reuse.
* **Risk:** low. Skipping this is what caused the three near-duplicate lemmas of 2026-08-02.

### M1 — VENT NUMERICS SPIKE  *(parallel with M0; do it EARLY)*
Before any Lean about phases: build a Python model of the vent mechanism (extend
`.recycle_design/validate_substE_instantiate_commute.py`'s faithful `Circ` model with a
phase-tracking layer) and check **end-to-end on a small config that the accumulated phase
corrections actually cancel**.
* **Criterion:** a script that runs `approx_modexp` at a tiny configuration, tracks phase, and
  reports whether `verify_clean_finish` holds — plus an attributable negative control (break one
  vent, see it fail).
* **Risk: HIGHEST IN THE PROJECT.** This is the property the author's own simulator cannot check.
  A negative result here is a **finding**, not a setback — report it immediately and re-scope.

### M2 — Machinery that makes the circuit tractable
The 2026-08-02 session was slow because every gadget was artisanal. Build once:
* **M2.1 `GadgetContract`** — a record bundling (value, frame, ancilla-clean, phase-clean) on the
  density rail, so every gadget has one shape.
* **M2.2 Composition combinators** proved once against the record: `seq`, `forRange`/`forRangeH`/
  `forRangeDown` (fold), `embed`, `cif`, `ctrl`.
* **M2.3 Layout algebra** — a `Bands` structure with *derived* disjointness. Today each theorem
  carries five or six hand-written `!=` hypotheses; that is why satisfiability witnesses were
  painful and why one bundle shipped UNSATISFIABLE.
* **M2.4 Clearing-fold lemma** for measured releases (`mz` / `mx_rz` sweeps) — identified on
  2026-08-02 and left unbuilt; it unblocks every release in the program.
* **M2.5 Call-site bridge** — largely done: `GExpr`-parameterised bodies, `instantiate` transport,
  `depth_substE`. Retarget to the density rail.
* **Criterion:** a NEW gadget contract is fill-in-the-blanks, ~40 lines, requiring no new insight.
  Demonstrate on two rank-0 gadgets.
* **Risk:** medium. If a combinator needs a hypothesis that a real gadget cannot satisfy, the
  record shape is wrong — find that out on two gadgets, not on twenty.

### M3 — Rank 0–2 gadgets  (leaves + arithmetic primitives)
Follow `Inline.g25Ranks`. Rank 0: `cxCascade`, `gidneyFirst/Interior/Last`,
`gidneyMeas*Rev`, `loadConst`, `maskedPhaseFlips`, `mxDescending`, `mzDescending`,
`powerProduct`, `powerProductRelease`, `prepMaskedP`, `ventCorrectAt`, `finalCxCascade`.
Rank 1: `accYSwapG`, `gidneyForwardProp`, `gidneyMeasReverse`, `lookupPP`, `ventPhaseup`.
Rank 2: `gidneyAddNoCarry`, `gidneyForward`.
* **Criterion:** `contracts complete: 23/23` for ranks 0–2.
* **Risk:** medium-low once M2 lands. This is the bulk-mechanical part.

### M4 — Rank 3–5 gadgets and the four stages
Rank 3–4: `conditionalAddPNC`, `gidneyAddMeasured`, `gidneyCompareRaw`, `gidneyModAddSub`,
`addConstMeasured`, `gidneyCompare`, `gidneyModAddBack`. Rank 5: the per-window step gadgets.
Then the stage theorems:
* **M4.1 `loop1`** — `Q_dlog += sum_k D'_{p,k} e_k`, windowed. First full stage value theorem.
* **M4.2 `loop2`/`unloop2`** — compression preserving `mod (p-1)`.
* **M4.3 `loop3`/`unloop3`** — windowed exponentiation `g_p^S mod p`, and its uncompute.
* **M4.4 `loop4`** — truncated modular accumulation. **This is where the paper's deviation bound
  `O(A 2^-f)` becomes a circuit theorem.**
* **Criterion:** each stage has a value theorem + a cleanliness theorem, quoted by the next stage.
* **Risk:** medium. `loop4` couples to §0.4's arithmetic; do the deviation algebra first.

### M5 — Vent closure  (the novel result)
Formalize what M1 measured: every deferred phase correction is discharged. This includes the
`loop1_vent` accumulation across the whole prime loop and its final discharge, plus the
`push_uncompute_info` / `pop_uncompute_info` pairing between `loop3` and `unloop3`.
* **Criterion:** a theorem that the composed program's phase is trivial on the support —
  the formal analogue of `verify_clean_finish`.
* **Risk: HIGH.** Gated by M1. If M1 finds a defect, this milestone changes shape.

### M6 — `approx_modexp` = THE INTERFACE
Compose M4 + M5 into one theorem: the instantiated frozen program maps the initial state
(uniform exponent ⊗ mask) to `|psi_1~>` with modular deviation `<= eps`, all registers clean,
phase discharged.
* **Criterion:** one `Prop`, `PreparesMaskedState prog eps`, PROVED — not assumed.
* **Note:** define this `Prop` at M2 time so every circuit theorem has a consumer from day one.

### M7 — Frequency-basis measurement
Semiclassical inverse QFT, phase-gradient kickback, both error terms (§0.1.4).
* **Criterion:** shot-failure contribution bounded, with the once-not-per-use argument formalized.

### M8 — Analysis layer
Formalize §0.4 against the interface: deviation ⇒ `eps/S` infidelity ⇒ `P_deviant <= 2 sqrt(eps)`;
the `(P-w)/(P(P-1))` peak theorem; EH post-processing (reuse `EkeraSuccess.lean`). A1–A6 enter
here **as hypotheses named from the M0.4 ledger**.

### M9 — Capstone
`interface (proved) + ledger (hypotheses) => factors of N with probability >= bound`, every
hypothesis visible in the statement. Plus a non-vacuity witness at a concrete configuration and an
attributable negative control.

---

## 3. METRICS  (track distance, not throughput)

Report every turn:
* `gadget contracts complete: k/41`
* `stages complete: k/6` (loop1, loop2, loop3, loop4, unloop3, unloop2)
* `interface obligations remaining: k`
* `assumptions in the capstone: k` (should equal the ledger, and never grow silently)

**Do NOT report `#verify_clean` counts as progress.** The 2026-08-02 session reached 123 gates
while the end-to-end row never moved off `none`.

---

## 4. DESIGN PRINCIPLES  (these override convenience)

1. **Clear abstraction boundary.** Build the bridge; never smuggle the lower layer upward.
2. **Separation of proof obligation.** `_of_valid` / `_of_bands` shapes; `apply ...; all_goals assumption`.
3. **Program separate from proof.** NEVER edit `Gidney2025Direct.lean` to make a proof go through.
   Anchor every adapter object with a `_factors` / `_shape` equation proved by `rfl`.
4. **No cheating.** No `native_decide`; no `decide` in real theorems (`#guard` / `rfl` fine); no
   `sorry`; `#verify_clean` on every theorem; a non-vacuity witness AND an attributable negative
   control in the SAME increment.
5. **Reuse as much as possible.** Grep for the STATEMENT SHAPE, never the name you would have
   chosen. Report which greps you ran.
6. **Numerical confidence first.** If unsure what to do or whether a statement is true, model it in
   Python first. This paid off four times on 2026-08-02 and killed one whole approach before any
   Lean was written.
