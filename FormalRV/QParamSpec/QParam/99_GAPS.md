# 99_GAPS — WHAT THE CENSUS REFUTED

**167 gaps across 8 columns and 110 units.** Full unabridged list: [`99_GAPS_raw.md`](99_GAPS_raw.md).
This file is the synthesis: the themes that recur across columns, ordered by how much they change
the design in [`FormalRV/QParamSpec/SPEC_SYNTAX_DESIGN.md`](../FormalRV/QParamSpec/SPEC_SYNTAX_DESIGN.md).

★ **Read this before concluding the syntax is adequate.** The interesting result of `QParamSpec/` is
not that 110 units could be written down. It is *what could not be*.

---

## §1 THE FOUR FINDINGS THAT INVALIDATE PART OF THE DESIGN

### 1.1 ⚠⚠ THE `Pr[…]` EVENT GRAMMAR IS UNUSABLE ON GIDNEY 2025 — the column it was designed for

`SPEC_SYNTAX_DESIGN.md` §3.5 widened the probability grammar specifically so it would survive
contact with Gidney21/25, and reasoned from `shor_S`. The census result:

> **THE BORN RAIL DOES NOT EXIST** in the Gidney-2025 column. `c_eval` yields a `DensityMat` and
> nothing maps that to a probability of a measurement outcome; `probability_of_outcome` exists only
> for state **vectors** (`MainTheorem.lean:116-121`). This is a missing **definition**, not a
> missing proof.

⇒ The top-level `ensures` for `program`, `gApproxModexp` and `gQftMeasure` are **all refused**.
§3.5's event grammar cannot be exercised on the very column that motivated it. The design's
recommendation to "canonicalise on `recProb`" is sound for *vanilla Shor* and does not reach
Gidney 2025 at all.

### 1.2 ⚠⚠ `q[e1,e2)` CANNOT NAME A SINGLE GIDNEY-2025 REGISTER

Every arithmetic register in that column lives on the **stride-3 Gidney frame** — value bit `i` at
`base+3i+1`, addend at `base+3i`, carry at `base+3i+2`. A contiguous half-open slice cannot name
`Q_dlog`, `Q_result`, `Q_residue`, `Q_helper` or the gradient **at all**. So `clean q[band] returns
|0>` and `qubits: [e1,e2)` are either *wrong* (they include addend and carry wires) or unwritable.

⇒ A **strided band form** `q[base, base+3*n : 3]` is required, not optional. The design has no
such form and the `⊗`-between-writers soundness argument must be rechecked under it.

### 1.3 ⚠⚠ THE PRIVATE 0-BASED RECORD IS AN EXPRESSIVENESS **LOSS** ON SHIPPED PROGRAMS

`Circ.mz q` is `measure q q ⨾ cif q (X q)` — **the classical slot index IS the wire index**
(`GateLang.lean:491`). With records private and 0-based, `c[q]` is wire `qubits+q`, a *different*
index. Every release in the Gidney-2025 column (`mxDescending`, `mzDescending`,
`gidneyModAddBack`, `powerProductRelease`) is built from `mz`, so **the surface cannot spell the
program's most common instruction.**

Worse, Gidney-2025's feed-forward design turns on **absolute slots that survive gadget boundaries**:
`gLoop3Step` writes `phase_wrap` to `recBase + (j-2)*W3b + k` and `gUnloop3Step` reads it
`4*(W3a-2)*W3b` instructions later. A private 0-based record cannot express that at all. GE2021 has
the same problem (`ge2021Unlookup`, `gExpAllMeasure`, `gExpWindowRead`).

⇒ This is not a transcription inconvenience. It is a **standing ruling of the surface**
(`records-are-zero-based-and-private-per-gadget`) colliding with two shipped programs. One of the
two has to move, and that is an owner decision.

### 1.4 ⚠ `distinguishes <env> from <env>` IS THE WRONG SHAPE FOR MOST SHIPPED CONTROLS

The repo's **best** non-vacuity controls are not parameter points:

| control | shape | column |
|---|---|---|
| `hLayerCollapsed` vs `nparH` (the `+ i` deleted, identical cost ledger) | two **programs**, one env | primer |
| `majCell_wiring_is_load_bearing` (final Toffoli's controls permuted) | two **programs**, one env | primer |
| `deferMz` vs `Circ.mz` (`classicalFree` / `reverseOk`) | two **programs**, one env | primer |
| `eWin := m` vs `eWin := 0` | **gadget-environment substitution** | GE2021 |
| `gRunwayAdd := QCLA shim` | **gadget substitution** | GE2021 |
| `G25Instance.validated` matching *neither* shipped env | **instance-vs-env mismatch** | Gidney2025 |

None is writable. And these are precisely the attributable, same-gate-count controls the repo built
deliberately. ⇒ `distinguishes` needs a **program/gadget-substitution form**, not just an env pair.

---

## §2 GRAMMAR BUGS — small, and each one blocks real units

1. **`clean` HAS NO REFUSAL FORM.** The grammar admits only `<clean-line>+` or `none borrowed`.
   Six Gidney-2025 units need `refused because …`. Without it, **a missing cleanliness fact is
   silently spelled `none borrowed`** — the exact omission-becomes-silence failure the whole design
   exists to prevent. **Fix this first; it is a one-line change with a large blast radius.**
2. **NO CHANNEL-EQUATION `ensures` FORM** (predicted last turn, now confirmed on four units):
   `probeSpec.S` — *the norm's own reference spec* — `uncompute_channel`, and GE2021's central
   `Stage5_RealisesRef` are all `∀ρ, c_eval C ρ = …` over **every** density operator, including ρ
   entangled with wires outside the gadget. All four `ensures` forms are basis-frame-indexed.
   ⇒ A fifth form is mandatory.
3. **NO `min`, NO `alignUp`.** Gidney-2025 writes `min w1 (m - j*w1)` as `w1 - (w1 - (m - j*w1))`
   because `GExpr` has no `min` and `.sub` truncates; every table offset is
   `alignUp x m = ((x+m-1)/m)*m`. Both are writable and **unreadable**, which defeats the point.
4. **NO BOOL LAYER.** `djF : Nat → Nat → Nat → Bool`; the phase needs a Nat exponent and the
   decision `↔` needs a Bool comparison. `SExpr` is N/ℝ/ℂ only.
5. **NO UNBOUNDED `forall`** (`dj_decides_constancy`'s RHS is `∀ x : Nat`).
6. **`qubits: [e1,e2)` IS ONE INTERVAL** — a footprint that is a band ∪ a free wire is unwritable
   (`gadgetPaper`).
7. **`Pr[cite Pred(c[band], …)]` TAKES ONE BAND; `EHGoodPair` NEEDS TWO** (`j ∈ [0,nA)` and
   `k ∈ [nA,nExp)`).

---

## §3 THE RESOURCE DICTIONARY IS UNDER-SPECIFIED IN FIVE INDEPENDENT WAYS

1. **IT CANNOT BE UNCONDITIONAL.** `rzLadder` is `{clifford: n}` at `j∈{0,1}`, `{t: n}` at `j=2`,
   `{rot: n}` at `j≥3`. `rungCell` is `{t: 2}` at `k=0` and `{rot: 2}` at `k≥1`. **Both splits are
   theorems.** A flat dictionary is *wrong* at one branch of every class-shifting gadget — and
   `SPECS.md` §B2's "count: n rotations" is false for three of four index classes.
2. **NO EXPECTED-COST UNIT, AND GIDNEY-2025'S TABLE IS AN EXPECTED-COST TABLE.** `main.tex:1125`:
   *"The Toffolis column is expected Toffolis per factoring (not per shot)"* — hence 2.5 additions
   and 1.5 lookups. `Circ.costN?` charges a `cif` body **unconditionally**. At `rsaD`: 37311
   unconditional vs 34396 in the paper's unit vs 34321 tabulated. **These are three different
   quantities** and the dictionary can state one.
3. **NO EVIDENCE TIER.** GE2021Paper's *entire* resource column is `#guard` — untrusted evaluator,
   creates no declaration, invisible to `#verify_clean`. The backbone splits into kernel `rfl` at a
   toy env and `#eval` only at the shipped `numWinMul = 8`. **A dictionary printing `624` with no
   tier attached is a stronger claim than the repo makes.**
4. **NO COMPARATIVE KEY.** "Measured uncompute costs the compute stage's Toffolis **plus nothing**,
   where re-running costs **twice** them" is the entire point of `gadgetPaper`, and GE2021's
   undercount result *is* a divergence between two programs. No relation between two programs exists.
5. **NO WHOLE-PROGRAM TOFFOLI FOR GIDNEY 2025** — the column's headline metric. `20806` never
   multiplies a count in the AST walk; the 6.5e9 headline is reproduced only under a *different*
   counter and a *different* prime count (21640, not 20806), landing at 6.777e9 = 1.043×. One
   `toffoli:` line cannot hold both.

Also: **`depth:`/`width:` are refused in every column but the toy configurations.** `opSupports`
refuses `.call` and evaluates every loop bound; `gLoop1` alone unrolls to ~1.24M AST nodes at
`rsaD`, and `decide` overflows the kernel stack at the *smallest valid* configuration. GE2021's
depth claim is the **paper's title claim** ("8 hours", constant-depth addition via carry runways)
and the repo cannot state it.

---

## §4 THE VACUITY GAP — the six-line form detects none of these

**This is the most serious finding for the design's own justification.** §0 of the design argues the
DSL earns its place by making omission a *refusal*. But the census found that the shipped
obligations most in need of refusal **pass the grammar unchanged**:

- `RelocUsesHighScratch n addBase := addBase + n ≥ addBase + n` — an `x ≥ x`.
- `MaskedPhaseFlipsNeedsPhaseClause := ∀ f, f = f`.
- `MulAccUsesShiftedConstant := ∀ i, X = X`.
- `ControlDisciplineIrrelevant k A B := ∀ x, A x = B x` — satisfiable by `B := A`, i.e.
  **prover-chosen**; three siblings likewise.
- `qromCoh_meets_coherenceTransparency`'s `hwt` is **unsatisfiable** for any reader that writes
  anything — an unbounded `∀ ctrl : Nat` beside a `< dim` side condition.

GE2021's own ledger splits that column's parameter-only obligations **14 content-free / 5 live**.
Nothing in the six-line block detects an `x ≥ x`, and nothing records **which side of an `ensures`
is prover-supplied**.

⇒ The design's headline justification — "a missing line becomes a refusal" — is **necessary but
demonstrably not sufficient**. A content-free line is not a missing line.

---

## §5 THINGS THAT ARE NOT SPEC LINES AT ALL, AND HAVE NO CATEGORY

The W/S/A/R/N frame assumes every obligation is about *this unit's* behaviour. Six real, shipped
obligation classes are not:

1. **STRUCTURAL / CIRCUIT-VALUED LAWS.** `G25ProgramSpec` pins `body = scatterBand ⨾ tail`,
   `tail = primeLoop ⨾ tailAfterPrimes`, and three `dFrag` polarities, each with a refuting control.
   ⚠ **This is the only spec in the Gidney-2025 column the program can actually falsify, and it has
   no surface form.**
2. **GLOBAL CROSS-GADGET INVARIANTS.** "Every deferred phase is paid exactly once" spans four
   gadgets (loop1 vents, loop3 pushes, unloop3 pops, cleanup pays lookup3c's). The block is per-unit.
   The backbone review names its absence as composition gap J6.
3. **ERRATA.** Three GE2021 defects exist only as repaired parameter invariants or prose: the
   multiply-add that read 2 of 8 factor qubits and **computed the wrong function at 6.1% ≈ chance**;
   `ge2021Unlookup` dropping the table slice (9 of 12 windows left with an address-dependent
   residual); the semi-classical read measuring in the Z basis with no closing Hadamard — *a fair
   coin carrying no phase information*. There is no `was false at` line.
4. **RESOURCE BLINDNESS AS A CLAIM.** `eWinPinned_is_cost_identical_to_the_stage` proves the shipped
   stage and the recycled counterfactual have **bit-identical cost records** — so no `resource`
   statement can separate them. That blindness is the attribution for the whole column.
5. **"PROVED MODULO ONE NAMED ASSUMPTION."** GE2021's whole-program `ensures` is conditional on
   `ProgramChannelMatchesMeasuredOracle`, the sole field of `GE2021IdealQFTAssumptions`.
   `refused because` collapses that to the same token as *"nothing is known"*.
6. **A PROVED PARAMETER-LEVEL DICHOTOMY.** `dj_promise` — `f_a` constant **iff** `a = 0`, otherwise
   exactly balanced — is what makes DJ's `S` a statement about *Deutsch–Jozsa* rather than about an
   arbitrary circuit. It has no field, and the repo compensates with a corollary.

---

## §6 SEMANTIC GAPS THE SYNTAX MERELY REPORTS (not its fault, but it must not hide them)

- **Two incompatible cleanliness spellings** (`P ρ Pᴴ = ρ` vs `P ρ = ρ`), **no bridge theorem**.
- **Three incompatible Born read-offs**, only the DJ `n=1` bridge relating any pair.
- **Two depth models** — `gateDepth` says `1` for `nparH`, `Layering.toffoliDepth` says `0`. Both
  proved. One surface key.
- **Two semantic rails in one `ensures`** — `MAJ`'s action is on `Gate.applyNat`
  (reversible-classical basis permutation), *not* on `Circ → BaseCom → c_eval`. It says nothing
  about superpositions and the grammar cannot mark which rail a line lives on.
- **`qubitSwap`'s action is unproved**, and `Circ` has **no SWAP constructor** — so the IQFT's
  missing bit-reversal stage is inexpressible twice over. The residual is a *classical index map on
  the record band*, for which there is no key.
- **`(BR_a ⊗ BR_b) ∘ twoRegQFT`** — GE2021's reference unitary — needs a unitary-composition layer
  that does not exist.
- **35 of 46 reachable Gidney-2025 gadgets are unspecified upstream.** This census covers 26 units
  and does **not** close that gap. `gidneyMeasInteriorRev`/`gidneyMeasFirstRev`'s carry releases are
  still Z-basis — a live, separately recorded defect.

---

## §7 WHAT THIS MEANS FOR THE PLAN

**Phase 1 (`requires` only) is unaffected** and remains the right first bet.

**Phases 3–6 need design changes before they start:**

| change | forced by |
|---|---|
| `clean … refused because …` | §2.1 — one line, blocks 6 units |
| a fifth `ensures` form: channel equation | §2.2 — blocks the *norm's own probe* |
| strided bands `q[b, e : s]` | §1.2 — blocks **every** Gidney-2025 register |
| absolute-slot records, or `mz(q)` as a primitive | §1.3 — blocks the most common instruction in two columns |
| `distinguishes` over program/gadget substitution | §1.4 — blocks the repo's best controls |
| per-key conditional resource values | §3.1 — two shipped splits are theorems |
| an evidence tier on every resource key | §3.3 — `#guard` ≠ `rfl` ≠ `#eval` |
| a structural/circuit-valued spec category | §5.1 — the only falsifiable G25 spec |

**And one claim in the design doc should be withdrawn:** §3.5 says the probability grammar was
widened so it would serve Gidney21/25. It serves *vanilla Shor*. Gidney 2025 has **no Born rail at
all**, so no `Pr[…]` line is writable there — a missing definition, not a missing proof. Until that
definition exists, the design's probabilistic layer is validated against exactly one column.
