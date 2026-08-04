# GE2021 — the ideal-QFT assumption, the omitted error term, and what to do next

**Status:** diagnosis + plan. Nothing here is kernel-checked unless it says so.
**Paper:** `Library/1905.09749/source/main.tex` (Gidney & Ekerå 2021, arXiv:1905.09749).
Every paper claim below is quoted with its `main.tex` line. Every repo claim has a `file:line`.
Arithmetic is reproduced in `.recycle_design/validate_ge2021_qft_gap.py`.

> **Read this before planning anything.** A handoff doc is an unaudited claim set. The items marked
> **[VERIFIED]** were read first-hand from the cited line. Items marked **[ESTIMATE]** are my
> arithmetic, not the paper's, and are reproducible from the script. Items marked **[UNAUDITED]**
> came from a subagent and have not been independently re-read.

---

## 1. The headline: GE2021 assumes an ideal QFT, and its error budget omits the real one

**[VERIFIED] main.tex:533**, verbatim:

> *"Note furthermore that when we analyze the success probabilities of Shor's algorithms, and the
> various derivatives, we assume the use of an ideal QFT even though the implemented QFT is
> technically an approximation."*

**[VERIFIED] main.tex:529–531** — what is actually implemented:

> *"In the QFT, a sequence of classically controlled gates that shift the phase by 2π/2^k for various
> integers k up to the QFT dimension are applied to the control qubit for each modular
> multiplication. This sequence can be combined into a single shift, and implemented using e.g. the
> technique in [bocharov2015rus], to a level of precision far below other sources of error in the
> algorithm without incurring a noticeable cost."*

So the implemented QFT is **one synthesised z-rotation per exponent qubit**, at a precision that is
**never given a symbol or a number**.

**[VERIFIED] main.tex:1088–1092** — the paper's own enumeration of what enters the "retry risk" ε:

> *"To derive an upper bound on the overall probability of errors occurring, we separately estimate
> the probabilities of **topological errors** …, of **approximation errors occurring due to using
> oblivious carry runways and the coset representation of modular integers**, of **magic state
> distillation errors**, and of the **classical post-processing algorithm failing** …"*

**Four sources. The QFT synthesis error is not one of them** — consistent with, and explained by,
the assumption at :533. The "approximation errors" bullet is explicitly scoped to runways + coset,
which is exactly what §"Approximation error" (main.tex:734–757) computes.

⇒ **The reported retry risk — 31% at n = 2048 (main.tex:1147 table) — excludes the QFT approximation
by construction**, and the "expected" runtime/volume columns, which scale as `1/(1−ε)`, inherit that.

### 1.1 How big is the omitted term? [ESTIMATE]

Deviation is subadditive under composition (Gidney arXiv:1905.08488, `theorem:subadditive-compose-deviation`,
`Library/1905.08488/source/main.tex:394`), so `n_e` rotations each within `ε` contribute at most `n_e·ε`.

| n | n_e | rotations | ε needed to sit at/below the paper's own approximation term | T/rotation | total T (QFT) | QFT T ÷ modexp T |
|---|-----|-----------|--------------------------------------------------------------|-----------|---------------|------------------|
| 1024 | 1493 | 1493 | 2.3e-06 | 56 | 8.4e+04 | 4.4e-05 |
| **2048** | **3029** | **3029** | **1.6e-06** | **58** | **1.8e+05** | **1.4e-05** |
| 3072 | 4565 | 4565 | 5.4e-07 | 63 | 2.9e+05 | 7.5e-06 |
| 4096 | 6101 | 6101 | 1.4e-07 | 68 | 4.2e+05 | 4.7e-06 |

`n_e = 3(n/2 − 1) − 40` is the paper's own formula (main.tex:1145 table). T-per-rotation uses the
standard `≈ 3 log₂(1/ε)` synthesis cost; the paper cites `bocharov2015rus` but states no ε.

**Verdict: the omission is repairable and the paper's headline survives.** At n = 2048 the whole QFT
costs ~1.4×10⁻⁵ of the modular exponentiation's T count. *But the paper never states ε, never counts
the rotations, and never adds `n_e·ε` to the retry risk.* The 31% is therefore **conditional on an
unstated parameter**.

That is the honest, defensible claim. It is not "the paper is wrong". It is: **the error budget is
incomplete in a specific, nameable, quantifiable way, and we supply the missing term.**

### 1.2 Two further findings in the same budget

**(a) Independence, not a union bound. [VERIFIED] main.tex:1093:**
> *"We combine these error probabilities, **assuming independence**, to derive an upper bound…"*

For a failure-union, `1 − ∏(1−pᵢ) ≤ Σpᵢ`. Independence is therefore the **optimistic** side of a
union bound, and no justification for it is given. Illustratively, with
`p = (0.27, 0.001, 0.02, 0.01)`: independent `0.2925` vs union `0.3010` — a 2.9% relative gap. Small
here because one term dominates, but it is an assumption, not a derivation. **[ESTIMATE]**

**(b) The advertised 0.1% is not the optimized 0.1%. [ESTIMATE]** §"Approximation error"
(main.tex:743–757) illustrates the deviation at `g_pad = 2 lg n + lg n_e + 10`, i.e. `dev_off = 10`,
concluding *"roughly 0.1%"*. The **optimized** n = 2048 row (main.tex:1147) uses `dev_off = 4`,
which by the paper's own formula gives ≈ **0.5%**, five times the advertised figure. The methodology
(main.tex:1086) does say the bound is recomputed per parameter set, so this is a presentation gap
rather than an error — but the "0.1%" number should not be quoted for the headline configuration.

---

## 2. The honest diagnosis: what has actually been blocking us

**It is (b): re-exploration of something already settled — and settled by this project itself.**

The `FormalRV/Audit/GidneyEkera2021/Recycled/Interleaved/` column (30+ modules) is an attempt to
prove that the **semiclassical, control-recycled QFT reproduces the ideal QFT's Born statistics** on
GE2021's circuit. That is: `hper`, `hdiag`, the record-band marginal, the band defect, the
window-reset guard, `RecycledRealizesQFTIdeal`, and everything built on them.

**That is precisely the statement GE2021 declares as an assumption at main.tex:533.**

Worse, this project's own cross-session memory recorded the correct classification on **2026-07-13**,
in `memory/ge2021-qft-ideal-assumption.md`:

> *"**DEN-iii** (the exact semi-classical = ideal density-level Griffiths–Niu equality) is therefore
> **BEYOND-PAPER / optional**, not a required gap. **Do NOT build density partial-trace/reset
> infrastructure to grind it** unless the qubit-count headline is explicitly the priority."*

The Recycled/Interleaved column is exactly that infrastructure. The instruction was written, then
not followed.

### 2.1 The nuance that keeps this from being a total write-off

The semiclassical QFT ≡ coherent QFT equivalence is **exact** (Griffiths–Niu; deferred measurement),
not approximate — so this work is not mathematically hopeless, and parts of it are genuinely proved
(e.g. `semiClassicalSingleRegIQFT_bornMarginal_holds`, the single-register case). It is simply **not
required by the paper**, and it is the most expensive available path.

**Critically:** what the recycled construction actually needs to contribute in order to support
GE2021's *resource* headline (20M qubits — which depends on recycling control qubits) is a
**syntactic** property: the circuit exists, is well-typed, and has the claimed wire count. Counting
qubits does not require `hper`. The column has been proving a Born-probability property to support a
counting claim.

### 2.2 Where the real mathematics lives, and that it is already on disk

GE2021 proves almost no correctness of its own. It delegates:

| What | To | In the Library? |
|---|---|---|
| Success probability / post-processing (≥99%) | Ekerå–Håstad; Ekerå `ekeraa2017pp` (main.tex:1106) | `1702.00249` = Ekerå–Håstad 2017 ✔ |
| Approximation error (deviation, subadditivity, 2√ε trace distance) | Gidney arXiv:1905.08488 (main.tex:738) | `1905.08488` ✔ |
| Semiclassical QFT | Griffiths–Niu (main.tex:528) | — |
| Control-qubit recycling | Mosca–Ekert, Parker–Plenio (main.tex:529) | — |
| Rotation synthesis | `bocharov2015rus` (main.tex:530) | — |
| Layout / AutoCCZ | Gidney–Fowler arXiv:1905.08916 | — |

**Consequence: no amount of work on GE2021's own text will produce a success-probability analysis.**
It is not there. Anyone trying to derive it from this paper is looking in the wrong document.

The repo already knows this in places — `Deviation/ResourceLedger/Gidney2019QuantumDeviation.lean`
**proves** the 1905.08488 central theorem (fidelity ≥ 1−2ε ⇒ trace distance ≤ 2√ε). That machinery
exists and is reusable. **[VERIFIED]**

---

## 3. The assumptions to extract, name, and use unproved

These are the items the paper does **not** establish. The proposal is to state each as a named
`Prop`, consume it explicitly, and flag it — rather than carry the burden of proving it.

Suggested home: `FormalRV/Audit/GidneyEkera2021/PaperAssumptions.lean`, one section each, every entry
carrying the `main.tex` line it comes from and a one-line "what a reader must independently verify".

**A1 — the ideal-QFT success analysis.** *(paper states it as an assumption)*
```lean
/-- GE2021 main.tex:533 analyses success probabilities on an IDEAL QFT, while implementing an
    approximation. This Prop is the paper's assumption, NOT a theorem of the paper. -/
def IdealQFTSuccessAnalysis (successIdeal successReal δ : ℝ) : Prop :=
  successIdeal - δ ≤ successReal
```
Cannot be proved here because the paper supplies no δ. Discharging it means fixing a synthesis
precision and proving the transfer — see §4, step 2, which is *achievable*.

**A2 — the unstated synthesis precision.**
```lean
/-- Each of the `n_e` combined phase shifts (main.tex:529-531) is synthesised to within `ε`.
    GE2021 cites `bocharov2015rus` but states NO value of `ε`. -/
def QFTSynthesisPrecision (n_e : ℕ) (ε : ℝ) : Prop := 0 < ε ∧ ε < 1
```
A reader must supply ε from the synthesis literature. §1.1 gives the value that suffices.

**A3 — independence of the error sources.**
```lean
/-- main.tex:1093 combines the four error probabilities "assuming independence".
    This is the optimistic side of a union bound; the paper gives no justification. -/
def ErrorSourcesIndependent (p : List ℝ) (total : ℝ) : Prop :=
  total = 1 - (p.map (fun q => 1 - q)).prod
```
Pair it with the provable `independent_le_union : 1 - ∏(1-pᵢ) ≤ Σ pᵢ` so the gap is explicit.

**A4 — Ekerå–Håstad classical post-processing.**
```lean
/-- main.tex:1106: "a single correct run … suffices for the RSA integer to be factored with at
    least 99% success probability in the classical post-processing", cited to ekeraa2017pp.
    NOT proved in GE2021. Requires lattice/CVP results absent from Mathlib. -/
def EkeraHastadPostProcessingSucceeds (p : ℝ) : Prop := 0.99 ≤ p
```
Genuinely open *for us*: needs LLL/CVP, which Mathlib does not have. This is a legitimate
"extract and flag" item, and the honest one to lead with.

**A5 — the topological error model.** main.tex:913 gives a closed-form surface-code error estimate
with fitted constants. It is a hardware/noise **modelling** assumption and is not formalisable even
in principle. Name it, cite it, move on.

---

## 4. The plan — an END-TO-END result carried on NAMED assumptions

**Strategy (set by the user, 2026-08-02).** We still deliver an end-to-end semantic correctness
result. Unproven assumptions are *allowed and expected* — because the exact circuit and resource
figures GE2021 reports are either unformalisable or rest on things the paper never proves. The set of
assumptions we are forced to invoke **is the deliverable**: it is what makes the criticism legitimate
rather than a complaint. We formalise a paper-faithful circuit, prove everything provable, and where
the paper leaves a hole we name it, consume it explicitly, and point at the line.

### 4.0 ★ THE STRATEGIC DECISION: program the IDEAL QFT, and report ITS resource count

**We formalise the ideal QFT. We do not implement the semiclassical / control-recycled QFT.**

The paper's own text forces the split:

* main.tex:533 — success is analysed assuming an **ideal QFT**;
* main.tex:529 — the implementation **recycles** control qubits;
* main.tex:78/:603 — the reported space is **3n + O(lg n)** logical qubits, which *excludes the
  exponent register* precisely because of that recycling;
* main.tex:482 — the exponent register is **n_e = 1.5n + O(1)** qubits.

An ideal QFT cannot act on qubits already measured and reused. **So the circuit GE2021 costs and the
circuit GE2021 analyses are different objects.** We formalise the analysed one and report its cost.

Quantified in `.recycle_design/validate_ideal_qft_resource_gap.py` (block 0 reproduces the paper's own
226×63 board at n=2048 exactly):

| n = 2048 | costed (recycled) | analysed (ideal QFT) | delta |
|---|---|---|---|
| logical data qubits | 6,189 | 9,218 | **+48.9%** |
| full board | 14,238 | 17,267 | **+21.3%** |
| physical qubits | 20 Mq | ~24.3 Mq | **+21.3%** |
| T gates | 1.29e10 | +2.65e8 | **+2.05%** |

Stable at ~49% data-qubit increase for n = 1024…8192. ⚠ The claim is **not** "the construction
fails". It is: *the reported resource figures belong to a circuit whose success probability the paper
does not analyse.*

### 4.1 The assumption taxonomy — this is the contribution

Every assumption the end-to-end theorem carries must be classified. The taxonomy is the paper
criticism:

- **Type A — the paper states it as an assumption.** Legitimate to inherit; we cite it and flag that
  it is unproven. *Example:* A1, ideal QFT (main.tex:533).
- **Type B — the paper NEEDS it but never states it. ⚠ THIS IS THE FINDING.** *Example:* A2, the QFT
  synthesis precision `ε` — the error budget at main.tex:1088–1092 has four terms and no QFT term, so
  the reported retry risk is conditional on an `ε` that appears nowhere in the paper.
- **Type C — not formalisable even in principle** (hardware/noise modelling). *Example:* A5,
  the surface-code error model (main.tex:913). Names the boundary of *any* formal verification.

A capstone that carries only Type A and Type C assumptions is a faithful formalisation. Every Type B
assumption it carries is a gap in the paper.

### 4.2 The target theorem

```lean
theorem ge2021_end_to_end_success_under_named_assumptions
    (S : EHWeldSetting) (n n_e cm : ℕ) (ε δTop δDist δPost : ℝ)
    (hA1 : IdealQFTSuccessTransfer successIdeal successReal (qftDeviationBound n_e ε))
    (hA2 : QFTSynthesisPrecision n_e ε)
    (hA4 : EkeraHastadPostProcessingSucceeds pPost)
    (hA5 : TopologicalErrorModel cycles δTop)
    (hpad : 8192 * A ^ 2 * W ≤ 2 ^ cm) :
    (1 / 16 : ℝ) - qftDeviationBound n_e ε ≤ successReal
    ∧ CorrectedRetryBound [δTop, δApx, δDist, δPost] n_e ε total
```

The left conjunct is the semantic correctness result; the right is the corrected resource claim.

### 4.3 Ordered steps

**S1 — assumption ledger. ✅ DONE.** `FormalRV/Audit/GidneyEkera2021/PaperAssumptions.lean`
(A1–A5 named, inhabited, `combineIndependent_le_union` proved, in the root build).

**S2 — classify each assumption Type A/B/C, as theorems.** One `def AssumptionType` and a table with
a paper line per entry. *Vacuity risk:* low. *This is the criticism, in kernel-checked form.*

**S3 — the Born-transfer lemma.** `|P_real(G) − P_ideal(G)| ≤ traceDistance real ideal` for any
measured set `G`.
*Reuse first:* `Gidney2019QuantumDeviation.quantum_deviation_trace_distance_le` (**proved**,
`:153`) and `PmDistLocalDeviation.pmDist_le_of_agree_off` (`:59`). Check whether the Born step
already exists before writing it — it may.
*Vacuity risk:* **medium.** The statement must quantify over the actual good set, not a free `G`.

**S4 — compose to the real-circuit success bound.**
The ideal-QFT bound **already exists**: `EHMulConcreteCapstone.ehMul_from_zero_prepScratch_success_concrete`
(≥ 1/8 − error, on the literal from-|0…0⟩ circuit) chained with
`EkeraHastadEndToEnd.ge2021_success_bound_positive` (error ≤ 1/16 under the coset pad) gives **≥ 1/16**.
Add the coset+runway trace distance (machinery proved) and A2's `n_e·ε`.
*Vacuity risk:* **the one to police.** The conclusion must be about the same circuit term the
capstone names, not a lookalike.

**S5 — the corrected retry budget. ◑ PARTLY DONE.** `combineIndependent_le_union` and
`corrected_exceeds_paper` are proved. Remaining: instantiate at n = 2048 with the paper's own
figures and state the corrected number.

**S6 — the capstone, with every assumption explicit** — plus, mandatorily,
`assumption_bundle_is_jointly_inhabited` at the n = 2048 parameters. **Without joint inhabitation the
capstone is vacuous**, and this repo has shipped exactly that failure before
(`memory/bundle-inhabited-but-step-unsatisfiable`, `memory/separating-obligation-before-aggregate-config`).

**S7 — the gap report.** A module whose theorems state which assumptions are Type B, i.e. the list of
things GE2021 needs and does not supply. This is what gets written up.

### 4.4 Resolving the standing "no coherent-QFT bridge" directive

An earlier user directive (`memory/no-coherent-qft-bridge-attack-real-circuit`) bans using the
coherent QFT as a bridge, and bans `liftedTwoRegQFT`, `twoRegQFT`, `P_phys`, `phiTwin` in statements.
That directive stands for *smuggling*: using the ideal QFT to quietly claim something about the
implemented circuit.

It is satisfied by this plan, because the ideal-QFT analysis is no longer a hidden bridge — it is
**A1, a named assumption carrying the paper's own line (main.tex:533)**, and the distance from it to
the implemented circuit is exactly the quantity we bound and report. Nothing is smuggled; the gap is
the output. ⚠ The banned identifiers still must not appear in statements.

## 5. What to stop doing

1. **Stop trying to discharge `hdiag` / `hper` / `RecycledRealizesQFTIdeal`.** They are the paper's
   stated assumption (main.tex:533). If the recycled column is continued at all, continue it as a
   *resource* (wire-count) argument, which needs no Born-probability statement.
2. **Stop writing modules whose content is an audit of an earlier module.** The Recycled/Interleaved
   directory now contains defect registers, errata, obligation-collapse notes, and controls about
   controls. That is a column auditing itself.
3. **Stop restating obligations as new modules.** `repaired_hper_of_band_summed` is literally
   `P → P` (proved in `RecordBandTopBand.repaired_hper_antecedent_is_its_own_consequent`). If a
   "remaining obligation" theorem's antecedent unfolds to its consequent, it is not progress.
4. **Stop deriving from GE2021 what GE2021 cites.** Read `1905.08488` and `1702.00249` — both are on
   disk — before proving anything about deviation or success probability.

---

## 6. Handoff notes for a fresh session

**Read in this order:**
1. This file.
2. `main.tex:525–535` (the QFT assumption), `:734–757` (approximation error), `:1078–1099`
   (methodology / retry risk), `:1106` (the EH delegation). That is ~60 lines and it is the whole
   correctness architecture of the paper.
3. `memory/ge2021-qft-ideal-assumption.md` — the classification that was already right.
4. `Deviation/ResourceLedger/Gidney2019QuantumDeviation.lean` — the proved trace-distance theorem
   you will build on.

**Do not re-derive:**
- the deviation/subadditivity/2√ε results (in `1905.08488`, and the central one is already proved
  in the repo);
- the success probability (in Ekerå–Håstad, `1702.00249`; needs LLL/CVP — extract as A4);
- the semiclassical ≡ ideal QFT equivalence (beyond-paper; single-register case already proved).

**Traps that have already cost time:**
- `partial_meas_index` reads wires `[0,k)`; records live at the **top** wire numbers. Check which
  band an observable reads before proving anything about it (`memory/recycled-good-mass-reads-wrong-band`).
- A theorem whose antecedent unfolds to its consequent passes `#verify_clean`.
- After fixing a defect in one definition, grep the **gadget** and classify every application site;
  a sibling site with the same defect is invisible to a green build
  (`memory/window-reset-guard-fixed-and-zbasis-blind-test`).
- Simulations: use exact phases and a probe that can *fail*; a normalisation check can never see a
  permutation/band error.

**Operational:** `LEAN_NUM_THREADS=1 lake build` on the bare root; never two builds at once; the
wrapper's exit code lies — grep the log for `error: .*\.lean`, `error: Lean exited with code`, and
`verifier REJECTS`.
