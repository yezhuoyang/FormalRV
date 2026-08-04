# Next-session prompt — close the GE2021 ideal-QFT result

*(Paste everything below the line into a fresh session.)*

---

You are continuing a Lean 4 formalisation in `c:\Users\yezhu\Documents\FormalRV` (branch
`refactor/vanilla-shor-program-layer`). **Read `GE2021_IDEAL_QFT_GAP_AND_PLAN.md` first** — it has the
paper citations, the arithmetic, and the diagnosis this prompt assumes.

## The mission

Deliver an **end-to-end semantic correctness result for the IDEAL-QFT Gidney–Ekerå 2021 circuit,
carried on explicitly named assumptions, together with that circuit's honest resource count.**

**Unproven assumptions are allowed and expected.** They are not a weakness of the result — they are
the deliverable. Every assumption we are forced to invoke is a place where GE2021 asserts without
proving, and the assembled list is the criticism. What is *not* allowed is an assumption that is
hidden, unnamed, or smuggled into a proof.

### The strategic decision (made 2026-08-02, do not relitigate)

**We formalise the IDEAL QFT and report the IDEAL QFT's resource count. We do not implement the
semiclassical / control-recycled QFT.**

The justification is the paper's own text:

- **main.tex:533** — *"when we analyze the success probabilities of Shor's algorithms, and the various
  derivatives, we **assume the use of an ideal QFT** even though the implemented QFT is technically an
  approximation."*
- **main.tex:529** — the implemented QFT recycles control qubits: *"it suffices to have control qubits
  for the window of controlled modular multiplications currently being processed, as these control
  qubits may be **recycled**"*.
- **main.tex:78 / :603** — the reported space is *"**3n** + 0.002 n lg n logical qubits"*, which
  **excludes the exponent register** precisely because of that recycling.
- **main.tex:482** — *"The total exponent length is hence **n_e = 3m = 1.5n + O(1)** qubits"*.

An ideal (coherent) QFT cannot act on qubits that have already been measured and reused. So **the
circuit GE2021 costs and the circuit GE2021 analyses are different objects.** Formalising the ideal
one gives us the object whose success probability is actually established, and its honest cost.

Quantified (`.recycle_design/validate_ideal_qft_resource_gap.py`, block 0 reproduces the paper's own
226×63 board exactly):

| n=2048 | paper (recycled) | ideal-QFT circuit | delta |
|---|---|---|---|
| logical data qubits | 6,189 | 9,218 | **+48.9%** |
| full board | 14,238 | 17,267 | **+21.3%** |
| physical qubits | 20 Mq | ~24.3 Mq | **+21.3%** |
| T gates | 1.29e10 | +2.65e8 | **+2.05%** |

Stable at ~49% data-qubit increase across n = 1024…8192.

**The claim to defend is not "the paper is wrong."** It is: *the reported resource figures belong to a
circuit whose success probability the paper does not analyse; here is the analysed circuit, its
machine-checked success bound, and its cost.*

## What is already done — do NOT rebuild these

Verified present and green in the root build:

| Asset | Where | What it gives |
|---|---|---|
| Ideal-QFT success on the **literal** circuit | `Modexp/MulCoset/EHMulConcreteCapstone.lean:106` `ehMul_from_zero_prepScratch_success_concrete` | ≥ 1/8 − error |
| Error ≤ 1/16 under the coset pad | `Capstone/EkeraHastadEndToEnd.lean:66` `ge2021_success_bound_positive` | ⇒ **≥ 1/16** |
| Assumption ledger A1–A5 | `Audit/GidneyEkera2021/PaperAssumptions.lean` | named Props, inhabited |
| Independence ≤ union bound | same file, `combineIndependent_le_union` | **proved** |
| Deviation ⇒ trace distance (Gidney 1905.08488 central thm) | `Deviation/ResourceLedger/Gidney2019QuantumDeviation.lean:153` | **proved** |
| ℓ² distance from agree-off-bad | `Shor/GidneyInPlace/Deviation/Engine/PmDistLocalDeviation.lean:59` | `pmDist_le_of_agree_off` |
| Cost model reproducing GE2021's `estimate_costs.py` | the FTQ-VM (see `memory/ge2021-constants-provenance`) | validated |
| The numerics | `.recycle_design/validate_ge2021_qft_gap.py`, `validate_ideal_qft_resource_gap.py` | reproducible |

**The success side is therefore mostly composition, not new mathematics.**

## The two target theorems

```lean
-- (1) SEMANTIC CORRECTNESS, on named assumptions
theorem ge2021_idealQFT_end_to_end_success
    (S : EHWeldSetting) (A W cm n_e : ℕ) (ε : ℝ)
    (hpad : 8192 * A ^ 2 * W ≤ 2 ^ cm)
    (hA1 : IdealQFTSuccessTransfer  successIdeal successReal (qftDeviationBound n_e ε))
    (hA2 : QFTSynthesisPrecision n_e ε)
    (hA4 : EkeraHastadPostProcessingSucceeds pPost) :
    (1 / 16 : ℝ) - qftDeviationBound n_e ε ≤ successReal

-- (2) RESOURCE, for the SAME object
theorem ge2021_idealQFT_logical_qubits (n n_e : ℕ) :
    idealQFTLogicalQubits n n_e = paperLogicalQubits n + n_e
```

plus, **mandatorily**, `assumption_bundle_is_jointly_inhabited` at the n = 2048 parameters. Without
joint inhabitation theorem (1) is vacuous, and this repo has shipped exactly that failure before.

## Ordered plan

**S1 — assumption taxonomy as theorems.** Classify each of A1–A5 as **Type A** (paper states it —
legitimate to inherit), **Type B** (paper *needs* it and never states it — ⚠ this is the finding), or
**Type C** (hardware/noise modelling, not formalisable in principle). One theorem per assumption
citing its `main.tex` line. A2 (the unstated synthesis precision ε) is the flagship Type B.

**S2 — the ideal-QFT circuit as a first-class object.** Define it (coherent QFT over the n_e exponent
register + the existing modexp), and prove it is well-typed. **Reuse the existing QFT** — grep for
`IQFT_matrix`, `bit_reversal_swaps`, `twoRegQFT` before writing any. ⚠ The banned identifiers
`liftedTwoRegQFT, twoRegQFT, P_phys, phiTwin` must not appear in *statements*; using the ideal QFT as
a named assumption (A1) is fine, smuggling it as a hidden bridge is not.

**S3 — the Born-transfer lemma.** `|P_real(G) − P_ideal(G)| ≤ traceDistance` for the *actual* good
set, not a free `G`. Check whether it already exists before writing it.

**S4 — compose theorem (1).** `ehMul_from_zero_prepScratch_success_concrete` + `ge2021_success_bound_positive`
+ S3 + A2's `n_e·ε`. **Vacuity risk is highest here:** the conclusion must be about the same circuit
term the capstone names, not a lookalike. Grep the capstone for `applyNat`/`denote`/`c_eval` and
confirm what object it actually quantifies over before claiming a circuit result.

**S5 — the resource count.** Formalise `paperLogicalQubits n = 3n + …` (main.tex:78) and
`idealQFTLogicalQubits n n_e = paperLogicalQubits n + n_e`; prove the delta. Then reproduce the
n = 2048 table row through the validated cost model with the exponent register added.

**S6 — the gap report module.** Theorems stating which assumptions are Type B and what the resource
delta is. This is what gets written up.

## Non-negotiables

1. **Numerics before proof.** Simulate in `.recycle_design/validate_*.py` first, and *validate the
   validator* — assert sanity checks against facts independent of the claim. A probe that cannot fail
   proves nothing. Two bugs in a recent script (an ascending exponent loop; a reversed record-wire
   assignment that bit-reverses the label) were invisible to random instances and only an
   **exact-phase** test caught them.
2. **Reuse, do not rebuild.** Search by *statement shape*, never by the name you would have chosen.
   Check `git log --all --diff-filter=D --name-only` and `git log -S'<fragment>'`, and modules outside
   the build closure.
3. **Every obligation is a named `def … : Prop`** with a theorem proving it suffices. Never inline an
   assumption into a proof.
4. **Prove obstructions as theorems.** A docstring caveat is invisible to the kernel and to the next
   reader.
5. **No `decide` in real theorems** (`#guard`/`rfl` are fine).

## Traps that have already cost this project time

- **A theorem whose antecedent unfolds to its consequent passes `#verify_clean`.** Real example:
  `RecordBandObligationCollapse.repaired_hper_of_band_summed` is `P → P`.
- **`#verify_clean` gates axioms only** — it cannot see vacuity or a wrong-object theorem. Every
  non-private theorem needs a gate; check parity mechanically.
- **`partial_meas_index` reads wires `[0,k)`;** records live at the *top* wire numbers. Check which
  band an observable reads before proving anything about it.
- **After fixing a defect in one definition, grep the *gadget* and classify every application site.**
  A sibling site with the same defect is invisible to a green build.
- **Two true conjuncts can describe no single instance.** `DimensionMatchedWitness.matched_tuple_meets_four_premises`
  conjoins a dimension fact at `nWin = 2` with an error bound whose schedule has 4 windows.

## Do NOT continue

**`FormalRV/Audit/GidneyEkera2021/Recycled/Interleaved/` is closed.** It was an attempt to prove that
the semiclassical, recycled QFT reproduces the ideal QFT's Born statistics — i.e. to discharge
main.tex:533, the paper's own assumption. Under the new strategy that object is not implemented at
all. Do not resume `hper`, `hdiag`, `RecycledRealizesQFTIdeal`, or the record-band work. Leave the
modules in place as an audit record; add nothing.

## Operational

- `LEAN_NUM_THREADS=1 lake build` on the bare root. **Never two builds at once** (~8 GB/worker; this
  box OOMs). Kill orphan `lake.exe`/`lean.exe` between runs.
- **The wrapper's exit code lies** — grep the log for all three: `error: .*\.lean`,
  `error: Lean exited with code`, `verifier REJECTS`.
- Guards must all exit 0: `python scripts/check_layering.py`, `check_closure.py`, `check_claims.py`.
- New modules must be imported by `FormalRV/Audit/GidneyEkera2021.lean` or they are outside the build
  closure and prove nothing.
- **Nothing is committed and you must not commit.** `git add` only.
- ⚠ The user edits files concurrently. If a build fails in a file you did not touch, check
  `git status` for unstaged insertions before debugging it.

## Definition of done

1. Theorem (1) proved, every assumption named and cited to a `main.tex` line.
2. `assumption_bundle_is_jointly_inhabited` at n = 2048 — otherwise (1) is vacuous.
3. Theorem (2) proved and the n = 2048 resource delta reproduced through the validated cost model.
4. The Type A / B / C classification stated as theorems.
5. Root build green on all three grep signatures; three guards exit 0; gate parity exact.
