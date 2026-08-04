# PROMPT — Study: end-to-end compilation to LP qLDPC codes on neutral atoms (Cain–Xu 2026)

*(Copy everything below the line to start the fresh agent.)*

---

You are conducting a **research study** and producing a **compiled LaTeX report** on:

> Can a parametric PPM program be compiled end-to-end onto a **lifted-product (LP) qLDPC** memory
> with **parallel PPM** execution on **neutral-atom** hardware, with the QEC layer modelled
> accurately enough to *verify* — not merely count — up to explicitly named system calls?

Repository: `c:\Users\yezhu\Documents\FormalRV`, branch `refactor/vanilla-shor-program-layer`.
Target paper: **Cain–Xu et al. 2026, arXiv:2603.28627** — RSA-2048 in ~10,000 physical qubits in
~1 week. Assume for this study that the algorithm is **vanilla Shor** (the repo's
`exactShorPPMFrame`), not the paper's selected Gidney circuit; the interest is the QEC stack below
PPM, not the arithmetic above it.

## Your stance is NEUTRAL

Do **not** set out to show this works. A report concluding "the LP surgery abstraction leaks in
regime X" or "the parallel-PPM protocol cannot be verified without assumption Y" is exactly as
valuable as a positive result — and far more valuable than a positive result that is wrong. This
project has a documented history of overclaims caught by audit rather than by the author. Be the
audit. Criticism is expected.

---

## §0. READ FIRST — the paper, then the repo's audit of it

1. **Read the paper** (arXiv:2603.28627). You need everything **below the PPM layer**: the LP code
   construction, the surgery/measurement protocol, the four-PPM subcircuit protocol, the zone
   architecture, and the neutral-atom hardware model.
2. **Then read `FormalRV/Audit/CainXu2026/README.md` in full.** It is a careful, layered audit that
   already records what matches the paper and what does not. It is the single best orientation
   document and it names the open problems.

### Settings the audit records (verify these against the paper yourself)

| item | value |
|---|---|
| LP memory | `lp_20^{3,7} = [[4350, 1224, 20]]` (k DERIVED from parity matrices) |
| secondary code | `bb18 = [[248, 10, 18]]` |
| per-Toffoli `τ_s` | adder **25**, ctl-adder **15**, lookup **71** |
| operation-zone ancilla | `N_𝒜 = 894` |
| factory | ≈ **2565** qubits |
| hardware | physical error **1e-3**, cycle **1 µs** (neutral-atom baseline) |

### The audit's layer stack — mirror it

`Hardware · SystemZones · L1_Algorithm · L2_Arithmetic · L3_PPM · L4_Code · Verifier · Codegen`,
all in `FormalRV/Audit/CainXu2026/`.

---

## §1. ★ WHY THIS MAY BE EASIER THAN THE SURFACE-CODE CASE — test this claim

A companion study (`HANDOFF_SYSCALL_STUDY_PROMPT.md`) examines the same syscall/virtual-qubit
abstraction for **surface code + lattice surgery**, where it is under strain: routing is 2D-local,
so a "virtual qubit with no layout" hides a real geometric cost, and the model is provably
distance-blind (`FormalRV/QEC/Parametric/Adversarial.lean`).

**Neutral atoms may change that.** Atoms are physically *moved*, so connectivity is not fixed
nearest-neighbour, and a zoned architecture (memory / operation / factory zones) is closer to a
machine with a genuine scheduler than to a fixed grid. **A central theoretical question of this
report:** is the syscall abstraction *more* justified here — and if so, can you state the property
of the hardware that licenses it, and prove the corresponding bound is tighter than in the
surface-code case?

Do not assume the answer. Atom movement has its own costs (move time, heating, atom loss) that a
"free routing" syscall would hide. Quantify.

---

## §2. WHAT ALREADY EXISTS — reuse, do not rebuild

* **`FormalRV/QEC/Codes/LiftedProduct/`** — `LPFamily`, `LPChain`, `LP16Indexing`,
  `LP16BasisImport`, `LPTinyBasisFullCert`, `LPTinyBasisImport`. Read all of them; establish what is
  proved at general parameters versus at fixed instances.
* **`FormalRV/QEC/LatticeSurgery/LDPCSurgery.lean`** — the `SurgeryGadget` IR and
  `verify_surgery_gadget` are **already generic over arbitrary CSS codes**, not surface-specific.
  This is the single biggest asset: qLDPC surgery is in scope of the existing verifier.
* **`bb_x_surgery`** — a verified surgery on a `[[18,2,6]]` bivariate-bicycle code
  (`SurgeryDemoSteane.lean` / the LatticeSurgery README table). A worked qLDPC example.
* **`FormalRV/Audit/CainXu2026/L4_Code.lean`** — a structurally-verified LP-code surgery gadget
  already exists (✅ in the audit ledger), with `k = 10 / 1224` derived from the matrices by
  `native_decide`.
* **`FormalRV/QEC/Parametric/`** (~21 modules, ~285 gates) — the PPM→surgery compiler, protocol
  verifier (`LasProtocol`), resource layers, and the adversarial study. Its `RoutingSpec` /
  `PhysSpec` / `TFactorySpec` contracts and `HelperReq` syscall are directly reusable; its
  `PhysSpec` is surface-specific and will need an LP instantiation.
* **`FormalRV/System/`** — zone architecture, `SysCall` streams, `PPMScheduleCert`, decoder
  reaction-time budgets, `MachineParams`.

---

## §3. THE NAMED GAPS — these are your research targets

The audit README lists these as **unsolved**. Do not re-derive them as discoveries; attack them.

1. **The parallel-PPM protocol is unconnected.** No semantic equivalence links the repo's PPM
   compiler output to Cain–Xu's **four-PPM subcircuit protocol**, nor to the `halpha`/`hlog` lists
   the LP preservation theorems consume. *This is the owner's "parallel PPM construction" and it is
   the study's most important target.*
2. **Factory-sharing / multi-block packing** — claimed in the paper, not constructed. Worth ~4,961
   qubits of the headline.
3. **The ~1000× time gap** is the parallelisation trick; only the naive sequential schedule is
   proven.
4. **The LP distance `d` is an INPUT**, not derived from the lifted-product formula.
5. **RSA-scale LP/GB parity matrices are externally sourced**; `k` at 1620/4350 columns uses the
   homological formula (beyond brute-rank reach).
6. **Magic-state distillation** correctness/yield assumed (supply ≥ demand checked, distillation not).
7. **The decoder algorithm is unspecified** — only its reaction-time budget is checked.

---

## §4. WHAT YOU MUST PRODUCE

### A. Compiled LaTeX report (PDF + `.tex`)

Serious research-report style, human-readable, verdict in the abstract. Structure: the model; the
LP/neutral-atom setting; numerical study; theoretical analysis with Lean theorem names inline; where
the model breaks, quantified; conclusion naming the parameter regime in which it is sound.

**The numbers and the theorems must MATCH.** A table entry no theorem covers, or a theorem whose
bound a table violates, is the central failure mode — flag it yourself if you cannot reconcile them.

### B. Numerical study — small scale FIRST, then scale up

Start small and verifiable, exactly as the owner requires. For each code/gadget, two columns:

| ① rigorous | ② syscall model |
|---|---|
| fully compiled, **`verify_surgery_gadget = true` evaluated, not quoted** | model prediction, with every contract parameter stated |

Report physical qubits, CNOTs/round, measurements/round, `τ_s`, total measurements, and **ratio ②/①**.

Coverage, in order:
1. **Tiny LP instances** — `LPTinyBasisFullCert`, `LP16*`. Establish the baseline where everything
   is checkable.
2. **`bb18 = [[248,10,18]]`** and the verified `bb_x_surgery`.
3. **Single-logical `M_X`/`M_Z`**, then joint 2-, 3-, 4-patch measurements on LP blocks.
4. **`lp_20^{3,7} = [[4350,1224,20]]`** — the paper's memory. Expect this to strain evaluation; say
   so if it does.
5. **Parallel PPM**: measure the resource of `n` simultaneous PPMs versus `n` sequential ones. This
   is where the paper's 1000× lives, and where the model is most likely to be wrong.
6. **Arithmetic gadgets** through the stack (Cuccaro adder widths 3–7, ctl-adder, lookup) — the
   paper's `τ_s` values (25 / 15 / 71) are per-Toffoli and should be *checked*, not assumed.

⚠ **Compare like with like.** A recurring error in the surface-code study was tabulating a model
tuned for the rotated surface code against demos built on the unrotated HGP code. LP codes have
their own `n`, check count and check weight — instantiate `PhysSpec` per code family and say which.

### C. Theoretical analysis with **Lean proofs**

Every mathematical claim in the report needs a Lean theorem you write, `#verify_clean`-gated.
Target shapes (adapt as evidence dictates):

* **T1 — BOUNDED ERROR.** For a program with `m` PPMs of arity ≤ `K` on an LP code with parameters
  `[[n,k,d]]`, reported and true cost differ by an explicit factor:
  `reported ≤ α · actual` and `actual ≤ β · reported`, α, β in closed form. *Headline theorem.* If no
  such bound exists, prove that — exhibit a family whose ratio is unbounded.
* **T2 — REALISABILITY.** There exists a syscall parameter regime in which a concrete LP surgery
  gadget exists and **passes `verify_surgery_gadget`**, with resources matching the model's
  prediction under those parameters. This is what makes the modelling honest rather than fictional.
* **T3 — PARALLEL-PPM SOUNDNESS.** Under stated non-interference conditions, `n` PPMs executed in
  parallel measure the same operators as the sequential schedule, and cost `n` times the qubits but
  *one* time-slot. **State the non-interference condition precisely** — commuting supports?
  disjoint blocks? — and exhibit a violating pair as a negative control.
* **T4 — LP SURGERY CORRECTNESS.** The emitted merge measures the intended logical operator of the
  LP code: the target lies in the GF(2) row span of the merged X-checks (`targets_logical_correctly`)
  **and** is a genuine logical (commutes with all checks, outside the rowspace). See §5 trap 2 —
  the first conjunct alone is worthless.
* **T5 — THE NEGATIVE RESULT** (expect to need one). A property the syscall model cannot capture on
  neutral atoms — e.g. atom-movement time, or the cost of a non-local check — proved by exhibiting
  two programs the model prices identically whose true costs differ unboundedly.

---

## §5. TRAPS — each has already caught someone in this repo

1. **`#verify_clean` cannot tell you a theorem is about its subject.** It checks axioms only.
   Argument-ignoring proofs pass it. Pair every claim with a separating obligation.
2. **`verify_surgery_gadget` is weaker than it looks.** It is
   `dimensions_consistent && tau_s_sufficient && merged_is_qldpc && targets_logical_correctly` —
   **no `css_condition`**, and `targets_logical_correctly` is *true by construction of
   `canonicalXSurgery` for ANY vector, including all-zeros*. It cannot tell a genuine logical from
   garbage, nor detect anticommuting stabilizers. Carry `isXLogical`/`isZLogical`-style genuineness
   separately.
3. **A CSS-axis error is invisible to it.** Feeding a Z-logical to an X-surgery builder produces
   anticommuting stabilizers and passes the verifier. Fixed for surface code in
   `FormalRV/QEC/Parametric/CssAxis.lean` by orienting to the CSS dual; the same trap exists for LP
   codes and the fix must be re-derived per code.
4. **`canonicalXSurgery` sets `ancilla_n := 1`.** Every seam in the repo is one qubit. For qLDPC
   surgery the ancilla system is genuinely larger and code-dependent — check whether `L4_Code.lean`'s
   LP gadget does better, and say so.
5. **`τ_s` vs `d`.** `tau_s_sufficient` requires `3·τ_s ≥ 2d`, so `τ = ⌈2d/3⌉`, but the surface
   compiler charges `τ = d` — a 1.5× over-count. The paper's per-Toffoli `τ_s` values (25/15/71) are
   *not* `d` either. Reconcile explicitly.
6. **`exactShorPPMFrame` is `noncomputable`** and its lowering overflows the interpreter at the
   smallest parameters. Theorems only, never `#eval`.
7. **`List.sum` is `foldr`** and blows the interpreter stack on long lists. Use `List.foldl`.
8. **Loop-tally unsoundness.** `progMerges` prices a loop as `trips × (body at loop-var 0)`, which
   over-counts when an inner bound depends on the outer index (proved:
   `LoopSound.loop_tally_unsound_on_triangular`). Shor's IQFT ladder has that shape.
9. **`native_decide` is pervasive in `QEC/` (~231 uses).** It is banned in what *you* write, and any
   existing theorem you lean on that uses it should be flagged as reflection-dependent in the report.

**Defect register** — each shipped here and was caught by audit, not its author: look-alike object;
frame mismatch; renamed-not-discharged; guard restates its input; decoration conjunct; vacuous side
condition.

---

## §6. HOUSE RULES (non-negotiable)

* No `sorry`, `axiom`, `native_decide`, `admit` in anything you write.
* No `by decide` in a theorem binding a parameter. Concrete closed instances are fine.
* `#verify_clean` on every theorem you write, ACCEPTing with axioms exactly
  `[propext, Quot.sound, Classical.choice]`.
* `export LEAN_NUM_THREADS=2`; **never two `lake build`s at once** — OOMs at ~11 GB/file.
* Do not edit `FormalRV/Descent/`.
* `python scripts/check_layering.py` must exit 0. `QEC/` may not import `FormalRV.Shor.*` or
  `FormalRV.Audit.*`; nothing under `QEC/` may import `FormalRV.System`. Note this means LP work
  belongs in `QEC/`, and paper-specific audit work in `Audit/CainXu2026/`.
* Leave the tree green. If a proof will not close, delete it and say so in the report rather than
  leaving it red or `sorry`-d.

---

## §7. REPORTING CONTRACT

* An instantiated or renamed hypothesis is **not** discharged.
* `#eval` output is **interpreter corroboration, not proof** — label it as such in every table and
  distinguish it from gated theorems.
* A partial result reported accurately beats an overclaim.
* If the conclusion is that the abstraction does not work for LP codes, **say so in the abstract**.
* Report what you reused rather than rebuilt — this repo's signature failure is re-deriving what
  exists.

Deliverables: compiled PDF, `.tex` source, Lean module(s) with your theorems, and a one-paragraph
verdict.
