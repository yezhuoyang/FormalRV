# PROMPT — Study: is the "system call + virtual qubit" model for surface-code lattice surgery sound?

*(Copy everything below the line to start the fresh agent.)*

---

You are conducting a **research study**, and producing a **compiled LaTeX report**, on one question:

> Is the *system-call + virtual-qubit* abstraction a sound and scalable way to model surface-code
> lattice surgery — and if so, under what parameter regime, and with what bounded error?

The repository is `c:\Users\yezhu\Documents\FormalRV`, branch `refactor/vanilla-shor-program-layer`.
It is a Lean 4 formalisation of Shor's algorithm with a substantial QEC/lattice-surgery layer.

## Your stance is NEUTRAL

**Do not set out to vindicate the design.** A report concluding "this abstraction is unsound above
parameter regime X" or "the under-count is unbounded for programs of shape Y" is exactly as valuable
as a positive result, and more valuable than a positive result that is wrong. The prior work in this
repo has a documented history of overclaiming that was caught by audit rather than by the author;
your job is to be the audit. Criticism is welcomed and expected.

If you find the abstraction is fine, say so and prove it. If you find it leaks, quantify the leak.

---

## §0. THE MODEL UNDER STUDY

A compiler in `FormalRV/QEC/Parametric/` (21 modules, ~285 `#verify_clean` gates) lowers a
Pauli-based-measurement (PPM) program to lattice surgery **without ever choosing a qubit layout**:

```
PPMProg --compileFlat--> List LSPhase --toPhys--> PhysProgS (emitted prep/cx/meas)
   LSPhase := request h | merge axis patches | condMerge … | extract d | split | release h
            | frame op | condFrameP parity op
```

* Qubits are **virtual**; there is no grid, no placement, no routing geometry.
* `request` / `release` are **system calls**: the OS is assumed to supply routing channels and
  ancilla patches, conflict-free.
* Correctness is checked by a **protocol verifier** (`LasProtocol.lasWellFormed`) — a state machine
  that rejects: a `merge` with no outstanding `request` (forgot the syscall), a dangling seam, a
  leaked grant, `extract` outside a seam, `extract 0`, and overlapping seams.
* Cost comes from contracts: `RoutingSpec.ancillaPerMerge : patches → d → Nat` and
  `PhysSpec.{checksPerRound, cxPerCheck}`.

The **claim to be tested**: this is sound "up to approximation" — i.e. there exists a concrete OS
(real routing, real layout, real gates) realising every accepted program, and the reported resource
is a controlled approximation of that hardware program's true cost.

---

## §1. START HERE — re-verify these before planning (do not skip)

Run these and **report the results before writing anything**. Each has an EXPECT line; if an answer
differs, say so, because the study's baseline changes.

```bash
cd c:/Users/yezhu/Documents/FormalRV

# (1) Does the tree build green, and how many gates are there?
export LEAN_NUM_THREADS=2 && lake build 2>&1 | tail -3
grep -h '^#verify_clean' FormalRV/QEC/Parametric/*.lean FormalRV/System/Compose/*.lean | wc -l
#   EXPECT: "Build completed successfully"; ~285 gates.

# (2) THE τ_s DISCREPANCY — the single most important known defect.
grep -n "tau_s_sufficient" -A 3 FormalRV/QEC/LatticeSurgery/LDPCSurgery.lean
grep -n "mergeGadget_rounds" -A 3 FormalRV/QEC/LogicalLayout/MagicMerge.lean
#   EXPECT: the verifier requires 3·tau_s ≥ 2d (so tau = ceil(2d/3)), but `mergeGadget` sets
#   tau_s := d.  The compiler therefore charges d rounds where the VERIFIED corpus uses ceil(2d/3)
#   — a 1.5x over-count in every runtime figure.  CONFIRM THIS.

# (3) The verified gadget corpus — column ① of your table.
grep -rn "_verifies\b" --include=*.lean FormalRV/QEC/LatticeSurgery/SurgeryDemo*.lean

# (4) The rigorous verifier and its four conjuncts.
grep -n "def verify_surgery_gadget" -A 8 FormalRV/QEC/LatticeSurgery/LDPCSurgery.lean
#   EXPECT: dimensions_consistent && tau_s_sufficient && merged_is_qldpc && targets_logical_correctly
#   NOTE: there is NO css_condition conjunct.  See §3 trap 2.

# (5) The correlation-surface verifier.
grep -n "def LaSCorrectFull" -A 4 FormalRV/QEC/LatticeSurgery/LaSre.lean
#   EXPECT: L.valid && L.funcOK S nStab && portsOK S ports paulis nStab, with S a SUPPLIED witness.
```

---

## §2. WHAT YOU MUST PRODUCE

### A. A compiled LaTeX report

Serious research-report style, **compiled to PDF**, clear and human-readable. Structure:

1. **Abstract + a conclusion a reader can act on.** State the verdict in the first paragraph.
2. **The model**, stated precisely (syscall boundary, what is assumed, what is verified).
3. **Numerical study** (§2B) — tables, and plots if they help.
4. **Theoretical analysis** (§2C) — with the Lean theorem names inline next to each claim.
5. **Where the model breaks**, quantified.
6. **Conclusion**: the parameter regime (if any) in which the abstraction is sound, and the residual
   error bound.

**The numbers and the theorems must MATCH.** A table entry that no theorem covers, or a theorem
whose bound the table violates, is the central failure mode of this report — call it out yourself if
you cannot reconcile them.

### B. Numerical study — MUCH broader than what exists

A table with, for each gadget, **two columns**:

| ① rigorous | ② syscall model |
|---|---|
| fully compiled, concrete grid placement, **passes `verify_surgery_gadget = true`** (evaluate it, don't quote it) | the syscall model's prediction, **with the routing-bandwidth parameter stated** |

Report at minimum: physical qubits, CNOTs/round, measurements/round, `tau_s`, total measurements,
and the **ratio ②/①** per quantity.

**Coverage required** — go well beyond the six gadgets already measured:

* single-patch `M_X`, `M_Z` on `surface3`, `steane`, `bb` (biv.-bicycle), and `surfaceHGP d` for
  d = 3, 5, 7;
* 2-patch `XX`/`ZZ` merges; 3-patch `XXX`/`ZZZ`; if available, 4-patch (`mZ4`);
* the full lattice-surgery **CNOT** (`surface3_cnot`), the **CCX injection**
  (`surface3_ccx_injection`);
* **arithmetic gadgets** — this is where the owner most wants data: Cuccaro adder at input widths
  3,4,5(,6,7 if feasible), the `MAJ`/`UMA` blocks, controlled modular add, and any modular-multiply
  gadget you can reach. Look under `FormalRV/Arithmetic/` and `FormalRV/Shor/ProgramAdapters/`.
* Vary `d` — at least d = 3, 5, 7 — since several suspected errors are d-dependent.

Already measured (reproduce and extend; these are correct as of this writing):

| gadget | ① physQ / cx-per-round / meas-per-round / τ | ② physQ / cx / meas / rounds (routing = k·d) |
|---|---|---|
| `surface3_x_surgery` | 28 / 45 / 14 / 2 | 35 / 36 / 9 / 3 |
| `steane_x_surgery` | 16 / 29 / 8 / 2 | — |
| `surface3_xx_merge` | 53 / 88 / 26 / 2 | 70 / 68 / 17 / 3 |
| `surface3_xxx_merge` | 78 / 131 / 38 / 2 | 105 / 100 / 25 / 3 |

**Known bias pattern to test at scale:** qubits **over**-counted ~1.25–1.35×; CNOTs and
measurements **under**-counted ~0.65–0.80×; rounds **over**-counted exactly 1.5× (the τ_s defect).
The bias is **mixed**, so "lower bound" is false — verify or refute this on your larger sample.

⚠ **Apples-to-oranges trap.** The demo gadgets use `surfaceHGP d` (unrotated, `d²+(d−1)²` data
qubits — 13 at d=3). The model's `PhysSpec` assumes the **rotated** code (`d²` data, `d²−1` checks).
Comparing them directly is invalid. Either calibrate per code family or restrict to one; say which.

### C. Theoretical analysis, **with Lean proofs**

Every mathematical claim in the report must be backed by a Lean theorem you write, gated with
`#verify_clean`. Target theorems (adapt as the evidence dictates — these are shapes, not gospel):

* **T1 — BOUNDED ERROR.** For a program with `m` merges of arity ≤ `K` at distance `d`, the model's
  reported cost and the true cost differ by at most an explicit factor:
  `reported ≤ α(K,d) · actual` and `actual ≤ β(K,d) · reported`, with α, β given in closed form.
  *This is the headline theorem.* If no such bound exists, prove that instead — exhibit a family
  where the ratio is unbounded.
* **T2 — REALISABILITY.** There exists a system-call parameter regime in which a concrete, detailed
  lattice surgery exists and **passes `verify_surgery_gadget`** — i.e. the model is not describing
  an impossible machine. Concretely: exhibit `RoutingSpec` values and a `SurgeryGadget` with
  `verify_surgery_gadget g = true` whose resources match what the model predicts under those values.
* **T3 — CALIBRATION.** With `PhysSpec.checksPerRound`, `cxPerCheck` and `RoutingSpec.roundsPerMerge`
  set to specified values, the model reproduces the verified corpus **exactly** on a named set of
  gadgets. (This is what would retire the mixed-bias problem.)
* **T4 — MONOTONICITY / SCALING.** The model's cost is monotone in `d`, in arity, and in program
  length, and grows at the same asymptotic rate as the true cost.
* **T5 — THE NEGATIVE RESULT** (expect to need one). Identify at least one property the syscall
  model **cannot** capture, and prove it — e.g. distance-blindness: exhibit two programs the model
  prices identically whose true costs differ by an unbounded factor.

Four attacks are **already proved** in `FormalRV/QEC/Parametric/Adversarial.lean`; extend, don't
redo:
1. `RoutingRealizable` is satisfied by an OS granting **1 qubit for any merge** (contract too weak);
2. cost is **distance-blind** — merges on `[0,1]` and `[0,10⁶]` priced identically;
3. the protocol verifier accepts `merge z []` (a merge over **no patches**);
4. a request for 10⁹ routing channels is accepted (no device bound).

---

## §3. TRAPS — each of these has already caught someone here

1. **`#verify_clean` cannot tell you a theorem is about its subject.** It checks axioms only. An
   argument-ignoring proof passes it. Pair every claim with a *separating obligation* — a case where
   the theorem would be false if the subject were replaced.
2. **`verify_surgery_gadget` has no `css_condition` conjunct**, and its
   `targets_logical_correctly` clause is **true by construction of `canonicalXSurgery` for ANY
   vector, including all-zeros**. So it cannot distinguish a genuine logical operator from garbage,
   and cannot detect a merge whose stabilizers anticommute. Genuineness needs `isXLogical` /
   `isZLogical` (`RotatedLogical.lean:48-56`) carried separately.
3. **`LaSCorrectFull`'s discriminating power is weaker than it looks.** The identically-false `Surf`
   satisfies `funcOK` for every diagram; `portsOK` does not take the diagram, so nothing checks that
   ports sit on real boundary cubes. The real negative controls are `delPipe_globally_wrong` and
   `local_does_not_imply_global` (`Gidney21/ScheduleFlowSoundness.lean:105-119`) — **not**
   `verifier_rejects_some_flow` (`LaSre.lean:258`), which is a 3-bit parity fact with zero consumers.
4. **`canonicalXSurgery` sets `ancilla_n := 1`.** Every seam in the repo is ONE qubit; `d` enters
   only as `tau_s`. No d-proportional geometric seam exists anywhere. Any claim about seam
   fault-tolerance must say this.
5. **`exactShorPPMFrame` is `noncomputable`** and its lowering overflows the interpreter even at the
   smallest parameters. No reflection tactic can touch it — theorems only.
6. **`List.sum` is `foldr`** and blows the interpreter stack on long lists. Use `List.foldl`.
7. **Loop-tally unsoundness.** `progMerges` prices a loop as `trips × (body at loop-var = 0)`, which
   over-counts when an inner loop's bound depends on the outer index. Proved at
   `LoopSound.loop_tally_unsound_on_triangular` (2× at k=3). Shor's IQFT ladder has exactly that
   shape. Do not use `progMerges` on triangular nests without correcting it.

**Defect register** (each shipped here and was caught by audit, not by its author): look-alike object;
frame mismatch; renamed-not-discharged; guard restates its input; decoration conjunct; vacuous side
condition.

---

## §4. HOUSE RULES (non-negotiable)

* No `sorry`, `axiom`, `native_decide`, or `admit` in anything you write.
* No `by decide` in a theorem that binds a parameter (it pins the theorem to one instance and is
  kernel-expensive). Concrete closed instances are fine.
* `#verify_clean` on every theorem you write, ACCEPTing with axioms exactly
  `[propext, Quot.sound, Classical.choice]`.
* `export LEAN_NUM_THREADS=2`; **never run two `lake build`s concurrently** — this repo OOMs at
  ~11 GB/file.
* Do not edit `FormalRV/Descent/`.
* Run `python scripts/check_layering.py` before reporting; it must exit 0. `FormalRV/QEC/` may not
  import `FormalRV.Shor.*` or `FormalRV.Audit.*`; nothing under `QEC/` may import `FormalRV.System`.
* Leave the tree building green. If you cannot finish a proof, delete it and say so in the report
  rather than leaving it red or `sorry`-d.

---

## §5. REPORTING CONTRACT

* An instantiated or renamed hypothesis is **not** discharged.
* A partial result reported accurately is worth more than an overclaim.
* Numbers from `#eval` are **interpreter output**, not proofs — label them as corroboration and say
  so in the report. Numbers from gated theorems are proofs; distinguish the two explicitly in every
  table.
* State plainly what you could not close and why.
* If the study's conclusion is that the abstraction does not work, **say that clearly in the
  abstract**. Every overclaim in this project has been caught; reporting it yourself is cheaper.

Deliverables: the compiled PDF, its `.tex` source, the Lean module(s) with your theorems, and a
one-paragraph summary of the verdict.
