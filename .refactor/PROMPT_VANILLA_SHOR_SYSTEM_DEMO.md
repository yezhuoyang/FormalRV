# NEXT SESSION — Vanilla Shor, end to end, with verified system bounds

**Goal.** One artifact (`50_Shor.prog`) compiled through QParam → PPM → QEC → Sys against
**two** code architectures, with *verified* upper/lower bounds on system running time and qubit
count, at the **papers' own parameters**.

* surface code at **Gidney–Ekerå 2021**'s distance
* the **three-LP-code architecture of Qian Xu's paper** (`CainXu2026` in this tree)
* T states costed by **cultivation** as the approximation
* the LP architecture uses **parallel PPM**

---

## 0. READ THESE FIRST — most of what you need already exists

Do **not** rebuild these. The single biggest risk to this session is re-deriving assets that are
already proved.

| what | where | state |
|---|---|---|
| Vanilla Shor on LP15 | `Audit/CainXu2026/VanillaShorLP15Corrected.lean` | 241 lines, 19 thms |
| LP3/LP15 admission | `Audit/CainXu2026/ShorLP315Admission.lean` | — |
| **parallel PPM** | `QEC/Codes/LiftedProduct/LPParallelPPM.lean` | 247 lines; `ParallelLayer.compiles` :141 |
| LP surgery cost model | `QEC/Codes/LiftedProduct/LPSurgeryCostModel.lean` | the "three LP" model |
| LP code registry | `QParamQEC/CodeRegistry.lean` | `LP16 LP20 LP24 LPProc LPTiny` |
| **cultivation** factories | `PPM/QECBridge/FactoryHierarchy.lean` | throughput/latency defs |
| system zones, τ_S | `Audit/CainXu2026/SystemZones.lean` | 23 thms; `lpGadgetTauS = 4` (`decide`) |
| per-paper headline register | `Audit/HEADLINES.lean` | **read before claiming anything** |

`SystemZones.lean` already proves footprint (`39`), total measurements (`80`) and
`perPPM_time_from_verified_gadget`. That is the shape a *verified* time bound takes here.

---

## 1. STATE OF THE PIPELINE (verified this session)

The OCaml compiler runs Vanilla Shor **end to end today**:

```
$ ./compiler/_build/default/bin/main.exe qec FormalRV/Examples/Shor/50_Shor.qppm
R1  merges 580 · extracts 580 · decodes 1161 · magic 175 · frames 1130 · log_meas 581
R2  gate1q 1168 · gate2q 5726 · measures 3499 · routes 1176 · magic 175 · nodes 44137
```

Build it with `. compiler/ocamlenv.sh && cd compiler && dune build` — **opam is not on PATH
without that script**, and the failure reads as a missing dependency rather than a missing path.

### What I changed in the compiler (additive, three edits)

1. **`.qppm` files may now declare their own witness point**, mirroring `code`:
   `qppm_ast.ml` (`witness_decl` field), `qppm_parse.ml` (the `witness k=v, …` clause),
   `bin/main.ml` (`run_one` prefers a declared witness; declared entries *shadow* the default).
2. `50_Shor.qppm` now declares `witness m=4, bits=3, N=3, a=2, ainv=2, rec=19`.
3. `ssa_check.ml` — `INCONCLUSIVE` is now separate from `VIOLATED`.

### ⚠ Why the witness mattered — do not undo this

The driver's global witness (`main.ml:46`) was **incomplete and illegal for Shor**: no `ainv`,
and at `N=5, bits=3` the block's own `requires` reads `2N ≤ 2^bits` = `10 ≤ 8`, and
`N² < 2^m` = `25 < 4`. Both false. Every SSA/bounds/classical check was therefore either
aborting or grounding at a point the spec **excludes**.

The declared witness is the *smallest* legal setting, each conjunct checked numerically, and is
the same point `RowClose.lean:875` uses for its anti-vacuity theorems — so Lean and OCaml now
ground at the same place.

### ⚠ The source's `code` declaration WINS over the CLI flag (by design)

So a two-code comparison needs **two artifacts**, not one artifact and two flags. I created
`FormalRV/Examples/Shor/50_Shor_LP2.qppm` — byte-identical except the code line, verified by
diff. Passing `-code LP2` (note: **single dash**) against a file declaring `surface` silently
compiles *surface*. `Code.of_name` lowercases, so `LP2` resolves to the registry's `lp2`.

**Status when I handed off:** the rebuild after these edits had not finished, so the two-code
numbers are **not yet observed**. First job: build, run both, record both vectors.

---

## 2. THE HONEST COVERAGE NUMBER — read before promising "verification"

Surveyed this session over all 26 specs in `50_Shor.prog` (26 × 4 = 104 cells):

| column | proved |
|---|---|
| `assumes` + `ensures` (`specTriple`) | **26 / 26** |
| `requires` (decoded from the parse) | **1 / 26** (only `shor`) |
| `outcomes` (2 blocks carry a real claim) | 1 / 2 — `shor` modulo one hypothesis; `measurePhase` has **no theorem** |
| `resource` | **0 / 26** — no `specCostOK` theorem in the tree names any of these blocks |

**That last row is the crux of this session's goal.** The compiler emits resource vectors; Lean
proves nothing about them for this lane. A demo that shows the numbers and calls it "resource
verification" is exactly the failure the tutorial warns about. Keep two claims distinct:

* **compiles and counts** — true today;
* **verified** — requires the `specCostOK` side, which does not exist for Vanilla Shor.

Note `specCostOK` compares the five `Cost` keys by **equality**, and `depth`/`width`/`ops`/
`qubits` fall through to `| _ => True` — i.e. **unconstrained**. A "verified qubit count" must
therefore *not* be claimed via `specCostOK` as it stands.

### The artifact's resource line was repriced this session

`50_Shor.prog`'s `spec shor` priced the modexp stage **uncontrolled** while the program runs it
under `ctrl j`. Under one control `X ↦ cliff 1`, but `CX ↦ toff 1 + t 7` and
`CCX ↦ toff 6 + t 42 + cliff 18 + rot 36`. The aggregate `clifford` column cannot be repriced —
X and CX are indistinguishable at zero controls — so X/CX-splitting `define`s were added
(`cAddX`/`cAddCX`/`mcX`/`mcCX`/`mipX`/`mipCX`/`mmX`/`mmCX`), invariants checked on **2876**
parameter tuples. `iqftRot`/`iqftT` were corrected to price what `Circ.cost?` charges, following
the ruling already applied to GE2021 and CainXu (`80_CainXu2026.prog:255-264`).

---

## 3. WHAT TO DO

### 3.1 Get the two-code numbers (start here — small, unblocks everything)
Build, run `50_Shor.qppm` and `50_Shor_LP2.qppm`, record both R1/R2 vectors, and confirm the
walks now complete (the checks should stop reporting `WALK ABORTED`). If a walk still aborts,
the missing binder is named in the message — add it to the artifact's `witness`, not to the
global default.

### 3.2 Pin the parameters to the papers
* **surface distance** — take Gidney–Ekerå 2021's own `d`; the GE2021 lane is under
  `Audit/GidneyEkera2021/` and its headline capstones are gated in `Audit/HEADLINES.lean`.
  Put it in the artifact as `code surface d=<theirs>`, so the source declares it.
* **three LP codes** — `CodeRegistry.lean` holds `LP16 LP20 LP24 LPProc LPTiny`. Determine which
  three are Qian Xu's architecture (`ShorLP315Admission.lean`, `VanillaShorLP15Corrected.lean`)
  and register them as declarable code names if the compiler's `code.ml` registry lacks them —
  it currently holds only `surface`, `steane`, `lp2`.

### 3.3 Parallel PPM for the LP architecture
`LPParallelPPM.lean:141` (`ParallelLayer.compiles`) is the existing entry point, with
`pairwiseDisjoint` as the admissibility condition. The compiler's R1 emits sequential merges;
the parallel layer is what turns a merge *count* into a *depth*. This is the hinge for any time
bound — a count alone cannot give one.

### 3.4 T states by cultivation
`FactoryHierarchy.lean` has `throughput_per_ms_x1000`, `total_latency_for_n_outputs`,
`max_outputs_in_window`. R1 reports `magic: 175` for Shor. The bound is
`total_latency_for_n_outputs` at the cultivation spec, and it composes with 3.3 — factories and
compute overlap, so a *sum* is an upper bound and the *max* is the lower.

### 3.5 The bounds themselves — state them as an interval, both sides proved
`SystemZones.perPPM_time_from_verified_gadget` is the model: time per PPM derived from a gadget
whose footprint and measurement count are `decide`-proved. Aim for

```
lower ≤ runtime(50_Shor, code, params) ≤ upper
qubits(50_Shor, code, params) = data + ancilla + factory      -- each summand proved
```

**A one-sided bound is not what was asked for.** If only one side is reachable, say which and why.

---

## 4. TRAPS THAT COST REAL TIME THIS SESSION

* **`touch` does not invalidate a `.olean`** — lake hashes content. Delete the olean. A build that
  "passes" after `touch` may have re-checked nothing. I reported a `.prog` edit as verified on
  exactly this mistake.
* **An LSP timeout is not a pass.** It shipped a broken lemma here.
* **`'X' does not depend on any axioms`** next to a parse error means the declaration is a
  **stub**, not that it is exceptionally clean.
* **`#verify_clean` cannot see vacuity.** A gated Gidney-2025 headline was axiom-clean and
  vacuous — four hypotheses jointly unsatisfiable.
* **Another session shares this tree** (~36 lean/lake processes seen). A build failing in a file
  you never touched is probably an artifact race — check *which* file failed first.
* **Build the module you touched, not the aggregator.** `lake build FormalRV.Audit.Vanilla` takes
  many minutes; the single module takes a fraction.
* A bad name anywhere in an `open` list kills the whole line.

---

## 5. ALSO LANDED THIS SESSION (context, not tasks)

* **`outcomes` chain for Vanilla Shor** — `OutcomesOrbit.lean` (39 thms), `OutcomesClose.lean`,
  the decode chain in `RequiresDecode.lean` (36 thms), `mpLoop_is_recLoop` in `RowClose.lean`
  (the pin that file had cited since it was written and which did not exist).
  `vanillaShor_outcomes_closed` proves `specOutcomesOf shShorReq` modulo **one** circuit fact:
  gluing `nparH_then_loop → qftInv_on_the_loop_output → mpLoop_is_recLoop` through
  `shProgC_elab_split`. All three ingredients are theorems; the composition is not written.
* **`shor_bound_of_peak`** (`RelaxedQPE_MMI.lean`) — the Shor totient assembly, restated over an
  abstract per-outcome probability; `Shor_correct_var_relaxed` is now a one-line instance.
  **Use this rather than re-deriving the totient argument for a new lane.**
* **Gidney 2025 mask repair** — `Shor/CFS/MaskedWindowWrap.lean`, 23 `#verify_clean` gates, plus
  certificates showing the *shipped* repair is a no-op at the physical scale and that freeing the
  ambient `D` alone leaves an empty theorem rather than a fixed one.
* **(G2-1) is PROVED** — `Com.control?` adequacy, `ControlMatrixLift.lean:300`. Comments calling
  it open are stale; I corrected one such comment I had written myself.
* **Tutorial** — `Audit/Vanilla/TUTORIAL.md`. Read §0 and §5 before writing proofs.

---

## 6. NOTHING IS COMMITTED

All of the above is working-tree only, and the tree also carries other sessions' uncommitted
work. Check `git status` and `git log -3` before assuming a change is yours.
