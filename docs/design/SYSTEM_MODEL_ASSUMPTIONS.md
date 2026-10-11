# System-layer resource model — claims, evidence, and assumptions

**Status (2026-10-11): the virtual machine of this document is retired.** `ftq_vm/backend/`
(`system_params.py`, the engines `parametric.py` and `summary.py`, the differential tests, the
crosschecks and `tests/test_documented_numbers.py`, which pinned the figures of §2) was deleted by
owner decision ([evaluator inventory](../maintenance/EVALUATOR_INVENTORY_2026-10-11.md)): it read a
listing dialect the system language no longer has. Every `ftq_vm/backend/...` path and every
`python -m ftq_vm.backend...` command below is history; nothing in the tree reproduces the figures.
Last state, at commit `929effbe`: 344 unit tests passed; the three 25,000-case differential runs
and `crosscheck_scale`, `crosscheck_shor`, `crosscheck_qec_codes` and `roundtrip` exited 0 (the
GE2021 board reproduction skipped, `Library/` being absent).
The Lean modules named here, the frozen listings `ftq_vm/listings/*.sysprog` and the assumption ids
(A1 …, C2 …, the seams) are unchanged. The evaluator of record for current `.sysprog` listings is the
OCaml VM `ftq_vm/ocaml/resource_vm.ml`.

**Scope.** A parametric, machine-checked resource model for fault-tolerant Shor's algorithm, and a
virtual machine that validates it independently. This document states every claim, what it rests on,
and what would falsify it. It is the first thing to read and the thing to attack.

**What this is not.** It is not a proof that the compiled program computes `a^x mod N`. No published
resource estimate proves that, and this one does not either. See §4.

---

## 1. The artifact

| | |
|---|---|
| source program | `FormalRV/QEC/Kernel/ShorIndexed.lean` — `shorI : QecProgS`, parametric |
| lattice-surgery lowering | `FormalRV/QEC/Kernel/Compile.lean` — `compileK` |
| **scheduler** | `FormalRV/System/Compile.lean` — `sched d react F : QecProgS → SysProg` |
| printed artifact | `ftq_vm/listings/shor_compiled.sysprog`, emitted by `scripts/DumpListings.lean` |
| **the machine** | `ftq_vm/backend/system_params.py` — `SystemParams`, the ONE declaration |
| checker, engine A | `ftq_vm/backend/parametric.py` — expands every event |
| checker, engine B | `ftq_vm/backend/summary.py` — walks the program; RSA scale in ms |

`shor_compiled.sysprog` is **compiled, not transcribed**: `scripts/DumpListings.lean` applies
`sched` to `shorI`, with nothing hand-written in between.

⚠ **BUT THE REPORTED FIGURES COME FROM THE HAND-WRITTEN `shor_full.sysprog`, AND THE TWO DISAGREE.**
Both give 297,700,515,840 syscalls — that is the theorem's quantity and it matches. They differ
elsewhere, and by more than the 5 tiles §2/C2 seam 5 records:

| at RSA-2048, `ge2021-d27-1factory` | `shor_full` (hand-written) | `shor_compiled` |
|---|---|---|
| syscalls | 297,700,515,840 | 297,700,515,840 |
| distinct sites | 10,247 | 10,242 |
| **qubit-cycles** (occupancy integral) | **33,205,656,207,360** | **17,266,629,918,720** |

**1.92×** on the occupancy integral, because `cczOps` names one data wire per block where
`tBlockOpP` names three (seam 5). `qubit_cycles × checks_per_round` is the *total syndrome volume*
the diagnosis reports, so the one-wire-versus-three modelling question moves a headline
classical-side figure by a factor of two. Until that is settled, **the hand-written listing is the
authority for the reported figures and the compiled one is the authority for the compiler theorems**
— stated here because a reviewer is entitled to know which artifact a number came from, and because
the earlier sentence implied the compiled one carried them.

⚠ `F`, the factory count, is load-bearing and was once absent. Without it `sched` emitted a period
derived from the reaction alone, so a compiled schedule drew 8 magic states per 312 cycles from a
bank that makes 2. `strideF d react F = max (stride d react) ⌈135/F⌉` is what makes the compiled
listing priceable against a bank of any size.

## 2. Claims, each with its evidence

### C1. The scheduler draws exactly the magic states the lowering draws

```
sched_matches_compiled (L) (d react F) (dE) :
  ∀ p env, progSyscalls env (sched d react F p) = progMagic env (compileK L dE p)
```

∀ program, ∀ layout, ∀ distance, ∀ parameters. `#verify_clean` (axioms: `propext`).

*Falsified by*: any program where the two walks disagree. Note `stmtDraws (magicCCZ) = 8` is
**pinned** by `stmtDraws_eq` to `progMagic ∘ compileStmt`: the source layer's own figure is 3, and
had we written 3 the theorem would not close. ⚠ Earlier drafts said "derived, not asserted". The 8
*is* a literal in `stmtDraws`; what the theorem does is make writing the wrong one a build failure.
That is the honest characterisation, and it is the one that carries the weight.

### C2. The emitted period dominates the body's span at every trip

```
sched_period_dominates (hok : powOK v (spanE d react F body)) :
    ∀ i ≤ hi, (spanE d react F body).eval (upd env v i)
            ≤ (spanCapCore v hi (spanE d react F body)).eval env
sched_period_is_the_bound : (sched d react F (forRange ..)).periodOf = some ⟨that bound, cycles⟩
```

The second theorem matters: the bound is stated over the expression `sched` actually puts in the
period field, not a reconstruction of it.

⚠ **Five seams — one now closed, four still open.** The chain from this to "no cross-trip
conflict" is an argument at several joints, and only some of them are theorems:

1. **The bound covers a top-level loop, not the shipped program.** `shorI` is a `seq`, and
   `SysProg.periodOf` matches only `.forRange`, so `(sched d react F shorI).periodOf = none` by
   definition. Every loop of `shorI` is *nested*, where `schedIn` emits `spanCapAll` over the whole
   enclosing context rather than `spanCapCore`. That only makes the period larger, and no theorem
   states it. ⚠ "Larger is safe" is true only *for that loop* — see seam 4, where the same gap made
   the `seq` shift unsound until `emitSpan` closed it.
2. **The period and the durations are reconciled by hand across a language boundary.** The period
   comes from the compiler's own duration model (`holdCycles d = d + 2`, `strideF`); the VM's
   ownership check uses `Machine.durations`. They agree numerically at d=27 and nothing checks that
   they agree — `_durations` carries the comment "⚠ THIS MUST MATCH `ShorSchedule.blockCyclesF` IN
   LEAN" precisely because nothing else does.
3. ✅ **CLOSED for a statement body — the conflict result now lands on the compiled object.**
   This was the load-bearing seam: `spanE` had *zero references anywhere*, and
   `body_fits_no_cross_trip_conflict` consumed an abstract `Trace` with **no `SysProg → Trace`
   function in existence**, so the compiler and the conflict theorem lived in different worlds.
   Three theorems join them:

   - `schedStmt_ops_fit_span` — every op a statement emits releases its wires within that
     statement's span. Unconditional, every constructor. `magicCCZ_ops_end_at` pins it tight at
     `7·strideF + holdCycles d` = **974 of the 1080 charged** at d=27/F=1 (the same figure an
     independent Python measurement of the occupancy extent produced).
   - `toTrace` — the compiled program AS a `Trace`, at the compiler's own hold model. The missing
     denotation.
   - `compiled_body_no_cross_trip_conflict` — **no operation of one trip conflicts with any
     operation of the next, on the object `sched` actually emits**, by applying the existing
     `body_fits_no_cross_trip_conflict` to `toTrace`. No side condition.

   And `sched_forRange_stmt_trip_fits` composes it through a loop: every trip's ops finish inside
   the loop's own extent. For a statement body it needs **no hypothesis** — `spanCapAll_lit` shows
   the emitted period *equals* the span, so "the period dominates the body" holds by construction.

   ✅ **The nested `forRange` case is now closed too.** `toTrace`'s loop arm expands trips at the
   ABSOLUTE offset `i · P` — the convention the VM itself uses — and `forRange_trace_fits` proves
   every trip of a compiled loop fits `hi · P`, for any body, any nesting depth and any `lo`,
   given only that the body fits the period at each binding (which is what
   `sched_period_dominates` supplies). `toTrace_shift` carries it through `seq`.

   ⚠ **Fixing the spec first found a defect the proof would otherwise have hidden.** Trip offsets
   are absolute, so a loop over `lo ..< hi` reaches `hi · P` — but `spanE`/`emitSpan` computed
   `(hi − lo) · P`, under-counting by `lo · P`, so a `seq` after such a loop was shifted **into**
   it. Measured on the VM: `for i in 2 ..< 5 every 100cy` has extent 401 against a computed 300.
   Same class as A5, one axis over. Latent in `shorI` (every loop starts at 0) and the regenerated
   listing differs only by `(R − 0)*…` → `R*…`, with every figure unchanged.

   ⚠ **`toTrace_shift` needed a real precondition, not a convenient one.** `shift` pushes its
   offset UNDER a loop binder, so an offset mentioning that variable is captured and the lemma is
   false. `noCapture` states it, reusing the existing `vFree` / `eval_vFree` rather than inventing
   a second notion of freshness.

   **Non-vacuity, checked before the theorems were written**: `toTrace` on the real compiled
   program at R=2,A=1,T=1,N=2 gives 16 occupancies, 7 wires, latest release 2054 — matching the
   Python VM's expansion **occupancy for occupancy**. On a compiled loop it gives 24 occupancies
   with the hypothesis genuinely satisfied.

   ✅ **And the domination link is closed.** `sched_period_dominates` bounds a body as ONE loop
   variable ranges; `schedIn` caps the whole enclosing context, because a period still mentioning an
   enclosing variable is not a constant of the parameters. `spanCapAll_sound` lifts it: the cap over
   a full context dominates the body at every binding, by induction with `spanCapCore_vFree`
   discarding each variable once capped. `spanCapCore_powOK` carries the `pow` side condition
   through — required, not decoration, because `spanCapCore` leaves exponents alone and `pow` is not
   monotone in its exponent over `Nat`.

   **Non-vacuity, as a theorem rather than an assertion**:
   `shor_contexts_satisfy_spanCapAll_hypotheses` proves all three side conditions hold at the two
   contexts `sched` actually builds for `shorI` — the modexp nest `t ⊂ a ⊂ j`, and the IQFT's
   `k ⊂ i` where **the inner bound is the outer variable**. That second one is the case a single
   `spanCapCore` cannot handle and the reason `spanCapAll` exists.

   ⚠ **Seam 2 is closed separately** — see A13.

4. ✅ **CLOSED — the `seq` shift used a span smaller than the period the loop emits.** `spanE`'s
   `forRange` arm caps only the loop's own variable while `schedIn` emits `spanCapAll` over the
   whole enclosing context, which is larger whenever the context is non-empty. So a statement
   following a *nested* loop was shifted by less than that loop's real extent and placed inside it
   — in the IQFT, by a factor `(R+1)/(i+1)`. The reassurance this document used to give was
   backwards: capping enclosing variables is conservatism *for that loop* and an **under-shift for
   its successor**. `emitSpan` now computes the extent the schedule actually emits and `seq` shifts
   by that; `emitSpan_nil` proves the two coincide at the top level, so the shipped listing is
   byte-identical (verified by regenerating and diffing). `shorI` has no `seq` after a nested loop,
   so this was latent — nothing excluded it, which is why it is fixed rather than noted.
5. **The compiled block names ONE data wire; the hand-written one names three.** `cczOps` emits
   `qubits := [q, m]`, so the eight blocks of a `magicCCZ` form three interleaved chains
   (`a,b,c,a,b,c,a,b`) sharing no wire with their neighbours, while `ShorSchedule.tBlockOpP` names
   all three data wires plus the magic site. `check_reaction` therefore relates blocks *three* apart
   in the compiled listing and *adjacent* blocks in the hand-written one, and the compiled artifact
   reports 10,242 distinct sites where the hand-written one reports 10,247. Measured with the bank
   removed as a constraint: spacing the compiled blocks at `holdCycles 27 = 29` **passes**, while
   spacing the hand-written blocks at 29 raises `ReactionViolation`. So `stride`'s reaction term is
   not what forces the compiled listing's 135-cycle spacing — `⌈135/F⌉` is, and at the shipped
   `F = 1` the reaction is invisible entirely (`strideF 27 react 1 = 135` for every `react ≤ 106`;
   the listing reports identically at `resolve_extra = 10` and `0`). Which reading is right is a
   modelling question about the 8T→CCZ lowering that neither layer decides, and it is left open
   rather than silently settled in the direction that suits us.

Closing any of these is a research task, not an edit. `powOK` is likewise discharged for `shorI` by
inspection — none of its loop bounds is a `pow` — not by proof.

### C2b. Every declared parameter can change an answer

```
ftq_vm/backend/tests/test_parameter_sensitivity.py
  for every field of SystemParams: perturb it alone, on 9 probe machines and 4 programs,
  and require a reported figure to move or a fault to appear or disappear.
```

**31 of 31** non-identity fields bind, and all 31 bind at the strong grade — some perturbation of
each makes a *runtime fault* appear or disappear on a real program, not merely a printed number.
`INERT_ALLOWED` holds one entry, `name`, which is an identifier and enters no arithmetic.

⚠ **Five parameters used to fail this and that is why it exists.** `syndrome_bandwidth` and
`decoder_service` were `None` on every *pricing* preset, so `SyndromeOverflow` and `DecoderOverflow`
could not fire on any configuration a reported number came from; `decoder_throughput` had four
references and all four were reporting, while the decoder **count** was not a parameter at all;
`routing_channels` counted `transit` operations and **no shipped listing contains one**;
`factory_success` needed both halves and both were `None` everywhere. Each is now a modelling
decision rather than a declaration — §A13, §A14 and §A15 state which, and what each cost.

*Falsified by*: a field that survives perturbation with every output identical. The test then fails
and must be answered by giving the parameter a model or deleting it — **not** by adding it to
`INERT_ALLOWED`.

⚠ **Sensitivity is not correctness**, and the test says so: a parameter can move a number the wrong
way. `test_the_signs_are_right` pins the directions that exist — more decoder instances never reduce
the service, more factories never lengthen the delivery interval, a larger buffer never introduces an
overflow, a lower success probability never shortens the interval. It does **not** establish that
any of the magnitudes are right.

### C3. The two engines agree

`difftest` generates random loop nests with random affine indices, periods, capacities, failure
rates, `adaptive` and `factory` operands, and requires **exact** agreement on every report field and
on the fault raised.

> Three generator modes, none of which subsumes the others, all **0 MISMATCH**:
> `any` (deep nests, symbolic) · `late` (reaches the tail checks) · `late-symbolic` (both).

⚠ **THE GENERATOR NOW DRAWS A `SystemParams`, NOT A `Machine`.** A `Machine` is a *derived view*, so
a generator that built one directly could put it in a state no declaration can reach — a
`factory_period` inconsistent with `⌈latency/count⌉`, a `decoder_service` inconsistent with
`throughput × instances`, a `qubits_per_logical` inconsistent with `n/k`. Every one of those
inconsistencies is a defect this repo has shipped, and testing the engines on machines the
declaration cannot express proves nothing about the shipped presets.

⚠ **COVERAGE IS UNEVEN AND THE HEADLINE TOTAL HIDES IT.** "52,000 cases, no disagreement" reads as
uniform differential coverage and is not. Two splits matter:

1. **Fault kind.** Union of the shipped runs exercises 14 of 21 kinds. `ReactionViolation` — the
   fault that carried the round-1 unsoundness — gets **7 agreements in 2,000 `any` cases and 0 in
   25,000 `late`**. `AliasedSites` (423), `BoardOverflow` (311), `SyndromeOverflow` (28) and
   `DecoderOverflow` (23) appear only in `any`. `RoundsMismatch`, `ZeroDuration`,
   `ScheduleMismatch` and `UnboundParameter` appear in none, and are held by directed tests alone.
   `difftest` prints the per-kind histogram; read it, not the total.
   ⚠ `RoutingCongestion` used to appear only in `late`, at 48 in 25,000. Under the merge-based
   routing model (A15) it fires **407 in `late`, 133 in `late-symbolic` and 6 in `any`** — the check
   was previously reachable only through the one opcode the generator rarely emitted and no listing
   contains at all.
2. **Symbolic versus constant.** ⚠ `--shapes late` builds every index as a `Lit` — not one `Var`,
   `Add`, `Mul` or `Sub` reaches the engine. So its 7,118 field-by-field agreements, the largest
   single block here, are on **constant-index, single-wire programs**: they never touch
   `linearise`'s affine analysis, `_image`/`_union_size`, `poly.sum_over`, the relational `Domain` or
   the triangular-nest machinery — precisely the arithmetic that must be trusted at RSA-2048.
   `--shapes late-symbolic` closes that: **3,522** field-by-field on genuinely affine programs, 0
   mismatch. The symbolic path's evidence is those plus `any`'s 173 plus ~140 directed bindings —
   **not** the 7,118.

⚠ **That split is the honest headline.** An agreement on a fault is one string; only a field-by-field
match exercises the counting, profiling and occupancy arithmetic — the part that must be trusted at
RSA-2048, where no expander can check it. Quoting the total as arithmetic evidence overstates it by
about 10×. The early checks (`AliasedSites` 423, `ResourceConflict` 358, `BoardOverflow` 296) fire
often and **mask** everything downstream, which is a property of the check order, not of the
generator.

⚠ **ONE generator cannot cover the fault table, because the check ORDER masks the tail.** Faults are
raised alias → conflict → board → distance → syndrome → decoder → reaction → magic → routing, and on
`--shapes any` three quarters of cases fault before halfway. That masking is not cosmetic — it hid a
**real disagreement** (below). `--shapes late` generates programs built to survive the early checks —
wide bands, spread starts, undeclared board — and reaches the tail: 407 `RoutingCongestion`, 369
`MagicNotReady`, 2,377 `FactoryOutOfRange` over 25,000 cases, and 7,118 field-by-field agreements
against 173 in `any`. Both modes are run; neither subsumes the other.

⚠ **A REAL MISMATCH WAS FOUND THIS WAY, AND IT WAS THE FAST ENGINE BEING PERMISSIVE.**
`_supply_group` enumerated *sites*, not events: a loop of period 0 whose body's start does not
mention the loop variable puts every trip at the same instant, so `n` simultaneous magic consumers
were counted as one and the summarizer returned `OK` on a program the expander faults
`MagicNotReady`. That is the one direction the two-engine argument exists to exclude. It now
refuses. ⚠ **"0 MISMATCH over 2000 cases" was never evidence of engine equivalence** — it is
evidence over the shapes that generator reaches, and the honest statement is the one above.
`ftq_vm/backend/tests/test_parametric_faults.py` (55 tests) holds each fault on a concrete program,
on both engines, with negative controls.

`crosscheck_scale` sweeps the checked-in listings, including the compiled one, at 112 bindings plus
9 compiled bindings (4 with `A > N`), where a refusal is a **failure**. `roundtrip` verifies Lean
prints → parser reads → VM runs.

*Falsified by*: one mismatch. Every number below is produced by both engines independently.

### C4. The machine model reproduces GE2021's own cost script

Not their prose, and not constants transcribed from it — `crosscheck_scale` **runs**
`Library/1905.09749/source/anc/estimate_costs.py`, lets its own search choose the parameters
(`eh_rsa(2048, 1e-3)` → d₂=27, d₁=15, 5.05 h) and lays out the board with its own functions:

| | VM | script |
|---|---|---|
| register | 6,534 tiles | 6,534 |
| factory bank | 2,548 | 2,548 |
| factory tiles each | 91 | 91 |
| factory count | 28 | 28 |
| routing / fixup | 3,194 | 3,194 |
| physical per tile | 1,568 | 1,568 |
| total | 12,276 | 12,276 |
| physical | 19,248,768 | 19,248,768 |

⚠ **This check used to be partly a tautology.** One row compared `M.routing_tiles` against the
constant the preset was *constructed from*, so it could not fail under any change to the model, and
the rest were transcriptions nobody re-ran. Calling that "reproduces the script exactly" was a
guard restating its own input. It now runs in ~0.4 s; if the script is not importable the check
reports **SKIPPED**, not MATCH.

⚠ **Cite the script, not §6.** The paper disowns its own section-6 layout at main.tex:928-932
("we have been sloppily rounding … the level 1 code distance … can be reduced from 17 to 15").
The 15×8 = 120-tile factory at L801 belongs to the disowned d₁=17 layout; the headline uses 13×7=91.
I once "corrected" 91 to 120 on the strength of L801 and was wrong — running the script is what
settles it in either direction.

⚠ `checks_per_round = 728` is **not** in that table and is not a paper figure. Neither paper has a
syndrome model at all. It is `SyndromeLoad.patchChecks_rotated27`, proved off the rotated-surface
`CSSCode` in this repo; it is printed separately, labelled as ours.

### C5. Findings about the published estimates

- **Vanilla Shor does not fit their device.** 10,247 register + 2,548 factory + 3,194 routing
  = 15,989 tiles = 25,070,752 physical vs 19,248,768 — **+30%**. Our register is 1.57× theirs
  (10,247 vs 6,534): the vanilla-vs-windowed algorithmic gap, separated from the machine model.
- **Their reaction-time constant is defensible where they use it and fails as `d` grows — AT FIXED
  CLASSICAL HARDWARE.** Derived from a deliberately generous control loop (100 Gbit/s readout,
  10¹⁰ checks/s decoder) *declared once for the whole machine*: d=27 → **4.72 µs** (under the
  assumed 10); d=51 → **29.57 µs**; d=101 → **227.04 µs**. Collecting and decoding both move
  `d·(d²−1)·patches` checks, i.e. scale as **d³**, while the assumed constant does not. The paper
  flags exactly this at L1056.

  ⚠ **The d=51 conclusion does not survive a per-area reading, and that is a limit on our own
  claim.** The d³ is a statement about a *quantum* device growing beside a *classical* system that
  does not. Normalised per unit device area the requirement is nearly d-independent — a patch emits
  `d²−1` checks per round over `2(d+1)²` physical qubits, i.e. `(d−1)/(2(d+1))` → ½. With
  per-physical-qubit rates anchored so d=27 reproduces the same 4.72 µs (`reaction.area_scaled`,
  regression-pinned): d=51 → **8.86 µs, *under* the assumed 10**, and the 10 µs crossing moves from
  **d=36 to d=58** (⚠ the fixed-hardware crossing is d=36; d=51 is merely the first *sampled*
  distance that exceeds 10 µs, so quoting "51 → 58" understates the concession); d=101 → 17.48 µs, still over. So **"d=27 is defensible" and "d=101 is over" survive both
  readings; "d=51 is 3.0× over" survives only the fixed-hardware one.** Declaring rates per *patch*
  instead changes nothing at any d — the merge's check count carries the same `patches_per_merge`
  factor the rate would. The honest quantity is classical bandwidth **per unit device area**.
- **Assuming 10 µs silently requires 8.19 Gbit/s readout and 8.19 Gcheck/s decoding** at d=27.
  Neither paper states this.
- ⚠ **The derivation is not a lower bound, as we previously said it was.** `volume/throughput` is a
  lower bound only for a decoder that starts after the last round. A merge's syndrome is *produced*
  over `d` rounds (27 µs at d=27) and a streaming/sliding-window decoder consumes it as it arrives,
  so its post-measurement latency is one *window*, not the merge. Measured against the merge's own
  duration, `collect + correct` is 0.16× at d=27 and 0.57× at d=51 — for every d ≤ 67 everything
  charged after the measurement would fit underneath it, making the derivation an **upper** bound in
  that regime. The discipline-independent statement is the **streaming threshold**: this loop cannot
  ship-and-decode one merge in real time from **d = 68** (69,160 ns against a 68,000 ns merge).
- **That same generous control loop cannot carry the board it is assumed to run — and the honest
  form of the finding is a COUNT, not a ratio.** 100 Gbit/s is 100,000 checks/cycle at a 1 µs cycle
  and 10¹⁰ checks/s is 10,000; the headline board of 12,276 tiles produces 8,936,928 per cycle. So
  GE2021's own board needs **90 readout lanes and 894 decoder instances** of exactly the generous
  units it describes, and the paper declares **one control loop**. `ge2021-d27-derived` declares one
  of each — the paper's posture, priced — and `SyndromeOverflow` and `DecoderOverflow` fire on it.

  ⚠ **This replaces `board_plant_multiple`, which was one unnamed number doing the job of two.**
  It said "how much larger the board-wide plant is than the slice one merge's reaction gets" and
  shipped at 1, which asserted they are the same size. Two things were wrong with it beyond being
  undeclared. It could not express the board at all — the readout and decoder plants **do not scale
  together** (90 against 894, a factor of ten apart), so no single multiple is both. And it lived on
  the *reaction* model while the quantity it multiplied is a property of the **device**. It is gone;
  `SystemParams.readout_lanes` and `SystemParams.decoder_instances` are declared device counts and
  `syndrome_bandwidth` / `decoder_service` are derived from them. `classical_service` now returns the
  per-unit rates and nothing else. Every published figure is unchanged, and 894 is the same 894 the
  old comment quoted — it was the instance count all along.
- **Runtime, RSA-2048** (this schedule, not theirs): 644 days at one factory (distillation limited),
  **186 days** at their bank of 28 (occupancy limited), against their 5.05 h.

  ⚠ **The reaction floor is per-|T⟩, and the comparable figure is per-CCZ.** `297.7×10⁹ × 10 µs`
  = **34.5 days** floors *this lowering*: `syscalls` counts |T⟩ teleportations, and one CCZ is eight
  of them (`stmtDraws (magicCCZ) = 8`, **derived** by `stmtDraws_eq`, corroborated by `kMerges` and
  `magicCCZ_emits_eight_measurements`). GE2021 reacts once per AutoCCZ fixup, so the comparable
  quantity is `37.2×10⁹ CCZs × 10 µs` = **4.3 days**. Quoting the 34.5-day figure beside "their
  5.05 h" mixed the vanilla-vs-windowed *algorithmic* gap with an 8× *lowering* artifact and invited
  the reader to charge all of it to the algorithm. Both are now printed, and neither is called a
  floor on the algorithm.

---

## 3. Assumptions — the honest list

**A1. The syndrome/decoder/readout model is ours.**
`grep -ic 'syndrome|decoder|readout'` returns **0 on both papers**. They assume a 10 µs reaction
time and never ask what the classical side must move. Nothing in our syndrome layer can be validated
against them. A rival definition in this repo, `k(d²−1)+1`, adds one seam check for the whole
board — negligible; the choice is recorded.

⚠ **The check COUNT is no longer a declared number, and this used to be a real hole.** It was pinned
to `SyndromeLoad.patchChecks_rotated27 = 728` — one distance, decided — while `system_params.surface`
typed `d*d − 1` for every other. A distance sweep was therefore extrapolating a decided instance, at
exactly the point a bandwidth argument depends on it. Three things now hold it:

* `Codes.Surface.rotatedSyndromeQubits_eq : |hx d| + |hz d| = d² − 1` — **parametric, every `d`**,
  no `native_decide` and no `decide` on a bound parameter. The proof is parity-free: the two
  boundary leftovers are a predicate and its negation over the same list, so no case on `d % 2`
  appears. This closes the obligation `SyndromeLoad` §5 recorded as open ("a real combinatorial
  proof and nobody has written it").
* `Circuit.DecodePayload.extraction_emits_one_parity_per_check` proves the **compiled extraction
  circuit** emits exactly one measurement per stabilizer generator — stated on
  `CSSCode.extractionRound`, the real `Round` of `CheckBlock`s with ancillas and a CX schedule that
  `StimEmit` serialises, not on a fresh definition. A decode of `r` rounds over `w` patches must
  therefore ingest `r·w·measCountC(extractionRound)` parities, with negative controls that dropping
  one check, or one round, strictly *lowers* the priced payload.
* `crosscheck_qec_codes` **builds** both code families and counts them, independently of the
  formulas, and additionally verifies CSS orthogonality and data-qubit coverage — so "the extraction
  is complete for the code" is measured, not declared.

⚠ **AND BUILDING THE SECOND FAMILY FOUND A LIVE DEFECT.** That file was `crosscheck_surface_code`
and skipped every qLDPC preset (`if p.logical_per_block != 1: continue`) — which was exactly the
half where the number was wrong. The qLDPC presets declared `checks_per_block = n − k`, the RANK.
A lifted product has REDUNDANT rows, and a redundant check is still measured, still shipped over the
readout link and still consumed by the decoder, so the decoder's input is the ROW COUNT:

| preset | rows (decoder input) | was priced (n−k) | redundant |
|---|---|---|---|
| cainxu-lp-d20 | 990 | 974 | 16 |
| cainxu-lp-mem-d16 | 1,890 | 1,866 | 24 |
| cainxu-lp-mem-d20 | 3,150 | 3,126 | 24 |
| cainxu-lp-mem-d24 | 3,822 | 3,798 | 24 |

Confirmed from two independent directions: `LPCheckCount.patchChecks_liftedProduct` proves the rows
of ANY lifted product number `2·rA·nA·ℓ` (no Cain–Xu constant in the statement), and the Python side
rebuilds the GF(2) matrices, checks `Hx·Hzᵀ = 0`, and recovers `k` by elimination as 148/744/1224/1480
— matching the paper, so the rank/rows gap is measured rather than asserted. Every qLDPC preset was
under-declaring the decoder's input by 1.6% (processor) / 1.3% (memory), in the flattering
direction.

⚠ **Still instance-wise:** `rotatedSurface d` being a *valid* CSS code is proved in Lean at
`d ∈ {3,5,7,27}` only (5 and 7 by `native_decide`); the Python sweep checks orthogonality to d = 27
and coverage to d = 101. The COUNT is what a bandwidth argument consumes; VALIDITY is what a
fault-tolerance argument consumes. Do not quote one for the other.

⚠ **What the extraction circuit does and does not cover.** A circuit layer DOES exist — I asserted
the opposite while writing this section and was wrong. `QEC/Circuit/SyndromeExtraction.lean` builds
one `CheckBlock` per generator with its own ancilla and CX schedule; `ExtractionCount.lean` proves
its CX count, measurement count and width, and `steane_extraction_stim_eq` /
`surface3_extraction_stim_eq` pin the serialisation against Stim. So "are the right parities
measured, by a real circuit?" is answered. What is **not** modelled anywhere: the CX *ordering*
within a block (hence no hook-error analysis), no measurement-error repetition argument, and no
claim that the schedule is fault-tolerant at distance. A reader asking "does this extraction achieve
distance `d`?" is not answered here.

**A1b. Syndrome is charged per BLOCK, not per logical qubit.**
`peak_syn = allocated_patches × checks_per_round` was a per-*logical* figure, while space had
already been moved to whole blocks. A `[[1122, 148]]` block measures all `n − k` = 974 stabiliser
generators every round whether the program uses 1 of its logical qubits or 148. Measured
under-charge on the shipped qLDPC preset: **139× at one logical qubit used**, 27.8× at five, and
**non-monotone** — 0.9× (over) at exactly 148, then 1.9× under at 149. Same shape as the round-1
busy-only-versus-allocated defect (2,562×), one level up, in the same flattering direction, and in
exactly the quantity the 89× classical-service finding is built from. `checks_for` now mirrors
`physical_for`; every surface preset is unchanged.

**A2. Syndrome is charged on every allocated patch, and there is no alloc/free.**
A surface-code patch is measured every round whether idle or not (GE2021 L902, L911-913 budget over
patches *kept*). Since the IR has no alloc/free, the allocated set is constant, so the load is
constant. Both are stated; the second is a modelling simplification that **over**-charges a program
which could release patches early.

⚠ **The decode-obligation model contradicts this, deliberately.** `check_syndrome_flow` charges only
the cycles an operation *holds* a wire, so `DecodeOverdue` cannot fire on an idle patch even while
that patch is counted in `peak_syndrome_per_cycle`. Making them agree would mean charging idle
patches a per-cycle decode obligation, which no shipped listing would survive. The gap is stated,
not closed.

**A2b. `patches_per_merge = 2` is ours, and it is a floor.**
The reaction derivation charges one merge outcome `d·(d²−1)·2` checks. That 2 is **not** from the
papers — they have no syndrome model at all (A1) — and neither states how much syndrome an outcome
rests on. It is this repo's own routing convention: `QEC/Parametric/RoutingContract.lean` ("Two
patches per merge, a width-27 channel each") and `QEC/LogicalLayout/FixedBoard.lean` ("the two data
patches and the highway segment"). So the 2 counts the two *data* patches and **excludes the
routing/highway tile** that `reaction.py`'s own comment named — a comment that named three things
beside a value counting two. It is therefore a lower bound on the syndrome behind an outcome, in
the direction that flatters the papers. Sensitivity, measured: at `patches_per_merge = 3` the
derived reaction time is 6.89 µs at d=27 (1.458×), 44.16 µs at d=51 and 340.37 µs at d=101, and the
implied requirement rises from 8.19 to **12.29 Gbit/s**. Every claim keeps its sign; the magnitudes
move ~1.5×.

**A3. Distillation is modelled as a MEAN RATE, not conservatively and not stochastically.**
With success probability `p` the effective delivery interval is `⌈period/p⌉` — the expected
attempts-to-success. Deterministic, so both engines stay comparable.

⚠ This was described here and in the code as "conservative (every `⌈1/p⌉`-th attempt succeeds)".
That gloss names a *different and genuinely pessimistic* formula, `period·⌈1/p⌉`: at p=9/10 and
period=135 it gives 270 where the code gives 150. They agree only when `1/p` is an integer. A
mean-rate model is optimistic relative to it, so "a schedule that passes would also pass on average"
was backwards. **Variance is not modelled** either. The repo's legacy engine
(`ftq_vm/backend/factory.py`) implements the pessimistic contract; this does not. **No shipped
preset enables `factory_success`**, so every figure in this document runs at `p = 1`.

⚠ **And that is deliberate, not an oversight — GE2021 has no retry model to be faithful to.**
`anc/estimate_costs.py` prices distillation only as an *infidelity* (`compute_distillation_error`
returns `tof_count × L2_error`, folded into `total_error` by `probability_union`); its runtime is
`inner_loop_time × inner_loop_count` with no attempts factor, and its bank is sized
`factory_pair_count = ⌈ccz_time / reaction_time / 2⌉` with no retry multiplier. Shipping a preset
with `p < 1` would put a number of our own invention on a GE2021-comparable machine and would move
`factory_period`, hence `MagicNotReady`, hence the runtime figures in §2.

⚠ **But "no shipped preset enables it" was itself the defect, and it is fixed.** Both halves were
`None`, and `effective_factory_period` needs both, so perturbing either changed nothing and
`factory_success` was **inert** — the assumption "a factory that never discards" was carried by an
absence rather than by a declaration. Every shipped preset with a bank now declares
`factory_success = 1/1` explicitly. That is the same physics and a different epistemic state: `p = 1`
is a written-down choice, `⌈period·den/num⌉` runs on every figure, and moving either half moves the
delivery interval and therefore `MagicNotReady`. What it still costs is unchanged and stated:
**the shipped figures assume a factory that never discards**, on top of variance not being modelled.

⚠ **And the SUCCESS direction needs a machine no preset declares.** With `p = 1` everywhere, raising
`factory_success_num` can only shorten an interval that is already the nominal one, so nothing on a
shipped preset can exercise "a better factory rescues a starving bank". The sensitivity test
declares a `p = 1/2` witness machine for exactly that, and says so where it does it.

**A4. `2(d+1)²` physical per logical tile, uniformly.**
GE2021 L925-927 states it and multiplies the *whole* board by it, distillation included. Uniform is
what they do. ⚠ **G25 is different** (1352 hot vs 430 yoked-cold, 2505.15917:1162), so a G25 model
would need per-region distances. Ours is a GE2021-comparable model.

**A5. The reaction is a dependency, not an occupancy — and only where marked.**
`request_magic` holds its wires `d+2` and its outcome resolves `+reaction` later. An op marked
`adaptive` cannot start before its predecessor's outcome resolves (`ReactionViolation`); an unmarked
one is Pauli-frame corrected (G25 L1515) and waits only for the wire. **Shor's blocks are marked
adaptive**, because they are the ripple-carry chain GE2021 calls reaction limited (L872, L1831).
That is a claim about the gadget, and marking is the conservative direction.

**A6. Periods are upper bounds, not tight.**
`spanCapAll` over-approximates a triangular body's span. The schedule is **correct and possibly
slower than optimal** — measurably so: the IQFT is ~6.0× padded, because every triangular trip gets
the worst-case period and `period` is a *field* of the loop, so it cannot vary with the loop
variable. That is a limit of the IR, and only a priced IQFT could expose it. Any runtime figure here
is an upper bound on what this schedule achieves — not a lower bound on what the algorithm requires.

**A7. The prologue and final measurement are not modelled.**
`shorI` is modexp + IQFT. The register prologue (2n Hadamards ≈ 4,096 ops) and the final measurement
are absent, against 2.98×10¹¹ magic states — **quantifiably negligible for the resource claim**, and
they carry no magic states at all.

⚠ **A7 USED TO UNDERSELL A SECOND, LARGER CONSEQUENCE, and the correction is A7b.** It said the
decode-obligation checks are "exercised by the test suite but by no shipped listing", which reads as
a coverage gap in the prologue. The real reason is not the prologue.

**A7b. The surface-code compiler emits NO decode instruction, because `request_magic` is modelled as
self-decoding.**
Every op the Shor compiler emits is `request_magic` (plus `measure` for `measSel`), and
`request_magic` is in `causality.SELF_DECODING`: its reaction is modelled as a `resolve_extra` delay
rather than as a decode obligation. So `DecodeOverdue`, `RoundsMismatch`, `DecodeOfNothing` and the
new `DecodePayloadOverrun` are **inert on all nine shipped surface listings**. The 66,959 decode ops
in the tree are all in the LP/qLDPC listings, whose presets declare no control loop.

**This classification is load-bearing and its cost is now measured.** Moving `request_magic` out of
`SELF_DECODING` turns **all nine** shipped listings into `DecodeOverdue` — not two, not the tail:
all of them, immediately, because a magic block holds `holdCycles d = d + 2 = 29` cycles against
`max_undecoded_rounds = d = 27`, so the backlog trips *during the first op*. Making the flagship
carry a real decode obligation therefore requires three coupled changes, none of them cosmetic:

1. `max_undecoded_rounds` ≥ the longest single hold (`d + 2`, not `d`), or no schedule survives;
2. `Compile.schedStmt` must emit a `decodeSyndrome (holdCycles d)` after each magic block, and
   `stmtSpan .magicCCZ` must grow from `8·strideF` to `max (8·strideF) (7·strideF + holdCycles + d)`
   — at `F = 28` the decode does not fit the stride (56 > 39) and the decoder enters the critical
   path, which is a *result*, not an obstacle;
3. all nine listings regenerate, and the RSA-2048 figures must be re-derived.

⚠ **What is NOT affected by A7b.** The *board-wide* syndrome charge is unrelated to the decode
opcode and is fully live on the flagship: `checks_for(M, allocated_patches)` charges **every
allocated patch, every stabilizer, every cycle** — 7,526,064 checks/cycle for RSA-2048 at d = 27 —
and that is what `syndrome_bandwidth` and `decoder_service` are compared against. So the bandwidth
verification does consume the complete `d`-rounds × all-stabilizers volume. What A7b costs is the
**per-decode** consistency checks, not the rate.

**A8. `None` means NOT DECLARED — but the rule is one-sided.**
An undeclared **capacity** skips its check, which is why the diagnostic refuses to print a ratio
rather than inventing a denominator. An undeclared **demand** term is charged as **zero**:
`allocated_patches = distinct + factory_count·factory_tiles_each + routing_tiles`, and
`ge2021-d27-1factory` — the preset every reported figure is produced on — declares no
`routing_tiles` and no `physical_qubits`. The diagnostic now prints the three terms and says which
are undeclared. `surface()` also *supplies* three causality values nobody in either paper declared
(`max_undecoded_rounds = d`, `factory_initial`, `factory_capacity`); those are deliberate and
defended in the code, but they are constructor choices, not sourced declarations.

⚠ **`factory_period` is no longer among them: it is DERIVED, `⌈factory_latency / factory_count⌉`.**
Storing both is how `⌈135/28⌉ × 28 = 140` came to be printed beside the declared 135, and the
`SystemParams` record has no field for it at all — so the drifted pair is unconstructible rather than
merely unlikely. The same applies to `syndrome_bandwidth` (`link/bits_per_check/cycle × lanes`),
`decoder_service` (`throughput × instances`), `qubits_per_logical` (`⌈n/k⌉`), `checks_per_round`
(`⌈checks_per_block/k⌉`) and the per-opcode resolve delay (`⌈reaction_ns / cycle_ns⌉`).

⚠ **One shipped behaviour moved because of that, and it is stated rather than absorbed.** An
undeclared bank now has no period: `unconstrained` declares `factory_count = None`, so the supply
ledger has nothing to enforce there and `shor_full_28factories.sysprog` — which the design document
recorded as a *refusal* on that preset (8 draws per 312-cycle repeat against 2 delivered) — now
prices on it. It still faults `ScheduleMismatch` on `ge2021-d27-1factory` and still refuses on
`ge2021-d27`, which are the two cases §2.2's claim actually rests on.

**A9. The summarizer refuses what it cannot decide exactly.**
22% of adversarial random programs. A refusal falls back to the expander and is never an answer;
refusal triggers are enumerated in `summary.py`'s docstring. ⚠ This contract had a hole: a loop
variable **shadowing** an enclosing one collapsed the iteration space and returned `events = 0` for
a program the expander expands to 3 — a silent under-count, the direction that flatters a resource
claim. It is now a refusal, and `difftest` generates shadowed nests.

⚠ **0% of the checked-in listings refuse *against the machine each was written for*.**
`shor_full_28factories.sysprog` faults `ScheduleMismatch` on the 1-factory preset and refuses on
`ge2021-d27` — 62 states delivered per 312-cycle repeat against 8 consumed, so the buffer climbs to
the declared capacity and the summarizer will not carry an unclamped total. ⚠ It used to refuse on
`unconstrained` too; that preset declares no bank, so under the derived `factory_period` (A8) there
is nothing for the supply ledger to enforce and it now prices.

**A9b. A listing now records the machine its literals were computed for.**
A schedule's block spacing and loop periods are *literals* — 135 and 1080 in `shor_full.sysprog` are
`blockCyclesF 27 1` and `toffoliCycles 27`. Nothing in the printed text recorded that, so the same
text ran against a `d = 51` machine and was priced without complaint: **a d=27 schedule accepted as
a d=51 schedule**. `MergeTooShort` cannot catch it, because `request_magic` leaves no measurement
record and the distance never enters. This is the same class as the `12000`-vs-`135` bug the `Time`
type was introduced to prevent — the *unit* travelled with the magnitude and the *distance* did not.
The dumper now emits `# schedule d=… react=… factories=…` and both engines raise `ScheduleMismatch`.
⚠ The bank check is deliberately **asymmetric**: a listing built for fewer factories is conservative
and is allowed; one built for more is not. And a listing with no header is not checked at all —
hand-written listings are in scope by design and cannot carry provenance they never had.

**A9c. A factory index must name a factory the bank has.**
Double-booking was checked; membership was not, so `request_magic factory=999` on a one-factory
machine passed **both** engines. This was live on shipped artifacts: every listing named
`factory=0..7` while being priced on `ge2021-d27-1factory`, which declares one. The eight blocks of
a Toffoli are *serial* — spaced `blockCyclesF` apart, each holding `d + 2` — so one factory really
does serve all eight; what a bank of `F` buys is delivery *rate*, which lives in `factory_period`.
Both emitters now label `k % F`, and an out-of-range index is `FactoryOutOfRange`.

⚠ **This made `FactoryStarved` unreachable, so it was deleted.** Every `request_magic` carries a
`factory=` operand; an index outside `[0, F)` faults; two concurrent requests on one index fault. So
concurrent requests carry distinct indices from a set of size `F` and cannot exceed `F`. A check that
cannot fire is a claim, not a check — the same rule applied to the classical-service gates.

**A10. The machine model is no longer surface-only, but it is still thin.**
Every preset used to be built by `_surface`: `checks_per_round = d²−1`, `qubits_per_logical =
2(d+1)²`, a 1 µs cycle, a factory period from a CCZ depth of 135. A check that read `distance` where
it meant *rounds per logical operation* could not be told apart from a correct one — and one did:
`MergeTooShort` rejected any measured operation shorter than `d`, which is the surface-code
**instance** of the fault-tolerance requirement, not the requirement. The general condition is
`r = Θ(d)` and the constant belongs to the gadget. Cain–Xu 2026 costs qLDPC code surgery at
`τ_s ≈ 2·d_p/3` — 14 cycles at `d_p = 20` — so the VM rejected **that paper's own shipped, costed
architecture** as unsound, not merely the ~1-cycle variant it labels future work. Lean had the
general knob all along (`CodeSpec.roundsPerLogicalOp`); the Python reached past it to `distance`.

`Machine.rounds_per_logical_op` now carries it, defaulting to `distance` so every surface preset is
byte-identical, and `cainxu-lp-d20` ships as the one non-surface machine: processor code
lp₂₀^{3,5} = [[1122, 148, ≤20]], `τ_s = 14` (our ⌈2·20/3⌉ = ⌈13.33⌉ — the paper prints `3τ_s = 2d`, not 14), and a **1 ms** cycle — a thousand times
GE2021's. ⚠ It declares **no readout link, no decoder service and no reaction**, because its source
paper states none (`grep -ic reaction` returns 0 on it; its logic is Pauli-product measurement with
a tracked Clifford frame). So `ReactionViolation` **cannot fire** on that machine. That is a real
loss of coverage and is reported as one rather than hidden — and it is why the reaction machinery
should be read as a GE2021/G25 commitment, not as a universal.

**A11. Four generality gaps remain, named rather than implied.**
- **Parallelism is priced only by the expander at scale.** The summarizer compresses a loop only
  when `period ≥ body span`; overlapping trips fall back to materialisation under `BP_CAP`. So a
  pipelined or parallel-layer schedule — the regime Cain–Xu costs — is expressible in the IR
  (`startAt` is declared, so overlap is sayable) but not *fast*. The limit is the fast engine, not
  the syntax.
- **No transport or connectivity model.** `transit` is a flat duration; the `channel` operand is
  parsed, carried and never interpreted. Neutral-atom move times depend on distance and AOD
  constraints, and qLDPC surgery needs ancilla-block overhead. Two relevant papers sit unused in
  `Library/` (2407.18393, 2510.08523).
- **Routing is a count, not a geometry.** `routing_channels` makes concurrent lattice-surgery
  corridors a contended resource (`RoutingCongestion`), matching Lean's `Machine.routingBandwidth`.
  ⚠ It used to count `transit` ops and **could not fire on any shipped listing** — all seventeen are
  `request_magic` or `measure`/`decode_syndrome`, and not one contains a `transit`. A15 states what
  replaced that and what the replacement does *not* model. Whether a corridor can *reach* a given
  patch is still not expressible in this IR at all and stays out of scope — `ResourceKernel.canMerge`
  says as much about its own reaching conjunct.
- **No alloc/free.** Every named site is provisioned for the whole run, so a program that could
  release patches early is over-charged and has no way to say so. `peak_qubits` is therefore a
  property of the *schedule*, not a board size, and the diagnostic no longer prints it as a ratio
  against the board.

**A12. ⚠ THE LEAN `System/` TREE CONTAINS 46 SUPERSEDED MODELS THAT CONTRADICT THIS DOCUMENT.**
The artifact these documents describe is the closure of six modules. `FormalRV/System/` holds **69**,
and `lake build` builds nearly all of them. Of the 63 outside the closure, **46 re-model a quantity
the shipped VM computes and disagree with it**:

| module | its number | the shipped number |
|---|---|---|
| `Compose/QECDeviceTotals` | 22,071,129 physical | 19,248,768 (`estimate_costs.py`) |
| `Magic/MagicScheduleComplete`, `Bounds/ScheduleAdvance` | 1093 CCZ factories | 28 |
| `Decoder/SyndromeMeasurementLatency` | 1404 checks/patch/round | 728 (`patchChecks_rotated27`) |
| `Compile/SurfaceSystemCompile` | 2810 physical/patch | 1568 = 2(d+1)² |
| `Params/RSA2048` | `physicalBudget = 20_000_000` | 19,248,768 — the rounded figure `parametric.py` **refuses** |
| `Core/Architecture` | factory 2565 qubits / 12000 µs | `CCZ_FACTORY_CYCLES = 135` at a 1 µs cycle |
| `Magic/MagicStateReadiness` | a premature consumer **waits** | it is a **fault** (`causality.check_magic_supply`) |

None is reachable from the audited roots and none produces a figure in §2 — but nothing told a
reader that, and several are `#verify_clean`-gated, which reads as endorsement.
`scripts/checks/system_ledger.tsv` now classifies every one (46 SUPERSEDED, 13 SUPPORT, 4 EXPLORATORY,
0 UNCLASSIFIED — regenerated with this change; the counts drifted from an earlier draft) and `scripts/checks/check_system_ledger.py` fails in CI if a module is neither audited
nor accounted for. The three most misleading carry redirect headers naming what is authoritative.

⚠ **One is the opposite of superseded.** `Decoder/DecoderBacklogModel`'s dichotomy —
backlog identically zero when `lanes ≥ load`, divergent otherwise — is exactly why the shipped
engine may collapse the decoder to one comparison, and why the Python `_sim` recurrence was safe to
delete. Its *theorem* underwrites the shipped simplification while its *GE2021 instantiation*
(62,000 lanes over 6,200 patches) contradicts it. Pulling the theorem into the closure is open.

**A13. THE PRICING PRESETS DECLARE A CLASSICAL PLANT, AND ITS SIZE IS OURS.**
`syndrome_bandwidth` and `decoder_service` were `None` on every preset a reported figure is produced
on, so the two gates C5's own finding is about could not fire on the configuration the figures came
from. Declaring them was not optional; *what* to declare was the decision, and it is this:

> The pricing presets buy the **generous per-unit rates GE2021 itself defends its 10 µs with** —
> 100 Gbit/s per readout lane, 10¹⁰ checks/s per decoder instance — in the **quantity GE2021's own
> board demands**: `12,276 tiles × 728 checks = 8,936,928` checks/cycle, hence
> `⌈8,936,928/100,000⌉ = 90` lanes and `⌈8,936,928/10,000⌉ = 894` instances.

⚠ **This is not "the value that keeps the run green", and the margins say so.** Vanilla Shor on
`ge2021-d27-1factory` allocates 10,338 patches → 7,526,064 checks/cycle, **83.6%** of the declared
link; GE2021's own 12,276-tile board is **99.3%** of it and **99.97%** of the decoder service. The
28-factory layout vanilla Shor actually needs — 15,989 tiles — is **1.30× over** it and faults. The
headroom is thin because the plant was sized *from* the board rather than *to clear* the program.

⚠ **What it costs.** Neither number is a demonstrated device capability, and neither paper states
one (A1: `grep -ic 'syndrome|decoder|readout'` returns 0 on both). 90 and 894 are **requirements we
derived from their own board**, not hardware anyone has built, and they are the sharp form of the
finding rather than a defence of it. A reader who thinks the board should carry one control loop is
reading `ge2021-d27-derived`, which declares exactly that and overflows.

**A14. `DecoderOverflow` NOW DEPENDS ON THE PROGRAM'S LENGTH, AND THAT IS A WEAKENING.**
The gate fired on `arrivals > service` alone and read `decoder_queue` **only inside its message** —
which said "the backlog … passes the queue of Q at cycle `Q // rate + 1`" while faulting whether or
not the run reached that cycle. The check contradicted its own sentence and the queue was inert.
It now honours the horizon: with a constant arrival rate the backlog is `rate × t`, so a program that
**ends before** cycle `Q // rate + 1` has not overflowed anything.

⚠ **Say what that costs.** `DecoderOverflow` is no longer a statement about the machine alone — the
same machine can pass a short listing and fail a long one, and an enormous queue now accepts an
over-subscribed decoder for a short run. That is true of real hardware and it is strictly more
permissive than before. `decoder_queue = None` reads as zero and reproduces the old behaviour
exactly, which is why every existing directed regression is unchanged. It also makes a fault depend
on `total_cycles`, which the two engines derive by different routes — `difftest` already compares
that field on every non-faulting case, so a divergence is now caught as a *fault* disagreement too.

**A15. ROUTING IS CHARGED TO THE OPERATIONS THAT EXIST, NOT MODELLED AS TRANSPORT.**
`routing_channels` counted `transit` ops and **not one of the seventeen checked-in listings contains
a `transit`**, so `RoutingCongestion` was tested code no reported figure depended on. Of the two
available repairs — model transport so the schedule emits it, or charge routing as a contended
resource the existing ops consume — **this is the second**, plainly:

> `parametric.routing_load` charges one corridor to every `transit`, and to every `gate2q`,
> `measure` or `request_magic` **that names more than one site**. A multi-patch operation is a
> lattice-surgery merge and a merge joins its patches through the routing region; a single-patch
> `measure` is transversal; `decode_syndrome`, `request_ancilla` and `pauli_frame_update` are
> classical or local.

The demand is now a reported field (`Report.peak_routing`), so a capacity can be sized against it.
The surface presets declare `routing_channels = factory_count` — the routing region's job in
GE2021's layout is to carry the bank's outputs into the register — which is 1 at `F = 1`, exactly
Lean's `SystemGaps.routing_is_serial`. `cainxu-lp-d20` declares 2, this repo's own width-2 greedy
PPM scheduler, and `shor_lp_ppm_parallel.sysprog` peaks at exactly 2.

⚠ **What it still does not model, so it is not mistaken for transport.** No operation *moves* a
patch unless the program says `transit`, and none of the shipped listings does; the corridor count
is a count of **merges**, not of moves. One corridor per operation, not `k−1` per `k`-patch merge —
that is geometry, and a second rate model beside this one is how the 894× decoder confusion happened.
And whether a corridor can *reach* a patch remains inexpressible in this IR (A11).

---

## 4. Out of scope

**Semantic correctness.** Nothing here shows the program computes `a^x mod N`. The VM checks space,
time, ownership, causality and capacity, and is deliberately blind to what a gate does. The Lean
semantic layer for this program is incomplete and is a separate obligation.

**Circuit-level noise.** No error budget, no logical error rate. Distances enter only as costs.

**Their algorithm.** We schedule *vanilla* Shor. GE2021's windowed arithmetic uses ~13× fewer
Toffolis; that gap is algorithmic and is reported as such, never attributed to the machine model.

---

## 5. Reproducing

```
lake build FormalRV.System.Compile            # 14 theorems, #verify_clean
lake env lean --run scripts/DumpListings.lean # emit the listings from shorI
FTQVM_REQUIRE_GE2021_SCRIPT=1 \
  python -m ftq_vm.backend.crosscheck_scale   # both engines + a LIVE run of estimate_costs.py
python -m ftq_vm.backend.roundtrip            # Lean prints -> VM reads -> VM runs
python -m ftq_vm.backend.crosscheck_shor      # VM vs the Lean figures
python -m ftq_vm.backend.crosscheck_lp        # the non-surface machine and its listings
python -m ftq_vm.backend.difftest --cases 2000
python -m ftq_vm.backend.difftest --shapes late --cases 25000           # the LATE checks
python -m ftq_vm.backend.difftest --shapes late-symbolic --cases 25000  # ... symbolically
python -m pytest ftq_vm/backend/tests -q      # 309 tests; 55 fault table, 36 parameter sensitivity
python scripts/checks/check_layering.py
python scripts/checks/check_system_ledger.py   # audited closure vs 46 superseded models
```

⚠ **CASE COUNTS ARE LOAD-BEARING.** Every real engine disagreement in this repo was found at 25,000
cases and none reproduced at 2,000. Lowering them makes the run faster and the evidence smaller.

Under `FormalRV/System/`: **no `sorry` and no custom `axiom`** anywhere (verified). The four modules
this document describes — `SysProg.lean`, `Schedule.lean`, `Compile.lean`, `ShorSchedule.lean` —
contain no `native_decide` (one prose mention each, in their own headers). **63 real tactic uses
remain under `FormalRV/System/`, in five files**:
`Artifacts/CompressedRepeat/AdderRegressions.lean` (22), `Artifacts/CompressedSchedule.lean` (18),
`Params/HardwareCatalog.lean` (16), `Compile/QECScheduleToSystem.lean` (6),
`Compose/VerifiedWorkloadBridge.lean` (1).
⚠ Two of those are **not** legacy: `Compile/QECScheduleToSystem.lean` is on the QEC→System path.
Earlier drafts said "82 in the legacy `Artifacts/`, `Params/`, `Examples/` and `Compile/` subtrees",
which miscounted, listed a subtree contributing zero, and implied a quarantine that does not hold.
The files are named individually here so the claim cannot drift again. Every theorem quoted here is `#verify_clean`-gated,
which admits only `propext`, `Quot.sound`, `Classical.choice`.

⚠ The earlier claim "no `native_decide` anywhere in the System layer" was false and falsifiable by
one grep, on the sentence the whole *Proved* column rests on.

## 6. Known errata policy

Defects found after freezing are errata, not reasons to reopen scope. The register above is the
contract: a claim is attackable on its evidence, an assumption is attackable on its
reasonableness, and the two are kept apart on purpose.

**Where to attack first**, in the order I would:

1. The three seams in C2 — none is closed, and the third (`spanE` has no external references) is
   the load-bearing one.
2. The `request_magic` self-decoding classification (`causality.py`). Every shipped listing is
   `request_magic`; if it should carry a decode obligation, the figures change.
3. A2's contradiction between the rate model and the backlog model.
4. A8's one-sidedness on the preset the figures are produced on.
5. A13's plant sizing — **90 readout lanes and 894 decoder instances** are requirements we derived
   from GE2021's own board, not capabilities anyone has demonstrated, and every `SyndromeOverflow`
   and `DecoderOverflow` verdict on a pricing preset depends on them. (This supersedes the
   `board_plant_multiple = 1` item: that number is gone, replaced by these two.)
6. A2b's `patches_per_merge = 2`, which excludes the highway tile and moves every reaction figure
   ~1.5× if it should be 3.
7. A15's routing model: one corridor per multi-patch merge is a **count of merges**, and a reviewer
   who thinks a `k`-patch merge needs `k−1` corridor segments is asking for a geometry this IR
   cannot express.
8. A14's horizon-dependent `DecoderOverflow`, which is strictly more permissive than the check it
   replaced.
