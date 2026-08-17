# Gidney-2025 → PPM → surface code: what landed, what is proved, what is assumed

Session report. Companion to `G25_TO_SURFACE_CODE_BRIEF.md`, which this report **corrects in one
load-bearing place**.

---

## 0. The headline correction to the brief

> The brief: *"The missing link is exactly one arrow: the G25 `Circ` program → a PPM program."*

**That is wrong twice over, and the difference changes the whole plan.**

1. **The arrow already exists.** `FormalRV.Descent.Circ.toPPM?` (`FormalRV/Descent/PPMCompile.lean:190`)
   is a proved `Circ → Option PPMProg` compiler with a per-branch semantic theorem
   (`toPPM?_denote`, `:419`) and an anti-erasure anchor (`toPPM?_magicT`, `:452`). It is what emits
   the shipped `.sysprog` listings today.
2. **The downstream half already exists too** — `Circ → PPM → LayeredPPM → SysProg → .sysprog` runs
   end to end for vanilla Shor.

The real gap is a **fragment mismatch**, not a missing arrow:

```
dFrag accepts : skip X CX CCX Rz ctrl(Rz) cif ite forRange forRangeDown embed
                seq{mz-cell, mx-cell, mx_rz-cell, split}
rots? accepts : skip X CX CCX          ite forRange forRangeDown forRangeH embed seq
────────────────────────────────────────────────────────────────────────────────────
IN dFrag, OUT of rots? = { Rz, ctrl(Rz), cif, mz-cell, mx-cell, mx_rz-cell }
```

The intersection is exactly the reversible X/CX/CCX arithmetic core. **Everything that makes the
G25 measured column interesting is outside it.**

Two further corrections worth carrying:

* **The certified left-hand side is `gOnePrimeOn iE`** (one prime's six loops), *not* `gShor`.
  `gShor` and `gApproxModexp` appear nowhere in `MainTheorem.lean` and are provably outside `dFrag`
  (bare-H superposition bands).
* **"0 REJECTS" in the brief is wrong.** The baseline has **9**, and all nine are intentional
  `✓ verifier correctly REJECTS` negative controls. Treating them as failures would be a
  misreading of a working gate.

---

## 1. What landed

| # | Artifact | Content |
|---|---|---|
| 1 | `FormalRV/Descent/MeasuredPPMGap.lean` | **17 theorems** pinning the fragment gap |
| 2 | `FormalRV/Audit/Gidney2025/L3_PPM.lean` | was a 5-line stub; now **24 theorems** + a descent certificate |
| 3 | `ftq_vm/listings/gidney25_cxcascade_greedy.sysprog` | first G25-derived VM artifact |
| 4 | `ftq_vm/listings/gidney25_ppbuild_greedy.sysprog` | second |
| 5 | `crosscheck_lp.check_every_listing_is_enumerated` | **the enumerator the repo did not have** |

### Build state — measured, not asserted

| metric | baseline | after |
|---|---|---|
| exit code | 0 | **0** |
| ACCEPTS | 14907 | **14992** |
| REJECTS | 9 (all intentional controls) | **9, the same nine** |
| `sorry` | 0 | **0** |
| errors | 0 | **0** |

⚠ **Attribution of the +85:** 41 of the new gates are mine (17 + 24). The remaining ~44 come from
modules edited concurrently in this working tree during the session (`SpecContentTest.lean` and
others) — **not** from this work. I am not claiming them.

Also green: `python -m ftq_vm.backend.crosscheck_lp` (8/8 checks), `pytest ftq_vm/backend/tests`
(339 passed), `python scripts/check_layering.py` (no violations beyond the recorded baseline).

---

## 2. What is PROVED

### 2.1 The gap is a theorem, not prose (`MeasuredPPMGap.lean`)

* `rots?_refuses_Rz` / `_ctrl_Rz` / `_cif` / `_measure` / `_H` — one `rfl` per excluded
  constructor, ∀ env, ∀ aenv, ∀ offset. The refusal is attributable to that constructor alone.
* `rots?_none_of_isMz` / `_isMx` / `_isMxRz` — the exclusion holds for **any** circuit the three
  release-cell recognisers fire on, not merely the literal cell terms.
* `rots?_seq_none_left` / `_right`, `rots?_embed_none` — propagation: one refused sub-term is fatal.

### 2.2 An anti-vacuity hazard, found by measuring

`rots?_forRange_vacuous_at_zero_trips` — **a zero-trip loop lowers to `some []` whatever its body
is**, including bodies full of constructs `rots?` refuses. The body is universally quantified.

This is not hypothetical. Measured at `env := []`: four of the six shipped per-prime loops report
`isSome = true`, and `gLoop1On`'s rotation list has **length 0** — its unbound loop bounds evaluate
to `0`, so the "successful" lowering compiled nothing. ⇒ **an `isSome` success theorem without a
positive trip-count witness certifies the empty program.** Every object in `L3_PPM.lean` is
therefore pinned by `isSome` **and** a kernel-checked positive length.

### 2.3 A real end-to-end descent, on real G25 objects (`L3_PPM.lean`)

For both `cxCascadeOn` (copy fan-out) and `ppBuildOn` (power-product table build) — the two
reversible leaves of the G25 density column, at the exact instantiation
`ShippedGadgetSuperposition.lean:34-36` certifies:

```
Circ → PPM program → checked width-2 schedule → lattice-surgery phases → .sysprog listing
```

with, in `PPMDescent` (one record, **every field a real `Prop`, no `True` field**):

| field | cxCascade | ppBuild |
|---|---|---|
| PPM statements | 44 | 218 |
| surgery seams | 24 | 150 |
| greedy layers | 27 | 150 |
| round law (∀ routing spec, ∀ distance `d`) | `d · 24` | `d · 150` |
| seams opened = seams closed | ✓ | ✓ |
| schedule flattens back to the program | ✓ | ✓ |

The listing numbers emitted by `DumpListings.lean` (44→27, 218→150) **match the kernel-checked
theorems exactly** — the artifact and the proof are about one object.

⚠ Reported without selection: **`ppBuild` gets no parallel compression at all** (218 statements
still need 150 layers, because its merges contend for patches). Quoting only the fan-out's
44→27 would have been cherry-picking.

### 2.4 The enumerator, with its own negative control

`check_every_listing_is_enumerated` globs `listings/` and fails in **both** directions: a file no
registry names, and a registry entry with no file. Verified to actually reject — I broke it both
ways and confirmed each fails, then confirmed it passes restored. 19 artifacts, all enumerated.

---

## 3. What is ASSUMED / NOT closed — the named gaps

These are recorded in §8 of `L3_PPM.lean` itself, so they travel with the code.

| id | gap | status |
|---|---|---|
| **G1** | **The measured column is not lowered.** `gOnePrimeOn` — the object `gidney25_succeeds` certifies — contains release cells and phase gates `rots?` refuses. §2.1 proves this. ⇒ the certificates cover two reversible **leaves**, not the per-prime body. | **open, and now proved to be open** |
| **G2** | **No Born / success-probability claim.** `CircBornRail.outcomeProb` has zero consumers repo-wide, reads a *single* wire (the G25 success event is a two-register `(j,k)` event, so it cannot even express it), and `c_eval`'s measurement is non-selective. | **open research — deliberately not attempted** |
| **G3** | **The semantic tie is not carried to PPM here.** `toPPM?_denote` exists upstream; this layer states resource and structural facts only. | open |
| **G4** | **The VM has no Pauli axis (A7a).** `SysOpKind.measure` carries `basis : Nat` set to the literal `0` (`Compile.lean:403,408`); `measure_occ_depends_only_on_qubits` proves occupancy is a function of the wire list alone. A sound and an unsound PPM layer emit byte-identical text. Visible in the emitted G25 listings as `basis=0` on every measure. | **live defect, carried** |
| **G5** | **No decode emitted (A7b).** Syndrome *extraction* is counted; no `decode_syndrome` is emitted, and the VM's decode-obligation model is live-only by design. | **live gap, carried** |
| **G6** | **`LaSCorrectFull` not attempted.** `foldPPMProg_LaSCorrectFull` takes `chainOK`/`portsOK` as hypotheses and discharges neither; every `chainOK` instance in the tree is width ≤ 5, chain ≤ 3 — far below these programs. §2.3 uses the `compileFlat` resource column instead. | open, **scoped out honestly** |
| **G7** | **Losses inside `compileStmtP`:** `productAxis` drops a mixed product's tail; the `.measureSel2` arm binds only 2 of 4 selector branches; `.correct`/`.correctQ` discard their else-branch. Neither gadget here emits those constructors, but the losses are real for any extension. | carried |

**Also not done:** the `QEC/Syscall/PPMContract` layer (`PPMRequest`/`serve`). I deliberately did
**not** build a `PPMProg → List PPMRequest` bridge onto it, because `serve_meets_deadline`
(`PPMContract.lean:168`) has **no `SurgeryProviderOK` hypothesis** — the all-zero provider satisfies
it — and `serveBatch` ignores every request's `codeDistance` and `deadline`. An admission theorem
built on that would look like a result and prove nothing. Fixing the contract is the prerequisite,
and it is a separate piece of work.

---

## 4. Honest assessment of the brief's five phases

| phase | verdict |
|---|---|
| **1** Circ → PPM | **Partly delivered.** Not as stated: the arrow exists, and extending it to the measured fragment (`Rz`, `ctrl(Rz)`, `cif`, 3 release cells) is a multi-week emitter, not a session. What landed is the *boundary*, proved, plus the reversible column carried all the way down. |
| **2** Success probability | **Not attempted, on evidence.** See G2. The rail the brief names (`CircBornRail`) cannot express the event. The ~90%-built rail is elsewhere (`CleanPeakLaw`), on the state-vector side, about a hand-built product rather than the shipped `Circ` — a different project. |
| **3** PPM → lattice surgery | **Delivered in the weak (resource) form**, ∀ routing spec and ∀ distance. Strong form (`LaSCorrectFull`) scoped out — see G6. |
| **4** Syscall + VM | **Delivered for the VM half** (two listings, checked, enumerated). **Not** for the `PPMContract` half, and the reason is a vacuity in that contract, not lack of effort. |
| **5** Resource ledger | **Delivered** as `PPMDescent` + §8's gap register. No `True` fields. |

---

## 4b. Follow-up session: the vacuity FIXED, and parametric semantic correctness PROVED

### The vacuity fix — [`PPMNonVacuous.lean`](FormalRV/Descent/PPMNonVacuous.lean), 8 theorems

`Circ.toPPMNE?` — the same lowering, but **an empty emitted program is a refusal, not a success**.

* `toPPMNE?_isSome_iff_nonempty` — for the checked arrow, "committed" and "emitted real work" are
  the *same* proposition. The vacuous success theorem is no longer statable.
* `toPPMNE?_eq` — conservativity: it agrees with `toPPM?` exactly where it commits, so
  `toPPM?_denote` and `toPPM?_magicT` transfer verbatim. `rots?` untouched.
* **Negative control, both halves:** `toPPM?_succeeds_on_zero_trip_loop` (the bug, ∀ body — even a
  body of `H`/`measure`/`call`) vs `toPPMNE?_refuses_zero_trip_loop`, plus
  `toPPMNE?_ne_toPPM?_on_zero_trip` so it cannot be read as vacuous agreement.
* `shorArith_toPPMNE?_isSome` — still accepts real work, so it is not merely restrictive.

### Parametric semantic correctness — [`ParametricDenote.lean`](FormalRV/Descent/ParametricDenote.lean), 12 theorems

⚠ **Naming precision.** `QEC/Gidney21/` contains **no `Circ` program** — it is the
lattice-surgery/PPM side. The parametric `Circ` Shor program that the shipped `.sysprog` listings
are compiled from is `shorArith` = `modMulMCP`: the **vanilla-Shor modular multiplier**, i.e.
Shor's loop body with the QPE `ctrl` wrapper removed. That is what is proved about below. Calling
it "the Gidney21 paper's Shor program" would overstate it.

`toPPMSym_elab_denote` — **the parametric route (symbolic compile → elaborate) realises, on every
measurement branch, the source's own `Gate` basis-state semantics `applyMat`**, up to branch
scalar and global phase. Proved by transporting `toPPM?_denote` along the structural square
`toPPMSym_elab`. Previously the parametric route had only a *syntactic* correctness statement.
`toPPMSym_elab_magicT` carries the anti-erasure anchor the same way.

⚠ Note: `toPPM?_denote` had **zero consumers** in the repo before this — these are its first
instantiations, so the satisfiability of its side conditions was untested until now.

**The assumptions, and what happened to them.** §1 carries four: (A1) `ctrlFree`,
(A2) `toGate? = some g`, (A3) `opsOK`, (A4) `width ≤ m`. At general `(bits,N,a,ainv)` they stay
hypotheses (`shorArith_paramPPM_denote`) — `toGate?` is partial and there is no ∀-parameter
totality theorem. **At the shipped tuple `(2,3,2,2)` all four are discharged** (measured:
`opsOK = true`, `width = 11 ≤ 40`), giving `shorArith_paramPPM_denote_shipped`: one existential
over `(p, g)` carrying the semantic conclusion inside it — deliberately *not* proved
piecewise, so it cannot be satisfied by different witnesses per conjunct.

⚠ **One thing I could not state as a theorem:** `(groundPPM 2 3 2 2).length = 4998`. It is true
(`#eval`, and `DumpListings` prints it), but `rfl` over 4998 list cells needs `maxRecDepth` far
above default, and raising it to 100 000 **crashed the Lean process** with a stack-buffer overrun
(exit `0xC0000409`). Replaced by `shorArith_paramPPM_really_nonempty`, derived from the new
checked arrow — cheaper, and it holds at every parameter tuple rather than one.

**Build after this work: exit 0, ACCEPTS 15015, REJECTS 9 (the same nine intentional controls),
0 `sorry`, 0 errors.** 20 of the new gates are from these two modules.

---

## 4c. Third session: PPM → surface-code lattice surgery → SYSTEM CALLS

[`Audit/GidneyEkera2021/ParametricPPMSurgery.lean`](FormalRV/Audit/GidneyEkera2021/ParametricPPMSurgery.lean) — 20 theorems. The chain is now closed:

```
Circ (shorArith) --semantics--> PPMProg --compileFlat--> List LSPhase --emit--> SysProg/.sysprog
```

### Local PPM → lattice-surgery correctness (per statement, ∀ routing spec / distance / magic base)

* `measure_block_is_bracketed` — the emitted block is literally
  `request ⨾ merge ⨾ extract d ⨾ split ⨾ release`. A compiler that dropped the `release` (leaking
  routing channels) fails it.
* `measure_runs_d_rounds`, `measure_seam_balanced` — `d` rounds of syndrome extraction per seam;
  every seam opened is closed.
* **`measure_merge_is_nondegenerate`** — a measurement on a non-empty product emits a merge whose
  patch list is non-empty. ⚠ This is the local non-degeneracy `verify_surgery_gadget` lacks (it
  accepts the identity merge). A compiler emitting `merge axis []` everywhere passes the three
  theorems above and fails this one.
* `useT_requests_one_tstate`, `correct_emits_no_seam` — species don't leak; classical frame
  updates cost no surgery, so the seam count is a *measurement* count.

### The three system calls

| syscall | at the surgery level | in the emitted `.sysprog` |
|---|---|---|
| **syndrome extraction / decoding** | `.extract d` per seam | ✅ **1 `decode_syndrome` per `measure`, proved** |
| **T-factory** | `.request` naming `tState` | ❌ **absent, proved** |
| **routing / syndrome-ancilla alloc** | `HelperReq.routingWidth` | ❌ **absent, proved** |

**`surgery_tStates_eq_source_tcount`** is the anchor: the `|T⟩` states the lattice surgery asks the
factory for equal `Gate.tcount g` of the **source** circuit, ∀ routing spec and ∀ distance. The RHS
mentions only the source, so an emitter that dropped, duplicated or invented magic-state
consumption cannot satisfy it.

`emitLayer_decode_matches_merge` / `emit_decode_matches_merge` prove decoding is not forgotten —
structurally, so it holds at the 4998-statement shipped size (and the artifact indeed carries 4998
of each).

### ⚠ The finding that matters most

**`emit_no_magic_syscall` and `emit_no_ancilla_syscall`**: the emitted listing contains *only*
`measure` and `decode_syndrome`. Verified empirically too — `shor_lp_ppm_greedy.sysprog` has
exactly 4998 of each and nothing else.

⇒ **A resource claim read off the listing alone would report ZERO magic states for a program that
consumes 448 of them.** The T-factory and routing demand are real and proved, but they live in the
lattice-surgery column, not in the listing. This is stated as a *field* of the `SurgeryDescent`
certificate (`magicNotInListing`, `ancillaNotInListing`), not as a footnote — a ledger recording
only the good news is the thing this work exists to prevent.

`shorArith_surgery_descends` bundles all of it on `groundPPM 2 3 2 2` — the program the shipped
listings are compiled from — with the same `g` whose `applyMat` the PPM program was proved to
realise. Nothing assumed beyond the existence of `g`, which is exhibited.

---

## 4d. Fourth session: the T-factory syscall IS now in the artifact, and the VM prices it

[`FullSyscallListing.lean`](FormalRV/Audit/GidneyEkera2021/FullSyscallListing.lean) — 7 theorems +
two new listings.

### What was added

`request_magic` — the T-factory call — now appears in the emitted `.sysprog`.
`emitFull_magic_count` proves the count in the **listing** equals the count in the **program**, and
that chains to `surgery_tStates_eq_source_tcount`, so the artifact's magic demand is anchored to the
source circuit's `Gate.tcount`. Emitted and measured: **448 `request_magic` ops, = `tcount g` = 448.**
The gap `emit_no_magic_syscall` documented is closed for the T-factory.

### ⚠ Why `alloc_ancilla` and `route` were NOT added — both blocked, both measured

* **The VM refuses them on every shipped preset.** `alloc_ancilla` → `ZeroDuration: this listing
  allocates ancilla, but the machine declares no allocation cost model (alloc_latency_base is None)`;
  `route` → the same for `routing_latency_base`. Both fields are `None` on `cainxu-lp-d20` **and**
  `ge2021-d27-1factory`. Emitting them yields a listing the VM *faults* on.
* **The frozen compiler forbids it.** `Compile.lean:471`'s `opHold` is keyed on kind alone and its
  own comment says the model "is sound ONLY WHILE the compiler emits neither"; `:70-72` records that
  wiring them "breaks the C1 flagship theorem `schedStmt_syscalls`". `SYSTEM_MODEL_ASSUMPTIONS.md`
  freezes that layer.

⇒ **Syndrome-ancilla allocation and routing are blocked by a missing cost model in the machine, not
by a missing emitter.** Unblocking them needs a preset declaring `alloc_latency_base` /
`routing_latency_base` plus an arity-aware `opHold` — a change to the frozen layer.

### FT-VM run — the actual resource numbers

`shor_fullsyscall_{1factory,28factories}.sysprog`, `groundPPM 2 3 2 2`, surface code d=27:

| quantity | value |
|---|---|
| PPM statements → greedy layers | 4998 → 3276 |
| total cycles | **271 908** |
| events / syscalls | 10 444 / 5 446 |
| `measure` / `decode_syndrome` / `request_magic` | 4998 / 4998 / **448** |
| peak qubits (live logical) | 4 (1) |
| qubit·cycles | 412 592 |
| distinct qubits | 1400 |

**Both 1-factory and 28-factory runs are ACCEPTED.** That is itself the result: at these parameters
the multiplier is **not magic-limited** — 448 magic states spread over 271 908 cycles is one per
~607 cycles, comfortably inside the bank's 135-cycle period.

### The factory check is live on this artifact — verified, not assumed

Isolating the artifact's own 448 `request_magic` ops and re-spacing them:

| spacing | verdict |
|---|---|
| 607 cy (the artifact's own average) | OK |
| 135 cy (exactly the bank period) | OK |
| **134 cy (one cycle under)** | **FAULT `MagicNotReady`** |
| 29 cy (back-to-back) | FAULT `MagicNotReady` |

Sharp at exactly the bank period — so the acceptance above is a real check passing, not a check that
never fires.

---

## 4e. Fifth session: ALL FIVE system calls, and a correction to §4d

### ⚠ Correction

§4d said `alloc_ancilla`/`route` were "blocked by a missing cost model in the machine". **That was
wrong.** The repo already ships `ge2021-d27-routed`, which declares
`routing_latency_base = 27, per_qubit = 3` and `alloc_latency_base = 27, per_qubit = 1`
(`system_params.py`; the numbers are labelled there as the repo's own, not either paper's). And the
`opHold` arity objection binds `Compile.sched`, **not** this emitter — `FullSyscall` computes
absolute timestamps and never consults `opHold` or `stmtSpan`, so the C1 flagship theorem was never
in scope. Both blockers were mine, not the repo's.

### What was actually missing: a machine with BOTH

* `ge2021-d27-routed` — declares the latency models, but inherits the bare surface link
  (100 000 checks/cy) and one factory.
* `ge2021-d27` — the headline 20M-qubit board and its 9 000 000-check link, but routing and
  allocation silent.

So no preset could run a complete-syscall listing on the machine the reported figures are for: on
the first it **overflows the link** (measured: `SyndromeOverflow`, 1 085 448 checks/cy = 1491
patches × 728 = d²−1, 10.9× over), on the second it raises `ZeroDuration`.

**Added `ge2021-d27-routed-board`** — the intersection: headline board, board tiles, physical count
and factory geometry from the paper machine; routing and allocation latencies carried over verbatim
from `ge2021-d27-routed` and labelled as the repo's own.

### The complete-syscall artifact — `shor_syscalls_routed.sysprog`

All five calls now emit: `alloc_ancilla` 1, `route` 4998, `request_magic` 448, `measure` 4998,
`decode_syndrome` 4998. **ACCEPTED on `ge2021-d27-routed-board`.**

| quantity | §4d (magic only) | §4e (all five calls) |
|---|---|---|
| total cycles | 271 908 | **404 448** (+48%, routing + allocation) |
| **peak qubits** | 4 | **1400** |
| **qubit·cycles** | 412 592 | **2 650 608** (6.4×) |
| events / syscalls | 10 444 / 5 446 | 15 443 / 5 446 |
| peak syndrome | — | 5 199 376 checks/cy (58% of the 9M link) |

⇒ **The headline correction: `peak_qubits = 4` was an artifact of not modelling allocation.** With
no `alloc_ancilla` the VM only ever saw the handful of patches touched by ops in flight; declaring
allocation makes all 1400 live patches visible, and qubit·cycles rises 6.4×. A resource figure taken
from the partial listing understated the machine by that factor.

### The two new checks are live on this artifact — verified

| mutation | verdict |
|---|---|
| drop the `alloc_ancilla` prologue | **FAULT `NotAllocated`** |
| drop every `route` | **FAULT `NotColocated`** |
| unmodified | OK |

### Still not modelled, stated plainly

The emitter allocates every patch once in a prologue and never frees one, because `SysOp.consumes`
is left empty. That is right for *data* patches (a merge leaves them intact) and **wrong for the
merge's ancilla**, which is consumed and should be re-allocated. Modelling that would lower the live
patch count and the qubit·cycles figure — so **2 650 608 qubit·cycles is an upper bound**, not a
tight estimate. Closing it means naming each merge's ancilla in `consumes` and allocating per use
instead of in a prologue.

---

## 5. The one thing to do next

**Extend `rots?` conservatively** into `toPPMD?` covering `Rz` / `ctrl(Rz)` / `cif` and the three
release cells, targeting `RotN`/`lowerFlatN` (not `Rot` — `RAngle` has only four constructors and
cannot express a QFT ladder), with:

* `toPPMD?_isSome_of_dFrag` — totality on the certified fragment, **paired with a positive
  trip-count witness** (§2.2 is why);
* `toPPMD?_eq_toPPM?` on `dRev ∧ ctrlFree` — conservativity, on the model of
  `Prims.rotsH?_eq_toGate?`.

⚠ **Do not edit `rots?`.** Its `none`-on-`H` is load-bearing for the eighteen `SoundAt` rules in
`PPMCompile.lean:272-364`, whose reference `Gate` IR has no `H` constructor.

⚠ The recognisers `isMz`/`isMx`/`isMxRz` match **syntactically exact** terms. Any GExpr
normalisation inside the emitter silently drops a cell out of `dFrag`. Emit *before* constant
folding.
