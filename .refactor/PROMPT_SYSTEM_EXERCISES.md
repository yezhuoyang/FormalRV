# PROMPT — close the specs of `FormalRV/System/Exercises/*.sysprog`

**Your job:** prove the `spec { … }` line of every listing in
`FormalRV/System/Exercises/`. Use ONE canonical proof path. Reuse the proved rows in
`FormalRV/QParamSpec/Corpus/` rather than re-deriving semantics.

---

## 0. READ THIS FIRST — THREE VACUITY TRAPS, CHECK BEFORE PROVING ANYTHING

The previous session's most expensive mistake was building machinery toward a target it had not
opened. Do not repeat it. **Measure these three before writing a line of Lean.**

### (a) `overlap: 0` may make eight of the nine specs uninteresting

`SysSpec.overlap`'s own docstring (`QParamSpecSys/Spec.lean:698`) says:

> ⚠⚠ THE COMPANION. `0` ⇒ the schedule is serial and every peak above is a maximum over ONE
> instruction; the columns are true and they are about nothing interesting.

**Measured, 2026-08-25:**

| listing | overlap |
|---|---|
| `01_primer` | 0 |
| `10_DJ` | 0 |
| `20_Grover` | 0 |
| `30_MeasAdder` | 0 |
| `90_PhysExtraction_d3` | 0 |
| `95_ParallelExtraction_d3` | **0** ⚠ |
| `96_ParallelMagic_d3` | **8** |
| `ex_DJ` | 0 |
| `ex_MeasAdder` | 0 |

⚠ **`95_ParallelExtraction_d3` declares `overlap: 0` despite its name.** Either the listing is
serial and misnamed, or the overlap computation is wrong. `Pins.lean` proves
`parallel_peak_decoders_is_four` about `parSys` — reconcile that with `overlap: 0` **before**
trusting either. This is the single highest-value thing to check first.

### (b) `renderSpec` may make the declaration circular

`QParamSpecSys/Spec.lean:951` — *"Render the computed `spec` line, so a listing's declaration is
DERIVED from its own parse."* **If the `spec { … }` lines in `System/Exercises/` were emitted by
`renderSpec`, then proving them is circular and proves nothing.** Find out: check the emitter
(`scripts/emit_sysprog_from_qec.py`, `scripts/FillSysResource.lean`) and whether the lines are
hand-authored claims or generated output. Say which in your first report.

### (c) There is no declared-vs-computed checker

Grep found **no** `specSysOK` / `sysSpecOK` / `specMatches` in `QParamSpecSys/`. `specPPMCostOK`
exists for the PPM layer; the System layer appears to have `specOf`/`specOfFile`/`renderSpec` and
`#guard`s, but no `Prop`-level obligation. **If so, writing that obligation is task one**, and it
must compare the file's PARSED declaration against `specOfFile`, not against a recomputation.

---

## 1. THE CANONICAL PROOF PATH — IT ALREADY EXISTS AND WORKS

`FormalRV/QParamSpecSys/Pins.lean:713–745` is the template. Four theorems, all `#verify_clean`:

```lean
set_option maxRecDepth 8000000 in
set_option maxHeartbeats 4000000 in
theorem magic_peak_is_four :
    (specOf 3 magSys.env (resolved magSys)).peakMagic = 4 := by decide +kernel
```

★★ **`decide +kernel` IS THE TACTIC.** Plain `decide` and `rfl` both fail on this layer's
computations — the previous session burned iterations discovering that on the PPM cost walk
(`lowerAt` goes through recursion the kernel will not reduce). `decide +kernel` with the two
`set_option`s above is what `Pins.lean` uses and it works on real emitted text.

⚠⚠ **`native_decide` IS BANNED IN THIS TREE.** Do not reach for it, least of all on a defect claim.

★ `Pins.lean` also shows the shape of a *good* pin set: `magic_fits_the_bank` (a positive) beside
`magic_does_not_fit_one_factory` (**a refusal**). Its own note: *"A fit-check that has only ever
been seen to SUCCEED is indistinguishable from one that cannot fail."* Ship a refusal per claim.

---

## 2. USING `QParamSpec/Corpus` — WHAT IT CAN AND CANNOT GIVE YOU

The Corpus holds **proved `.prog` semantic rows**. Examples that are closed and axiom-clean:

- `Corpus/Primer/Proof.lean:1424` `hLayer_correct` — `n` Hadamards on one wire, `H² = I`, with
  `hLayer_row_is_satisfiable` beside it.
- `Corpus/Primer/Proof.lean:~1971` `mz_correct` — measure-and-reset, via `zeroAt_mzInto_cell`.
- `Corpus/Small/` rungs 1–5 (`90`–`94`), all closed.

⚠ **BUT THE SYSTEM SPECS ARE SCHEDULING CLAIMS, NOT SEMANTIC ONES** — `bandwidth_bits_us`,
`runtime_us`, `peak_qubits`, `peak_width`, `peak_decoders`, `peak_factories`, `peak_routes`,
`overlap`. A proved `specTriple` does **not** discharge any of them. Two honest uses:

1. **As the semantic half of a layered claim**, if you state one: "this listing implements the
   Corpus row AND costs this much." The transport driver for `.prog → .qppm` is
   `FormalRV/PPM/Proofs/TransportDriver.lean` (see §3).
2. **As the pattern**: `specTriple_of_conjugation`, `underBinders_mp1/mp2`, and the
   `*_is_satisfiable` companion idiom transfer directly.

Decide which you are doing and say so. Do not let a semantic citation stand in for a resource proof.

---

## 3. WHAT THE PREVIOUS SESSION BUILT (PPM layer) — AND ITS STATE

All under `FormalRV/PPM/Proofs/`, all axiom-clean, no `sorry`:

| file | what it gives you |
|---|---|
| `TransportDriver.lean` | `.prog` spec + compilation fact ⇒ `.qppm` obligation. Both binder cases; subsumes `ExactLowering`'s driver with one hypothesis fewer |
| `MeasBridge.lean` | measuring through a clean fresh ancilla = measuring directly; `CleanAt` is an INVARIANT (`cleanAt_meas_preserved`), so chains compose |
| `PauliProjectors.lean` | `SAInv` calculus at `Fin (2^dim)`; single-qubit AND product axes are one theorem; CX conjugation/commutation; the two-rung ladder and its collapse |
| `QuarterRotLift.lean` | the `Fin 4` branch theorems ARE the general projectors; vector→channel; `Z,X,Z = H`; `S·H\|0⟩ = \|Y+⟩` |
| `JunkChannel.lean` | `mixOn` — the junk channel EXHIBITED, `ResourceLocal` discharged |
| `SmallPauli` / `SmallProgSpecs` / `PrimerMz` | six closed `.qppm` units: rungs 1–5 and `mz` (primer + DJ) |

**Closed:** 6 `.qppm` units. **Not closed:** every rotation gadget. One step is missing — the
`Com`-level channel identity — and two drafts of it are parked in the session scratchpad
(`PauliProjectors.s13s14.lean`, containing `c_eval_two_embed` which DID verify, and
`ladder2_channel` which did not). `hLayerCollapsed` in `10_DJ.qppm` is the best next target there:
its `.prog` triple is already proved, so only the bridge and a loop induction remain.

⚠ **A DESIGN FLAW I INTRODUCED, NOW FLAGGED IN THE FILE:** `TransportDriver.tripleBody` is a
hand-written COPY of `specTriple`'s arms pinned by `specTriple_eq := rfl`. When another session
changed the `none` arm to `satisfiesKetStab`, that `rfl` broke and they had to repair it. A census
of *callers* does not find a `:= rfl` twin. **If you touch `specTriple`, change `tripleBody` too**
— or better, replace it with something derived rather than duplicated.

---

## 4. PROCESS RULES — EARNED THE HARD WAY THIS SESSION

1. **OPEN THE FILE BEFORE BUILDING TOWARD IT.** I proved rotation machinery for many turns, then
   found `ex_*.qppm` specs are resource-only and `10_DJ.qppm`'s are semantic. Survey first.
2. **FIT AT ≥3 POINTS, NEVER AT A SYMMETRIC ONE.** Three resource defects in this tree agreed with
   the truth at exactly one point — `cst = 2ⁿ−1` twice, `n = 1` once (`ex_DJ`'s `meas` line is
   **false for n ≥ 2**: declared `19n+6`, counted `13n+12`; see `PPM/Proofs/ExDJResource.lean`).
3. **OTHER SESSIONS EDIT THIS TREE CONCURRENTLY.** Builds go transiently red, oleans vanish
   mid-build, and a concurrent `git add .` **will** sweep your uncommitted work into someone else's
   commit (it swept mine once — the §10 lemmas are under `39023d1e`). Commit verified work
   immediately; park unverified work in the scratchpad and revert.
4. **`git log -3` BEFORE BLAMING YOURSELF** when the build breaks.
5. **CRLF FILES SILENTLY DEFEAT `\n` PATTERNS.** A Python replacement that no-ops reads exactly
   like a failed proof. Detect the line ending, or assert the edit landed.
6. **A `.prog`/`.sysprog` EDIT DOES NOT INVALIDATE THE OLEAN** — touch the parsing module.
7. **`grep -c` RETURNS EXIT 1 ON ZERO MATCHES** and will break an `&&` chain — it silently skipped
   a commit for me.
8. **NEVER SHIP A TRIVIALLY-TRUE LEMMA AS CONTENT.** I wrote one (`… ∨ True`, proved by
   `Or.inr trivial`) and caught it before committing. It would have passed `#print axioms` clean.

---

## 5. FIRST THREE MOVES

1. **Resolve trap (a)**: reconcile `95_ParallelExtraction_d3`'s `overlap: 0` with
   `Pins.lean`'s `parallel_peak_decoders_is_four`. One of them is wrong, and which one decides
   whether eight of nine specs are worth proving.
2. **Resolve trap (b)**: are the `spec { … }` lines authored or `renderSpec`-generated? If
   generated, say so loudly — the obligation is circular and the task changes shape.
3. **Write the obligation** (trap (c)) as a `Prop` comparing the file's PARSED declaration to
   `specOfFile`, then discharge `96_ParallelMagic_d3` first — it is the ONLY listing with
   `overlap ≠ 0`, so it is the only one whose peaks are about a real schedule, and `Pins.lean`
   already proves two of its columns.

Ship a refusal alongside every positive. Report what you measured, not what you expect.
