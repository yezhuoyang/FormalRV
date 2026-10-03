# Gidney-2025 (arXiv:2505.15917) — Faithfulness Gap Map

Ground truth = the **executable** reference `Library/2505.15917/source/assets/gen/detailed_example_code.py`
(dispositive), cross-checked against `main.tex`. Produced by a 17-agent adversarial per-layer audit
(each layer audited, then a skeptic tried to refute the finding and hunt missed gaps). This file is the
canonical honest status. Every entry states **value-faithfulness** and **schedule-faithfulness**
separately, and is classified: `PROVEN-UNCONDITIONAL` / `RESTS-ON-NAMED-ASSUMPTION` / `OPEN`.

> A "faithful" claim requires **one syntactic object** that is *both* value-correct *and*
> schedule-faithful, with the resource count on **that same object**. Splitting value onto object A and
> the paper-matching count onto object B is **not** faithful — the gap lives in the bridge.

---

## THE ONE HEADLINE HOLE

**The paper's headline compression mechanism — deferred-measurement uncompute + phaseup phase-fixup — is
not faithfully realized, and it is the single true remaining faithfulness hole above the number theory.**
Concretely, `mx_rz` (X-basis measure + deferred rz), `push_uncompute_info` / `pop_uncompute_info`, and
`del_measure_x` (measurement-based lookup uncompute) appear **only in comments** across the whole
`FormalRV/Audit/Gidney2025/` tree — no `Gate`/`EGate` realizes them. This is deeper than a missing
theorem: the `EGate` algebra has only `EGate.mz` (Z-basis measure-and-reset); the paper's X-basis
deferred-phase primitives are **structurally unrepresentable** in the current gate algebra. Closing this
requires a new modeling primitive, not just a proof.

Consequence: **no single object is both value-correct and schedule-faithful.** The three roles are split:

| Object | Value | Schedule | Count |
|---|---|---|---|
| `gidney2025RealModexp` (RealModexpCircuit) | **FALSE** (self-declared) | fractional-averaged 8-row skeleton, has phaseups | 736,656,750/shot (≈ paper) |
| `ourModexpBranchEGate` / `perPrimeBodyEGate` | correct *modulo assumptions below* | destructive `EGate.mz`, reversible-in-place (NOT deferred) | 69.7e9/shot (raw) |
| `ourModexpBranchEGateGray` (mine) | **none** (no value theorem) | reversible-in-place, ~3× reads | 2.22e9/shot |
| `ourSelectEHModexpFullRevFoldOf` (capstone carrier) | correct *modulo assumptions* | fully reversible re-read twin (NOT deferred) | never counted |

---

## PER-LAYER STATUS

### driver (`approx_modexp`, py 7-98) — **OPEN**
- **OPEN** value↔count↔schedule ride 3 disjoint objects (above).
- **OPEN — constant-body fold.** Both the value fold `perPrimeBodyFullRevFold` and the count fold
  `ourModexpBranchEGate` map a **constant body** `fun _ => …` that **ignores the prime index `i`**.
  `ourReadout` sums *one fixed prime's* coset contribution `P` times. The paper uses per-prime-DISTINCT
  `generators[i]`/`periods[i]`/`lookup*[i]`. So the "value-correct" object computes `P × (one coset)`,
  **not** the RNS/CRT reconstruction `Σ_i residue_i·U_i`. The prime-indexed fold `overPrimesFold` exists
  but its value is an explicit honest-stop (`accumulating_fold_bridge` not closed).
- **OPEN — the CRT/true-modexp bridge.** The circuit's `ourReadout` is **never proven equal** to the true
  `M mod N`. `crt_garner_reconstruction` is proven only as disconnected number theory that *assumes*
  `residue_i = M % p_i`. So driver "value-correctness" rests on named deviation assumptions, not a proof —
  the earlier `valueCorrect: yes` was over-declared.
- **OPEN — final `loop1(|P|)` uncompute + `del_by_equal_to(0)` + final phase-correction sweep
  `qpu.z(loop1_vent[j,Q_k])`** are not built as any sequenced object; `loop1_vent` deferred-phase
  accumulator absent.
- **RESTS-ON-NAMED-ASSUMPTION — scatter mask (Assumption 2).** Honest: `ourWeldedUniformState_clean` sums
  over the mask band with `hmask`/`hfa`/`hfb`/`hdist` carried as explicit named hypotheses. But note the
  masked-period *state prep* is structurally absent (no scatter gate); Assumption 2 is a postulated
  marginal inequality.

### loop1 (py 101-125) — **OPEN**
- **OPEN — venting/deferred-phase absent.** `contigWindowAddStep` is a plain lookup-add; the phase-blind
  `Nat→Bool` semantics structurally cannot carry the `venting_into` CZ. Value, resource, and coherent
  loop1 objects all drop the vent+final-phaseup sweep.
- **CORRECTION (repo's favor):** the deferred-vent coherence `SharedReleasePerfectClear` **is** discharged
  (`sharedReleasePerfectClear_holds`, kernel-clean) and a proven single-√-phaseup vent uncompute
  (`sharedWordRelease`) exists — but it is **layout-incompatible** with `contigWindowAddStep` (repo's own
  honest-stop, `Loop4WindowCohChannel.lean:35-39`) and is **never wired into any loop1 object**; loop1
  coherence falls back to the schedule-unfaithful Bennett double-read.
- Resource side matches the paper's own tally (loop1 phaseup count = 0); the final vent sweep is an
  |P|-independent one-off the paper also doesn't itemize → minor there.

### loop2 (py 128-153) — **RESTS-ON-NAMED-ASSUMPTION**
- `rowLoop2Contig` is **one object** that is both value-correct (`contigCompressStep_val → compressReg_mod`,
  kernel-clean; the old "HONEST STOP" docstring is **stale** — closed in `RealModexpLoop12Compose`) and
  schedule-faithful (in-place subtract + gated add-back). Best layer in the pipeline.
- **NAMED CAVEAT — `ghz_lookup`.** The paper's `ghz_lookup` add-back is a measurement-based lattice-surgery
  Z-split gadget that the paper **explicitly does not count**. The repo realizes it as a full reversible
  Cuccaro adder and **counts it at full adder cost** (`14·n` T/step) — a value-faithful but
  schedule-divergent realization and a (conservative) resource **over-count** with no acknowledgment.

### loop3 (py 156-210) — **OPEN**  ← the hard core
- **OPEN — value and cost on different objects.** The only axiom-clean value proof
  `rowLoop3QuantumModP_value_E` rides `rowLoop3QuantumModPE`, whose T-count is the **expensive full-linear
  `2^(2·w3)` read**. The cheap `rowLoop3QuantumModPEGray` has **no value theorem** (capstone transport
  admitted "mapped, not built").
- **OPEN — reversible 2-pass in-place multiply, not deferred-measurement uncompute.** `measExpWindowModPInPlaceOf`
  = fwd-pass ; accYSwap ; inverse-clear-pass (~2× reads); unloop3 does 4 reads/step. Paper does single-pass
  with `mx_rz` deferral. ~3× reads.
- **OPEN — `ghz_lookup(modulus)` conditional add-back absent** (realized as `modNReduceFlag`+`regCompareXor`
  reversible compare-subtract; the inner step ADDs, paper SUBTRACTs).
- **OPEN — startup direct lookup** (skip first 2 windows, `2·w3a` address) not modeled in the value object
  (uniform `List.range` fold instead).
- A **third** loop3 family (`RealModexpCircuit.rowLoop3Startup/Body/…`) is schedule-*shaped* (startup split +
  phaseups) but **value-empty** (tcount-only) — reinforces "no single faithful object."

### loop4 (py 213-247) — **OPEN**
- **OPEN — no object has residue-selected value + amortized runway count.** Value on `rowLoop4Contig`/
  `rowLoop4ModN` (per-window reduce / exact mod-N); the 3/5/2 count on `loop4CosetPair` whose value is
  **residue-INDEPENDENT** (const-adds keyed on window index, lookups framed off `Q_acc`).
- **OPEN — `mx_rz` wraparound-phase-fixup** on the value object absent; but **narrowed**:
  `contigLookupSubStepCoh_channel` (`Loop4WindowCohChannel`) *does* unify the residue-dependent coset
  subtract with the X-basis `mx_rz`+`borrowPhaseU` comparison-Z reduce phase on a superposition
  (`#verify_clean`) — the closest thing to paper-faithful — but carries **no phaseup**, uses a per-window
  (not amortized-pair) reduce, and counts on a different object.
- **NAMED/COUNT — Berry phaseup `qpu.z(table.vent)`** is a **phase-inert identity** on `applyNat`
  (`phaseupSkeleton_restore`); real phase only on a value-less `phaseup BaseUCom`. Never composed onto a
  loop4 value/count body.

### unloop3 (py 250-329) — **OPEN**
- **OPEN — `del_measure_x` terminal measurement-uncompute + `pop_uncompute_info` + `phase_corrections_for_mx`
  absent.** `unloop3Contig := Gate.reverse(rowLoop3Rev)` reverses all rounds uniformly. The paper's unloop3
  is **not** the arithmetic inverse of loop3 — it applies load-bearing deferred `qpu.z`/`cz`/comparison
  phases (they cancel the `mx_rz` kickback). The reversible twin is value-correct *only because it avoids
  the measurements entirely*.
- **OPEN — Gray count rides an object with no stage/branch value proof** (only the read-level bridge is
  proven; `ModexpBranchResourceGray` is a leaf with no importers, ~3.13× the paper's per-shot count).

### unloop2 (py 332-355) — **RESTS-ON-NAMED-ASSUMPTION**
- `unloop2Contig := reverse(loop2)` is value-and-logical-schedule faithful, round-trip proven kernel-clean.
- Same `ghz_lookup` over-count caveat as loop2 (full adder for a paper-uncounted op).

### outer algorithm (EH + QFT + shots + Assumptions) — **OPEN** (recovery sub-layer RESTS-ON-NAMED-ASSUMPTION)
- **OPEN — semiclassical/deferred QFT never welded.** The paper's `n-1` adaptive phase-gradient inverse QFT
  is proven **orphaned** (`SemiClassicalTwoRegIQFT`, kernel-clean, but at base 0, never imported by any
  Gidney2025/CFS file). The success capstones ride the **coherent** `ehTwoRegIQFTmid` (quadratic controlled
  phase). Swapping in the semiclassical QFT requires transporting the Born-marginal identity onto
  `ehPeriodFindingCircuitBR` at the `eBase` offset — the unbuilt bridge.
- **OPEN — masked-period state prep structurally absent** (no scatter gate; Assumption 2 = postulated
  marginal inequality).
- **RESTS-ON-NAMED-ASSUMPTION — the classical EH recovery** (`ekera_recover_actual`/`ekera_factor`) is
  value+schedule faithful and proven; per-run quantum success is a **named obligation** (`good_prob_obl`).
  Strong capstone ceiling = named `hnw` (EHNoWrap) + `hA2` (Assumption 2), matching the paper's boxed
  Assumption 1 + Assumption 2. No `sorry`/`admit`/`native_decide` in the chain.

---

## WHAT IS FAITHFUL / HONESTLY-NAMED (not holes)
- CRT/Garner number theory; classical EH recovery + factoring; expected-shots law (kernel-clean).
- Assumption 1 (CRT coprime) and Assumption 2 (masked period) carried as **named** hypotheses throughout.
- loop2/unloop2 in-place division (one faithful object each), modulo the paper-uncounted `ghz_lookup` cost.
- The Gray/Babbush lookup **re-count** number (2.22e9/shot) is correct *for its object*; its 3.13× gap over
  the paper is the deferred-measurement schedule, documented.

## STALE OVER-CLAIMS CORRECTED BY THIS AUDIT
- `RealModexpUnloop3Contig` header calls itself "PAPER-FAITHFUL reverse … measured uncompute" — it is a
  **reversible Bennett re-read reverse**, schedule-unfaithful. (Docstring must be corrected.)
- `RealModexpLoop2Contig:66-77` "one remaining seam" — **closed** (stale).
- `Loop1PaperFaithfulGap` item 2 calls `SharedReleasePerfectClear` unproved — **discharged** (stale).

## HONEST BOTTOM LINE
Everything from the RNS/CRT value and the number theory **up to** the modexp is faithful or honestly-named
by a *paper* assumption. The **one** genuine remaining engineering hole is the paper's
deferred-measurement + phaseup compression schedule (loop3/loop4/unloop3/loop1-vent + the semiclassical
QFT weld), which is currently **unrepresentable** in the gate algebra and split across correctness-vs-count
objects. **No guarantee is made that this list is exhaustive** — it is a disclosure of every gap found by an
adversarial audit; the value of the map is completeness of disclosure, not a promise of finality.
