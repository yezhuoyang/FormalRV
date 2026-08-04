# Review handoff — what changed, what to attack

**Round 3.** Round-2 findings N1–N6 are addressed below; §7 records them.

⚠ **This document is a CLAIM SET, not a set of facts.** Everything below is checkable with the
commands in §6, and the previous round's lesson was that my own summaries were the least reliable
part of the artifact. Three headline numbers went stale *during* an audit, and two "fixes" I
described had not landed. Verify before trusting.

**Entry points:** `SYSTEM_MODEL_ASSUMPTIONS.md` (claims/evidence/assumptions — the contract) and
`SYSTEM_LAYER_DESIGN.md` (what the thing is and how it works).

---

## 1. Scope of the round

Round 1 raised **32 numbered items** (A1–A8 soundness, B1–B8 vacuous/dead/stale, C1–C6 system
model, D1–D4 non-optimal, E1–E6 generality). All 32 are addressed. Two adversarial audits were then
run against my own fixes and raised **19 further problems**, also addressed.

Of the 32: **26 fixed in code**, **4 stated as limitations** (E4 parallelism, E6 transport, D3's
routing geometry, D4's alloc/free), **2 refuted as stale** (D1's "29% padding" — measured 0% at the
shipped bank size; part of B4).

---

## 2. Genuine soundness defects found and fixed

These are the ones that mattered. Each was **reproduced before fixing** and is now a regression.

| # | Defect | Direction |
|---|---|---|
| A1 | `_check_reaction_symbolic` compared only pairs within a syntactic wire class, so the summarizer accepted schedules the expander rejected | fast engine **permissive** |
| — | **`_supply_group` counted SITES, not EVENTS.** A period-0 loop whose start does not mention the loop variable puts every trip at one instant, so `n` simultaneous magic consumers counted as one: summarizer `OK`, expander `MagicNotReady` | fast engine **permissive** |
| — | A loop variable **shadowing** an enclosing one collapsed the `Domain` (keyed by name); the summarizer returned `events = 0` for a 3-event program | silent **under-count** |
| A5 | `seq` shifted its successor by `spanE`, but a nested loop emits the **larger** `spanCapAll` period — so a statement after a nested loop was placed *inside* it | latent under-shift |
| A7 | Listings recorded nothing about the `d`/`react`/`F` their literals were computed at; a d=27 schedule was priced as a d=51 schedule | undetected reuse |
| A8 | Factory **membership** was never checked. `factory=999` passed both engines, and every shipped listing named `factory=0..7` on a **one-factory** bank | undetected |
| — | `adaptive=0` — one engine read the **value**, the other only the **presence** of the key | engines disagreed |
| — | `free_names` never scanned operands, so `adaptive=ZZ` unbound silently **switched the reaction check off** | check disabled |
| — | `decode_syndrome` parsed with no `rounds=`, retiring accumulated rounds unchallenged | check disabled |
| E2 | `MergeTooShort` read `distance`, hard-coding lattice surgery as a universal law — it rejected **Cain–Xu 2026's shipped, costed architecture** (`τ_s ≈ 2d_p/3`) as unsound | **false rejection** |
| E3 | `physicalQubits` multiplied a per-logical cost; a block code is allocated whole. On Cain–Xu's [[1122,148]] this under-charged by 28.7% | **under-count** |

Two crashes: `f"{None:,}"` in `diagnose.py` took the reporting layer down on the first machine
declaring no reaction — and an **identical crash 28 lines away** survived that fix (942 of 5,722
fuzzed machines; reproduces end-to-end through the CLI, which prints "OK no resource fault" and
*then* exits 1).

`FactoryStarved` was **deleted**: once membership and no-double-booking are both enforced,
concurrent requests carry distinct indices from a set of size `F`, so exceeding `F` is unreachable.
A check that cannot fire is a claim, not a check.

---

## 3. Claims of mine that were wrong, and are corrected

Listed because a reviewer should know which way my errors ran — **every one flattered the artifact**.

- **"reproduces GE2021's `estimate_costs.py` exactly"** — it compared hand-entered constants, one
  row literally `X == X`. It now **runs** the script (0.4 s) and agrees on all 8 board terms.
- **"no `native_decide` anywhere in the System layer"** — false by one grep. **63** real uses
  remain across five named files, and `Compile/QECScheduleToSystem.lean` (6 of them) is on the
  QEC→System path, not legacy.
- **"1574 agree / 0 mismatch"** — 1431 of those compared a single fault-kind *string*. The
  arithmetic evidence was ~10× smaller than the headline implied.
- **"d = 51 is 3.0× over"** — does **not** survive a per-area reading of the classical hardware
  (8.86 µs, *under* the assumed 10). Also the fixed-hardware crossing is d=36, not d=51.
- **"conservative distillation"** — the code implements the **mean** rate `⌈period/p⌉`, not the
  pessimistic `period·⌈1/p⌉`. A mean-rate model is *optimistic* relative to the gloss.
- **reaction floor "34.5 days"** — that is per-|T⟩; one CCZ is eight of them, so the comparable
  figure against GE2021 is **4.3 days**. Quoting the larger beside "their 5.05 h" mixed an
  algorithmic gap with an 8× lowering artifact.
- **`volume/throughput` "a lower bound, the honest direction"** — backwards for a streaming decoder
  (0.16× at d=27). The discipline-independent statement is the streaming threshold, **d = 68**.
- **"38% under-count"** on the LDPC fix — 28.7%; I compared against the *old* truncating `n/k`.
- **"14 theorems / 534 ACCEPTS"** and every count in §4 — regenerated after the last change; do not
  mix with figures quoted earlier in the session.
- **`peak_decoder_backlog`** was a hardcoded `0` in **both** engines, reported as measured — so
  difftest's field-by-field agreement certified a constant. Removed.
- **`transit_ns`** was declared, documented as kept separate "so it cannot hide inside a headline",
  and then dropped from the headline. d=27 is **4.72 µs**, not 4.52.

---

## 4. Current state

| | |
|---|---|
| pytest | **235 passed** — 47 in the parametric fault table (the prior 188 touched only the legacy engine) |
| difftest | three modes — `any` (deep/symbolic), `late` (reaches the tail), `late-symbolic` (both) — **0 MISMATCH** in all |
| ⚠ coverage | **uneven, read the per-kind histogram not the total**: `ReactionViolation` gets 2 in 2,000 `any` and 0 in 25,000 `late`; `late`'s 7,310 field-by-field are all **constant-index** programs |
| Lean | **534 `#verify_clean` ACCEPTS, 0 errors**; 14 theorems in `Compile.lean` |
| crosschecks | `crosscheck_scale`, `crosscheck_shor`, `roundtrip`, `check_layering` all exit 0 |
| fault kinds | **21**, all documented, all with directed regressions |
| presets | 6, including **one non-surface** machine (`cainxu-lp-d20`) |
| listings | 9, all carrying `# schedule d=… react=… factories=…` provenance |

⚠ **`--shapes late` exists because one generator cannot cover the fault table.** Checks run
alias → conflict → board → distance → syndrome → reaction → magic → factory/routing, and early
checks mask later ones: `RoutingCongestion` fired **zero** times in 2,000 `any` cases. That masking
is not cosmetic — it is what hid the `MagicNotReady` disagreement above.

---

## 5. What is still open — attack these

1. **Four of five seams under `sched_period_dominates`** (one closed by `emitSpan`). The
   load-bearing one: `spanE` has **zero references outside `System/Compile.lean`**, so the step from
   "period ≥ span" to conflict-freedom is prose, not composition.
2. **`board_plant_multiple = 1`** — the 89× classical-service finding rests on equating a per-merge
   decoder rate with a board-wide one. Now *declared*; still an assumption.
3. **`patches_per_merge = 2`** — ours, not either paper's, and it excludes the highway tile its own
   comment names. At 3 every reaction figure moves ~1.5×.
4. **`request_magic` is self-decoding** — a modelling choice, not a derivation. Every shipped
   listing is `request_magic`, so if it should carry a decode obligation the figures change.
5. **The backlog and rate models contradict each other** — `DecodeOverdue` cannot fire on an idle
   patch that the syndrome rate is nevertheless charging.
6. **The compiled block names one data wire; the hand-written one names three** — 10,242 vs 10,247
   distinct sites, and the reaction check relates different pairs of blocks in each.
7. **Generality**: parallelism priced only by the expander at scale; no transport/connectivity
   model; routing is a count, not a geometry; no alloc/free.
8. **Semantics remain out of scope.** Nothing here shows the program computes `aˣ mod N`.

---

## 6. Reproducing

```
lake build FormalRV.System.Compile              # 14 theorems, #verify_clean
lake env lean --run scripts/DumpListings.lean   # emit the listings from shorI
python -m ftq_vm.backend.crosscheck_scale       # both engines + a LIVE run of estimate_costs.py
python -m ftq_vm.backend.crosscheck_shor        # VM vs the Lean figures
python -m ftq_vm.backend.roundtrip              # Lean prints -> parser -> VM
python -m ftq_vm.backend.difftest --cases 2000
python -m ftq_vm.backend.difftest --shapes late --cases 25000
python -m pytest ftq_vm/backend/tests -q
python scripts/check_layering.py
```

⚠ **Pin a commit before quoting any figure.** Three headline numbers went stale mid-audit last
round; the figures in §4 were regenerated together after the final code change.


---

## 7. Round-2 findings (N1–N6), addressed

| | finding | outcome |
|---|---|---|
| **N1** | qLDPC syndrome charged **per logical qubit** while space was charged per block — **139× under** at one logical qubit used, non-monotone, in the quantity the 89× finding is built from | **FIXED** — `checks_for` mirrors `physical_for` and reads a **declared** `checks_per_block`; exact (1.000×) at every fill level, surface presets unchanged. ⚠ My first attempt reconstructed it as `k × checks_per_round`, which inverts a ceiling and over-charged 6% — the same shape as the `⌈135/28⌉×28` factory-latency error |
| — | *(found while probing N6)* the summarizer **ignored `factory_capacity`**: a warm start above the cap gave summarizer `OK`, expander `MagicNotReady` — **a third real MISMATCH** | **FIXED** — refuses; `difftest` now generates a capacity |
| **N2** | `--shapes late` contains **no symbolic index expressions at all**, so its 7,310 field-by-field agreements are on constant-index single-wire programs and never touch the RSA-critical arithmetic | **FIXED** — `--shapes late-symbolic` added: 489 field-by-field on affine programs, 0 mismatch |
| **N3** | fault-kind coverage very uneven; `ReactionViolation` gets 2 in 2,000 and 0 in 25,000 | **STATED** — §4 now carries both splits and says to read the histogram, not the total. ⚠ two specifics were wrong: `AliasedSites` (423) and `BoardOverflow` (296) *do* appear in `any` |
| **N4** | `RoutingCongestion` cannot fire on any shipped listing (none contains `transit`) | **STATED** beside A7's caveat — tested, but no reported figure depends on it |
| **N5** | compiled vs hand-written differ by **1.92× on the occupancy integral**, not 5 tiles; docs inconsistent about which is authoritative | **STATED** — §1 now names the split: hand-written is the authority for figures, compiled for the compiler theorems |
| **N6** | `FactoryConflict` guards the consumer's 29-cycle hold, not the 135-cycle delivery period | **SCOPED** — deliberately not tightened; two rate models of one quantity is how the 894× decoder confusion happened. The ledger is the rate authority; the check now says so |
| §3 | `native_decide` count 64 → **63**, and `Compile/QECScheduleToSystem.lean` is not legacy | **CORRECTED** — all five files named individually |

**Standing lesson from N1 and N4**: both are *"the repair landed on one of the two places the
quantity is computed"*. That is now a grep discipline — after fixing a quantity, grep for every
site that computes it, not just the one that motivated the fix.
