# Skeptic's check of the proto VM (2026-10-05)

Scope: `proto/vm/resource_vm.ml` (sha1 f041c1e1…, binary `bin/vm_f6f.exe` = `vm/_build/default/resource_vm.exe`,
sha1 18f7ca2e…) against the owner's base `vm-merged-20261004/resource_vm.ml` (sha1 c6dc5521…). I tried to make
the proto VM admit listings whose real execution overruns a capacity, breaks a dependence or runs past a declared
span. Every listing, script and output is in `vm/proto_check/` (`t/`, `out/`, `runs/`, `fix/`).

User decision these refinements rest on: "2026-10-04, user (formalrv-71 session): every GE2021 result must pass the
independent resource VM; VM changes only as general, sound refinements; syndrome rounds inside a patch are unrouted,
only gates between patches are routed".

## Verdict in one line

**One unsound rule: F4's sum memo ignores pins.** A listing that really overruns the program runtime and has a real
qubit conflict is RESOURCE_VALIDATED. It does not affect GE2021 (GE2021 never sets a pin), and a one-line fix exists
(tested below). Every other refinement held against every adversarial listing I wrote.

## 1. The unsound case: F4 sum memo under bounded-table pins

**Rule.** `seval`, `Sum`: when the closed form fails and the bound is numeric, the term-by-term value is stored in
`sum_memo` under the key (expression, values of its free variables). In the bounded-table step check (`fit`, the
`for … step S` branch where S reads a universally bounded table), the body is walked once per value of the table
part, with that part *pinned* (`pins`). A `Σ` whose body contains the pinned expression gets a value that depends
on the pin, but the key does not record pins. The first pin's value is stored; every later pin, and the unpinned
`every` walk that follows, read it back.

**Listing** (`t/f4_pin_busy.sysprog`, inputs `t/pin.inputs`: `Tb=bound[1,0,63]`, plus fixed tables `Start` and `Step`
of 65 entries; `Step[Start[i]]/1000` is 0 and only stops the closed form):

```
program[data: 4, ancilla: 0, c: 0, syndrome: 0]:
  for 0 <= u < 3 step 200 + Tb[0] ns:
    @(Σ i < 65 . Step[Start[i]]/1000 + 2*(200 + Tb[0]))/65 - 250 ns  H  data[0]
  @810 ns  H  data[0]
```

At `Tb[0] = v` a trip's H runs over `[150 + 2v, 175 + 2v)` after the trip's start, and trips start every `200 + v`.
At `v = 63` the third trip's H runs over `[802, 827)`, which overlaps the H at 810 on the same qubit. The trips also
overrun their declared step for every `v > 25`.

| Listing | merged base | proto (`vm_f6f`) | real execution at Tb[0] = 63 |
|---|---|---|---|
| `f4_pin_busy` | NONUNIFORM_LOOP (refused) | **RESOURCE_VALIDATED**, runtime bound 835 ns | QUBIT_BUSY until 827 ns |
| `f4_pin_runtime` (`spec program` runtime 750 ns, no H at 810) | NONUNIFORM_LOOP | **RESOURCE_VALIDATED**, runtime bound 701 ns | runs to 827 ns > 750 |
| `f4_pin_neg` (runtime 10^6 ns) | NONUNIFORM_LOOP | **RESOURCE_VALIDATED**, runtime bound 701 ns | each trip runs 301 ns against its 263 ns step; the last ends at 827 |
| `f4_pin_neg64` (64 terms: direct path, no memo) | NONUNIFORM_LOOP | NONUNIFORM_LOOP | |
| `f4_pin_nosum` (the same timestamp without `Σ`) | NONUNIFORM_LOOP | NONUNIFORM_LOOP | |

The "real execution" column is checked independently: the hand-unrolled listings at `v = 63`
(`t/f4_pin_busy_v63.sysprog`, `t/f4_pin_runtime_v63.sysprog`) are refused by the merged VM, the proto VM and the
Python strict interpreter `ftq_vm.sysprog.execute` (QUBIT_BUSY until 827 ns; program runtime 827 > 750 ns).
The 64-term control shows that the memo is the cause: the direct path (at most 64 terms) does not store.

**Fix (tested).** Neither read nor write the memo while pins are active:

```ocaml
let key = if !pins <> [] then None else sum_memo_key env whole in
```

`proto_check/fix/resource_vm.ml` is `proto/vm/resource_vm.ml` with only this line changed (`vm_fix.exe`, sha1
bcdea677…). It refuses all five `f4_pin_*` listings. On the corpus it is byte-identical to the merged VM in all three
modes (591/591 each, `out/regress_merged_vs_fix.log`). The targeted tests pass 48/48 (`out/targeted_fix.log`).
A stored value can only depend on pins if it was computed under pins. A value stored without pins reads no bounded
table, because an unpinned bounded read refuses, so it does not depend on pins. Skipping the memo under pins is
therefore enough.

**GE2021 is not affected.** Pins are set only in `fit` (one site, `pins:=values @ saved`), which runs only for a
`for … step` loop whose step or trip count reads a universally bounded table. GE2021's listing has 6 step loops and
none of them reads `T` or `Tbar` (`grep '^ *for .* step ' v2/ge.sysprog`). So the validated GE2021 result does not
rest on this defect, and the fixed VM walks GE2021 exactly as `vm_f6f` does.

## 2. The patch applies, and nothing is tailored

- `patch -p1 < PATCH.diff` applied to a fresh copy of `vm-merged-20261004/resource_vm.ml` (sha1 c6dc5521…, equal to
  `BASES.txt` and to `proto/base/`). The result is byte-identical to `proto/vm/resource_vm.ml` (sha1 f041c1e1…)
  (`proto_check/apply/`). `symsum.ml`, `dune` and `dune-project` are unchanged.
- The diff names no gadget, listing or paper; "GE2021" appears only in the quoted user decision. The defaults
  (`FORMALRV_VM_STAIRCASE_GROUPS` 4096, `FORMALRV_VM_CACHE_LIMIT` 4000, `FORMALRV_VM_SUM_TERMS` 4·10^8, the 10^6-point
  enumeration of F5) are general limits. Each rule is triggered by a structural condition, never by a name.
- The owner's constraints (`OWNER_NOTES_0e.md`) are kept:
  - F1 adds events only and changes no summary's `busy`.
  - F3 covers `maintenance.<phase>`, `maintenance@<Code>` and `maintenance@<Code>.<phase>`, which my tests below
    exercise.
  - `profile_failed` and `param_failures` are untouched. F6.3 drops successful entries only. F6.2 changes
    `param_excluded`, which can only send a call to the exact walk.

## 3. Adversarial listings per refinement (all must refuse a real violation; each has an admitted control)

| Refinement | What I tried | Result |
|---|---|---|
| F1 staircase | `fuzz_calls.py` (seeds 2-7 x 250, 31 x 300): `every` loops (some nested) calling a gadget whose span **and** internal timestamps vary with an argument built from `/`, `%` and truncated subtraction of the index. This gives split regions with different offsets and widths, plus busy windows from nested loops inside the callee. For each listing, the oracle is the strict Python interpreter. Then the same listing with `qubit_routing_bandwidth` = real peak − 1. | 1,800 listings: 0 below the oracle, 0 looser than base, 377 strictly tighter. **All 1,775 tight-capacity variants refused.** |
| F1 + re-indexed regions | `fuzz_shift.py` (seeds 11-16 x 200, 32 x 300): inner loop lower bound `g`, `2*g` or `n*g` (shifted regions), routes plus ancilla requests (ancilla bandwidth), periods 1–300 ns, splits by `/`, `%`, monus | 1,500 listings: 0 violations, 278 tighter; **2,000 tight variants (routing and ancilla, real − 1) all refused** |
| F2 two-symbol monus | `fuzz_monus.py` (3 x 200): nested loops with timestamps `k*(f + g − K)`, `k*(K − f − g)`, `k*(f + 2g − K)`, `k*(K − (f − g))`. Also the design's `*_step` controls. | 600 listings: 0 violations; **822 tight variants refused**. `neg_boundary_busy_step` and `neg_cross_trip` refused (LOOP_BORROW_OVERLAP), `par_limit2/3_step` refused (CAPACITY), `par_limit4_step` admitted at exactly 4 gates |
| F3 maintenance routing | `test_f3_adv.py` (10 cases, capacity = hand-computed real peak and peak − 1): a patch allocated inside a call (300 / 299); 4 calls `every` 300 ns, each holding a patch for 600 ns (400 / 399); a **split** loop of patch calls (`@100*(2 − k)`; 500 / 499); per-code data code with a routed phase plus a per-code patch contract with a routed phase (160 / 159); unread `max_parallel_gates` on `maintenance@A.zs`; unread `qubits` on `factory_ccz` | 10/10 (the merged base admits 4 of the over-capacity cases). The authors' `test_f3.py` passes 15/15 |
| F4 term-by-term Σ | the pin case above (**fails**). Also: the memo across calls with different arguments (`g(e)` spans `Σ … + e`; H at the exact end of `g(1)` minus 1 / exact end), and in a loop | pins: **UNSOUND** (section 1). Arguments: refused QUBIT_BUSY at 5794, admitted at 5795 (exact). The loop variant is refused (imprecision) |
| F5 pointwise span | callee span `Σ k < Len[e] . Step[k + Start[e]]` (30, 90, 30, 130) with runtime contract 130: (a) step loop, a parallel H 1 ns before the longest call's end / at its end; (b) `every` 129 / 130 ns with the longest call first (overlapping trips on a shared input); (c) nested loops `r2(2a + b, b)`, the maximum at the corner (1,1), H at 429 / 430 | all negatives refused (QUBIT_BUSY, LOOP_BORROW_OVERLAP, QUBIT_BUSY); positives admitted with exact runtimes 305, 420, 455. The same in default service mode |
| F5b / F6.1 ownership halving and per-trip | the IQFT extract with a **real** reuse at one trip only: (a) n = 3, last trip of each `u` loop (monus indicator); (b) n = 3, first trip; (c) **n = 40, only `u = 20`** through an indicator table `Dz` (`- 348894*Dz[u]` on the second `synthRotnZ` base), so the reuse lies inside multi-trip regions | all refused SSA_REALLOCATION at L:24340. In (c) the diagnostics show 112 `step-halve-ownership`, then `step-trips` / `step-regions-refused`: the halving and the per-trip fallback both reach the trip and refuse it. Control `Dz` = 0: RESOURCE_VALIDATED (90 s) |
| F5b per-trip STEP_FIT | an outer `every` loop over `a`, an inner index-reading step loop whose trip calls `g(a)` with span `100 + 50a` > step 120. The per-trip walk is forced through a non-closed-form Σ. | refused STEP_FIT ("trip 0 runs 150 ns, longer than its declared step 120 ns"). The other forms are refused STEP_FIT in the region walk |
| F6.3 caches | 70 listings (design `check`, `repro`, `mini`, `oc_check`, `seq_calls`, the F4/F5 tests and mine) with `FORMALRV_VM_CACHE_LIMIT=1` (every insertion evicts) against the default | 70/70 identical reports apart from the work counters (`out/cache1.list`, `cache1.sh`) |
| F6.2 / F6.4 | read: F6.2 only moves formals from parametric to concrete, and a failed parametric walk falls back to the exact walk. F6.4 removes `relational` entries of `sum#` symbols, which are fresh (`sum_serial` is never reset) and absent from the closed form | no admission rule; nothing to break |

## 4. Regression

| Check | Result |
|---|---|
| Corpus (`proto/tests/regress_proto.py`, 591 programs x 3 modes) against the **owner's binary** `vm-merged-20261004/queue/vm_merged.exe` (sha1 e4ee3070…, as in `BASES.txt`) | 591/591 identical in default, bounds and validate modes (`out/regress_merged_vs_f6f.log`) |
| Targeted tests (`proto/tests/run_targeted.sh`, base = `vm_merged.exe`) | 48/48 (`out/targeted.log`), including F3 15/15 |
| GE2021, full listing (section 5) | see below |

## 5. GE2021 re-run

This run used `vm_f6f` (copied as `proto_check/vm_check_ge.exe`, sha1 18f7ca2e…) with the prescribed command and
inputs (`proto_check/run_ge.sh`, outputs `runs/ge_check.{json,err,diag,watch,ws}`). It started at 00:19 with 27 GB
free and was the only full-listing run.

- **RESOURCE_VALIDATED**, runtime upper bound **1,408,696,391,683,647 ns**, peak qubits 16,096,437, services
  gates 7,745,408 / factories 8 / decoders 11,581 / classical 15,953,392 / routing 2,826,580 / ancilla 28,775,904.
- Every report field except `cpu_seconds` and `source` is identical to the authors' `proto/runs/ge_f6f.json`.
- 5,585 s CPU, 5,994 s wall (the machine was shared with my fuzzers for the first 30 min). Peak working set
  4,421 MB, read every 20 s by process path; no kill.
- I did not repeat the run with `vm_fix.exe`. The fix changes only the memo key under active pins, and GE2021 never
  sets a pin (section 1), so the walk is the same by construction.

## 6. Notes that do not block (read, not demonstrated as violations)

- `domain_max` (F5) calls `symbol_bounds`, which fails with `INTERNAL` for a parameter symbol that has no range in
  `bounds`. The call then refuses inside a parametric walk, which falls back to the exact walk. This is conservative
  but noisy. Catching `Error _` in `domain_max` and returning `None` would be cleaner.
- The base `per_trip` checks a trip's width against its step only when `child.exact = None`. F5b routes more loops
  into `per_trip` (unsplit loops with ownership or record refusals). My attempt to exploit this was still refused
  (section 3), but the owner may want the exact width compared in `per_trip` too. This is base code.
- RESULTS.md's own watcher failed to read the working set. My run used a watcher that finds the process by its path
  (`run_ge.sh`), and its readings are in `runs/ge_check.ws`.

## Conclusion

UNSOUND: F4's `sum_memo` stores sums evaluated under bounded-table pins and reuses them for other pin values and for
the unpinned walk. `t/f4_pin_busy.sysprog` and `t/f4_pin_runtime.sysprog` are RESOURCE_VALIDATED although at
Tb[0] = 63 their real execution has a qubit conflict until 827 ns and runs to 827 ns > the declared 750 ns. Fix: one
line, `let key = if !pins <> [] then None else sum_memo_key env whole in` (tested in `proto_check/fix/`: refuses all
pin cases; corpus and targeted tests unchanged). GE2021 never sets a pin, so its validated result stands. With that
line applied, every other refinement held against all the adversarial listings above.
