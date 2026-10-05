# GE2021 on the proto resource VM: results (2026-10-04/05)

**Outcome: RESOURCE_VALIDATED.** The installed GE2021 listing (`v2/ge.sysprog`, 16.304 d) passes
the proto VM (`vm/`, binary `bin/vm_f6f.exe`) with full resource validation. The VM's runtime
upper bound is **1,408,696,391,683,647 ns**, identical to the compiler's 1,408,696,391,683,647 ns
(difference 0). No refusal along the way was a real violation: each was an imprecision of the VM,
shown with a reproducer and a negative control (`NOTES.md`). No capacity, dependence or span
violation of the listing was found, so there is nothing for the compiler owner.

User decision these changes rest on: "2026-10-04, user (formalrv-71 session): every GE2021 result
must pass the independent resource VM; VM changes only as general, sound refinements; syndrome
rounds inside a patch are unrouted, only gates between patches are routed".

Command (every run): `FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 <exe>
v2/ge.sysprog --json --validate-resources --inputs FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/execution.inputs`
(`tests/run_ge.sh`; outputs `runs/ge_<step>.{json,err,diag,watch}`). One full-listing run at a
time, each started with at least 8 GB free.

## The validated run (`runs/ge_f6f.*`)

| Figure | VM | Capacity | Use |
|---|---|---|---|
| runtime upper bound | 1,408,696,391,683,647 ns | compiler: 1,408,696,391,683,647 ns | equal |
| peak qubits | 16,096,437 | 22,325,184 | 72.1 % |
| max_parallel_gates | 7,745,408 | 10,365,264 | 74.7 % |
| factories | 8 | 28 | 28.6 % |
| decoders | 11,581 | 14,238 | 81.3 % |
| classical_data_bandwidth | 15,953,392 bits/us | 20,730,528 | 77.0 % |
| qubit_routing_bandwidth | 2,826,580 qubits/us | 2,834,944 | 99.70 % |
| ancilla_bandwidth | 28,775,904 qubits/us | 41,461,056 | 69.4 % |

The service figures include the background maintenance of the 9,493 data blocks (`spec
maintenance`, which declares no routing load). Other report fields: dynamic instructions
167,208,700,783,153,161; dynamic calls 31,034,033,200,948; 70,145,996 summary nodes; 2,391,380
cached gadget instances (insertions; at most 2 x 4,000 kept); block-ns 13,387,529,998,084,991,857.

Cost: 4,830 s CPU, 4,937 s wall (00:04 on 2026-10-05). Memory: the watcher's working-set reading
failed for this run (it printed 8 MB); the progress monitor read 769 MB at IQFT step 212, 1,302 MB
at step 626, 2,451 MB at step 1,576 and 3,677 MB at step 2,657 of 3,029; the OCaml major heap was
4,507 MB at exit (`V44_TRACE=6` line in `ge_f6f.err`). Below the 12 GB limit throughout.

Caveats that stay with this result:
- `FORMALRV_VM_ACTUAL_SERVICES=1` charges each gadget its measured demand, not its declared
  contract; default mode refuses earlier at `relocMajChain`'s contract envelope (`other_refusals.md`
  row 9). That is the run mode this task prescribes.
- Routing is at 99.70 % of capacity (8,364 qubits/us of margin).
- The maintenance contract declares no routing. Under the user decision quoted above that is the
  intended contract; with F3 the VM would now charge (and refuse) a declared one.

## Each run, in order

| Step | Binary | Verdict | Line | Message | CPU s | Wall s | Peak WS |
|---|---|---|---|---|---|---|---|
| base (merged VM) | `bin/base.exe` | GADGET_PROFILE_NOT_ADMITTED | 20080 | unaryQROMSegCoh qubit_routing_bandwidth conservative upper bound: reservation 4895520 exceeds limit 2834944 | 85 | 92 | n/a (watcher) |
| F1 staircase | `vm_f1.exe` | NONUNIFORM_LOOP | 21632 | symbolic truncated subtraction changes sign over the region: -31 + loop#5276 + loop#5277 | 104 | 117 | 625 MB |
| F2 A1 | `vm_f2.exe` | NONUNIFORM_LOOP | 35009 | symbolic: table sp(synthCodenZStep,1) is read at an index that is not integer-affine in sum#17 | 164 | 199 | 664 MB |
| F3 maintenance routing | `vm_f3.exe` | NONUNIFORM_LOOP | 35009 | same as F2 (GE2021 declares no maintenance routing) | 152 | 169 | 660 MB |
| F4 Σ numeric | `vm_f4.exe` | SSA_REALLOCATION | 24340 | retired allocation identity reused | 187 | 203 | 818 MB |
| F5 pointwise span | `vm_f5.exe` | SSA_REALLOCATION | 24340 | same as F4 (the budget refusal of `other_refusals.md` row 4 lies after it; F5 was shown on `x_iqr40`) | 145 | 153 | n/a |
| F5b (per-trip on ownership) | `vm_f5b.exe` | stopped by me | | no cache bound or leak fix; covered by the F6 runs and the extracts | 25 | 34 | |
| F6, static table-index exclusion | `vm_f6.exe` | killed by me | | slowed the lookup (`unaryQROMSegCoh` param walks; `monus-split line 20991` x 4,578); replaced by the dynamic exclusion | ~700 | 1,017 | 952 MB |
| F6d | `vm_f6d.exe` | killed by me | | at IQFT step ~550 of 3,029, working set 7.3 GB and growing: `Σ` binders leaked `relational` entries (630,649 at n = 40) | ~1,560 | 2,137 | 7,312 MB |
| F6e (leak fixed, cache 60,000) | `vm_f6e.exe` | killed by me | | at step 1,003, 7.2 GB and still growing (projected near 12 GB at the end) | 2,280 | 2,844 | ~7.2 GB |
| **F6f (cache 4,000)** | **`vm_f6f.exe`** | **RESOURCE_VALIDATED** | | | **4,830** | **4,937** | **<= ~4.6 GB** |

No run reached the 12 GB kill limit; the three kills above were my own decisions (speed or memory
trend), each recorded in its `runs/*.watch`. Another session's processes were not touched.

### What each refusal was, and which refinement removed it

1. **base, L:20080** (`seq_calls.md`): the lookup leaf's member loop `(W-(f+1))/segLen` splits at
   trip 1,024; the two regions' flat charges overlap at the seam (2 x 168 x 14,570). **F1** (the
   staircase, `seq_calls.md` as corrected by its check; the `L:21023` row deleted: its period is 0).
   The phase-up loop (`ge2021UnlookPhaseup`, 2 x 64 x 43,710) had the same defect and passes too.
2. **F1, L:21632** (`nonuniform.md`): a two-symbol monus in `maskedPhaseParity`'s case selector.
   **F2** = patch A1 only (A2 not applied; not needed: no `case-selector-split` occurs).
3. **F2/F3, L:35009** (`other_refusals.md` row 3): the IQFT span `Σ` reads a table at a
   table-valued index; no closed form. **F4** (exact term-by-term values at numeric bounds;
   2.57 x 10^6 terms for this span, then memoized for the program's timestamps).
4. **F4/F5, L:24340**: `SSA_REALLOCATION` of the second `synthRotnZ` call in 2-trip regions of the
   `u` loop: the callee's ancilla count `348894*Len[e]` was taken at its maximum over the region,
   so the next call's base looked inside the first call's retired hull. A single trip shows the
   identities are disjoint (the first call ends exactly where the second starts). **F5b/F6.1**
   (per-trip fallback / region halving on ownership refusals; real reuse still refused:
   `tests/iqft/x_iqft_n3_realreuse.sysprog`).
5. The budget refusal of `other_refusals.md` row 4 (`synthRotnZ runtime 1,726,531,735 > 169,544,180`)
   comes after the SSA refusal on the full listing, so the F4/F5 runs stop at the SSA refusal
   first. **F5** is needed: in the validated run it tightened the `synthRotnZ` span 62,362 times at
   L:24339 (`span-pointwise` in `ge_f6f.diag`). On `x_iqr40` it gives figures identical to the
   hand-unrolled reference.
6. The IQFT walk scale (`other_refusals.md` row 5): **F6.2** (table-index formals kept concrete
   after a parametric walk's table refusal, so `synthRotnZ` summaries are per `e`), **F6.3**
   (two-generation summary caches, 4,000 entries) and the `Σ`-binder leak fix bound the memory;
   the IQFT (one gIdealIQFT walk, 3,029 gIdealIQFTRead walks) takes 4,658 s of the 4,830 s CPU.

## Regression summary

| Check | Result |
|---|---|
| Corpus (591 programs of `mem_vm/regress.py`, `tests/regress_proto.py`), 3 modes, base vs each of F1, F2, F3, F4, F5, F6, F6d, F6e, F6f | 591/591 byte-identical in every mode for every step: no new admission, no new refusal, no changed figure (base: 455/456 validated) |
| OCaml VM test suite (13 ftq_vm modules, `tests/run_ocaml_tests.py`, executable substituted, no tree build) | base: 90 ok, 1 fail, 1 error; F3, F6, F6d, F6e, F6f: identical test by test (the fail/error are harness environment issues, same on base) |
| mem_vm maintenance/classical-memory listings (30 x 3 modes, `tests/cmp_memtests.sh`) | 90/90 identical (F3, F6e, F6f) |
| Targeted tests (`tests/run_targeted.sh`: F1 reproducers and seam controls, F2 repro/check listings, F3 15 cases, F4 and F5 unit listings) | 48/48 on F6d, F6e, F6f |
| Service fuzz against the strict Python interpreter (`tests/fuzz_services.py`) | 1,650 listings: oracle <= proto <= base everywhere, 0 violations; about 20 % strictly tighter |
| IQFT extracts (`tests/iqft/`) | n = 3, 40, 200 validated; F5b/F6 variants and cache limits give identical figures; the real-reuse control refused |
| Test files in `vm-merged-20261004` | none (only `ph.patch`, `rr.patch`) |

## Deliverables

- `vm/` (sources; `resource_vm.ml` sha1 f041c1e13546eaf0e99d7948137fe0ed27199f72, `symsum.ml` and
  dune files unchanged), built `vm/_build/default/resource_vm.exe` = `bin/vm_f6f.exe`
  (sha1 18f7ca2e783a7f416a264f0ae88f959340aad5c9).
- `PATCH.diff`: unified diff of `resource_vm.ml` against `vm-merged-20261004/resource_vm.ml`
  (`BASES.txt` holds the base sha1s). It includes three diagnostic-only traces
  (`V44_TRACE=3/5/6`).
- `NOTES.md`: each refinement's rule, soundness argument and tests.
- `bin/`: every step's binary and source; `tests/`: scripts, reproducers, extracts; `runs/`: every
  run's outputs.

## For the VM owner (formalrv-0e)

- F1 builds the staircase from the busy window and keeps every summary's `busy`.
- F3 covers `maintenance.<phase>`, `maintenance@<Code>` and `maintenance@<Code>.<phase>`.
- Nothing reuses a memoized failure; the cache generations drop successful entries only.
- The run takes about 80 minutes and up to about 4.6 GB. The cost is the IQFT's 3,029 per-step
  walks, with 139,680 `synthRotpZZ` parametric walks keyed on `(e, w0, w1)`. A parametric summary keyed on
  the sign class of `w0 - w1`, the only way those formals enter control flow, would cut most of
  it. This is not implemented.
