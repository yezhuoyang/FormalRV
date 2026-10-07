# Per-instance footprint check under `--exact-footprints`

2026-10-06. Scratch work in `specs/impl/vm_perinst/`; the tree is untouched. Base: the TREE file
`ftq_vm/ocaml/resource_vm.ml`, sha1 `0c7b5817a6c15dd49720b80ce6193be5daddc5c4` (commit 9351f04a plus the
uncommitted stage-folder reader). `VM:n` = `new/resource_vm.ml` line n.

## The gap, and what it really is

A gadget's `qubits` contract speaks of one called instance. The check compared it with
`peak + sum of the sizes of the borrowed sites` of the summary (`VM:3181`), and where the VM summarises a call
over a region of argument values that sum counts apart sites that coincide at an instance.

In the review's case (`review/compiler5/iso/loop_plain_arg.pack.sysprog`, `for 0 <= i < 3: zz(0, 7 - i, ...)`) the
VM walks `zz` once for the loop, with the loop index symbolic. Printed from the summary (a debug build):
peak 9; borrowed sites `data[0] x 72` (all eight data blocks, which `zz`'s own maintenance rounds and its first
operand touch; fixed, merged) and `data[63 - 9*i] x 9` (the block of the second operand, symbolic in the loop
index). The second site lies inside the first at every trip, but its position is symbolic, so it is not
merged: 9 + 72 + 9 = 90 against 81 at every instance. It is not "the lent sites of all three trips": it is one
instance's block counted twice because its position is symbolic. (The same double count as the earlier
parametric-walk case, on a walk the caller cannot answer with another walk.)

## The change (`edit1.py`: the check; `edit2.py`: the report marker)

In `apply_contract`, under `--exact-footprints`, with allocation admission on, outside parametric and
whole-range walks, when a borrowed site is symbolic (`VM:3182-3225`):

1. the symbols the borrowed sites depend on are listed, each with its range (`interval`: a loop index's
   bounds, the interval of an abstracted argument);
2. if the product of the ranges is at most 4,096 points (`FORMALRV_VM_FOOTPRINT_POINTS`), every point is
   enumerated; at each the sites are placed, merged, and the qubits of their union counted;
3. the footprint checked and reported is the summary's peak plus the largest such count.

- **Sound for the contract.** The points enumerated are a superset of the instances called (every symbol
  ranges over its whole interval, symbols are taken as independent), the peak is the summary's, which is the
  largest over the region, and a site's size never depends on a symbol. So the figure is at least every
  instance's footprint: a contract below the largest instance is refused. It is at most the old sum.
- **Never one representative trip**: every point is visited (condition 1).
- **Not always the exact maximum.** It can exceed it when two symbols are correlated in the program and their
  independent ranges allow a larger union, or when the peak and the union are largest at different instances.
  Then the check is conservative, as before. Shapes that differ by instance in size (index-dependent widths,
  guards, quotients) do not reach this code as one summary: the VM already walks them per trip or per
  sub-region, and each is checked on its own (tests below).
- **Fallback (condition 4).** A symbol without a finite range, more than the limit of points, or a site that
  cannot be placed: the old sum is checked, and the report gives `qubits: null` with `qubits_region_bound`
  (`VM:3139`, `record ~measured`). Inside parametric and whole-range walks nothing changes: there the existing
  rule already refuses the walk when sites may coincide, and the exact walk measures.
- **Without `--exact-footprints` nothing changes** (condition 3): the first test of the new code is the switch.
  The tight check needs the switch.
- The report: under the switch `contracts.<g>.qubits` is now the per-instance figure where it was the region
  sum before (81, not 90). The measure file (`FORMALRV_VM_MEASURE`) follows it.

### The report says how each check was made (`VM:5233`)

Under `--exact-footprints` (and only then, so that no report changes without the switch; the corpus comparison
runs with `--report-contracts` alone) each gadget of `contracts` gains two fields:

- `qubits_check`: `"per_instance"` when every check of the gadget compared a per-instance footprint;
  `"region_sum"` when at least one compared the sum over a region, also when other instances of the same gadget
  were measured (then `qubits` holds the measured ones and `qubits_region_bound` the sum);
- `qubits_checks`: the number of checks of each kind:

| Kind | Meaning | Counts as | Test |
|---|---|---|---|
| `concrete` | no borrowed site symbolic: the one instance's footprint | per instance | `marker_concrete` |
| `enumerated` | symbolic sites, every point of the region enumerated | per instance | `marker_enumerated` |
| `disjoint_sites` | inside a parametric or whole-range walk whose sites are pairwise disjoint at every point: the sum is each instance's footprint | per instance | `marker_disjoint_sites` |
| `above_point_limit` | more points than the limit (4,096) | region sum | `marker_above_point_limit`, `marker_region_sum_beside_a_measured_instance` |
| `symbol_without_range` | a symbol of a site has no finite range | region sum | none: I found no listing that reaches it |
| `site_not_placed` | a site could not be placed at a point | region sum | none: the same |

## Where the caller's peak comes from (condition 2)

The caller is charged the callee summary's measured `peak`, never the contract's `qubits`:

- a call: `absorb` lays `s.peak` over the call's span, `VM:3501` (`event ... start s.peak`);
- a loop of calls: `overlap x child.peak` plus retained storage, `VM:4183`;
- the root: `initial + maintained + s.peak`, `VM:5102`, compared with the machine at `VM:5179` and with
  `spec program` at `VM:5187`.

`qubits` of a gadget spec is read in one place only, the comparison at `VM:3227`; `apply_contract` replaces
`services` and `busy` of the summary it returns, not `peak` or the ports. `--collect-contract-violations`
charges "the larger of contract and measurement" for services only. So relaxing the check cannot lower any
charge. Test (c) below confirms it on every validating case.

## Tests

| Test | Command (from `specs/impl/vm_perinst`) | Outcome |
|---|---|---|
| (a), (b), (c), marker | `python tests/perinst_tests.py bin/new.exe bin/base.exe` | 60 runs, 0 failed (`gates/perinst_tests.out`) |
| (d) corpus | `python tests/regress4.py bin/base.exe bin/new.exe corpus` | 591 programs x 4 configurations: all identical (`gates/regress4_corpus.out`) |
| (d) strict | `python tests/regress4.py bin/base.exe bin/new.exe strict` | 4,709 listings: 4,672 identical, 37 different: 33 of this folder's own cases and 4 of the review's loop family (`gates/regress4_strict.out`) |
| tree-VM defect found by the review | `python tests/reuse_bug_same.py bin/base.exe bin/new.exe` | 6 listings x 3 flag sets: tree and patched reports equal (`gates/reuse_bug_same.out`) |
| ftq_vm OCaml tests | `python tests/run_ocaml_tests.py <exe> <out.json>` | 92 results, identical for tree and patched: 90 ok, the same 2 environment failures (run on the binary before the marker edit) |
| (e) extracts | `python tests/extract_mutants.py qrom bin/new.exe 3 ...`, `laat` | both fixed points validated; qrom 35 of 35 and laat 39 of 39 single-field mutants refused; collect runs 26 of 26 and 207 of 207 fields (`gates/extract_*.out`) |
| (f) probes | `python peak_probes/perinst/run.py <vm.exe>` (from `ge2021-gaps-20261002`) | patched VM: 8 of 8 as stated in the script; tree VM: the two loop cases differ, as they must |
| patch | `python make_patch.py` | see "Patch" |

**(a) The minimal pair** (the review's listing; the written-out form made from it by replacing the loop with its
three calls):

| Listing | `zz` `qubits` | with the switch | without |
|---|---|---|---|
| loop | 81 | validated, measured 81 | `GADGET_BUDGET` 90 > 81, as today |
| three calls written out | 81 | validated, measured 81 | validated |
| loop, written out | 80 | `GADGET_BUDGET` 81 > 80, both | refused |
| loop, `--require-specs --exact-footprints` | 81 | validated | |
| loop, trip count `k` (`loop_count_k.pack`) | 81 / 80 | validated / refused | |
| loop, trip count `k`, option list (`loop_count_k.usual`, printed 87) | 87 | the footprint passes (measured 87; 86 is refused 87 > 86); the listing is then refused `LOOP_BORROW_OVERLAP` | `GADGET_BUDGET` 96 > 87 |
| loop, enumeration limit 1 point | 81 / 90 | refused 90 > 81 / validated with `qubits: null`, `qubits_region_bound: 90` | |

The `LOOP_BORROW_OVERLAP` of the option-list listing is not the footprint: the tree VM gives the same refusal on
that listing once `zz`'s contract is set to 10^9. It was hidden behind the footprint refusal. That is a finding
for the compiler review, not addressed here.

**(b) Attacks.** For each family the contract at the largest instance validates, one below it is refused, and
at the smallest instance it is refused:

| Family | Instances | Note |
|---|---|---|
| sites that coincide at one trip (`w = 2 - i`) | 2, 2, 1 | |
| `w = i - 5`, always 0 | 1, 1, 1 | the VM folds it |
| split by quotient (`w = i/2`) | 1, 1, 2, 2 | walked per sub-region |
| band width by index (`data[b:b + w]`, `w = i + 1`; `w = 5 - 2*i`) | 2, 3, 4; 6, 4, 2 | |
| guard taken on one trip | 1, 1, 4 | |
| callee's own peak by argument | 2, 3, 4 | |
| nested loops (`w = i - j`) | 1 or 2 over 9 | |
| abstracted sites coinciding with fixed qubits on some trips | 3, 2, 2 | region bound 3 |
| abstracted site always on a fixed qubit | 2, 2 | region bound 3: validates at 2 only with the switch |
| two abstracted arguments | 3, 2, 3 | |
| through a parametric walk (`mid` calls `item`) | 1; 1 and 2 | no per-instance figure inside the walk: the existing rule makes the exact walk decide |
| reuse by address translation, written out and in a loop | 2 each | |

No contract below the largest instance validated.

**(c) The caller is not under-charged.** For each of the validating runs the root peak, runtime, service
reservations and initial data qubits equal those of the tree VM on the same listing with that contract raised
to 10^9 (so that the tree VM's region check passes).

**(d) Strict comparison** (`--require-specs --exact-footprints`, with a machine or inputs file of the same name
when there is one; `cpu_seconds`, the embedded source sha1 and the two new marker fields removed before
comparing): 4,709 listings of `specs/impl/vm/tests/cases`, this folder's `tests/cases` and every
`specs/review/vm*/t`; 4,672 give identical JSON. The 37 differences:
- this folder's cases (33): 6 `GADGET_BUDGET` -> validated; 2 `GADGET_BUDGET` -> `LOOP_BORROW_OVERLAP` (the
  option-list listing); 4 `GADGET_BUDGET` -> `MISSING_SPEC` (small attack listings have no maintenance
  declaration: under `--require-specs` that is the next refusal once the footprint passes); 21 with the same
  verdict and a smaller footprint in the report or in the refusal's message (90 -> 81, 4 -> 3, 3 -> 2);
- the review's `review/vm_perinst/t/q10` (4), the same loop family: `loop_87_period_148325` `GADGET_BUDGET` ->
  validated; `loop_87` and `loop_count_k.usual` `GADGET_BUDGET` -> `LOOP_BORROW_OVERLAP`; `loop_big` the same
  refusal with a different report.
No listing changed from refused to validated except where the contract lies between the largest instance and
the region sum.

**(e) Extracts.** As in `specs/impl/vm/README.md`: fixed point with `--report-contracts --exact-footprints`, the
collect runs, the single-field mutants. On the final binary
(`fb2c1d9f`), default mode, `--machine paper_route100.machine`:

| | qrom (`unaryQROMSegCoh` at rank 10) | laat (`gLaRwAtLoaded`) |
|---|---|---|
| rounds to the fixed point | 2 | 4 |
| verdict; root routing, peak qubits, runtime | validated; 2,447,760; 14,106,211; 2,064,052,333 ns | validated; 2,797,440; 16,096,437; 2,741,771,799 ns |
| CPU per round with / without `--exact-footprints` | 348 to 357 s / 39 s | 422 to 459 s / 50 s |
| collect runs: fields listed / mutated | 20 / 20 and 6 / 6 | 161 / 161 and 46 / 46 |
| single-field mutants refused | 35 of 35 | 39 of 39 (3 gadgets, program, maintenance) |
| peak memory of one run | 716 MB | 831 MB |

The root figures and the mutant counts equal those of the installed VM's prototype run
(`specs/impl/vm/README.md`). The fixed-point contracts were not compared field by field with that run's.

## Patch

- `PATCH.diff`: one file, `ftq_vm/ocaml/resource_vm.ml`, 130 lines of diff, against the tree file (sha1
  `0c7b5817...`, unchanged when this was finished; H was not yet installed). `PATCH.shas` (written by
  `make_patch.py`): from the repository root both `git -c core.autocrlf=false apply --check` and
  `patch -p1 --binary --dry-run` pass; applied with `patch -p1 --binary` to a copy of the tree file in a temporary
  folder outside the repository it gives sha1 `072073681fd51773b19928f09d2efb04316c01b6` = `new/resource_vm.ml`.
  Final binary `bin/new.exe`: sha1 `fb2c1d9ff8cca77ca8a1ad26bc834dcfe7444023`.
- **With the staircase patch H** (`vm-peak-staircase-20261006/patches/H.patch`, sha1 `fc97dd0a`): the two apply in
  either order (offsets only) and give one file, `with_H/resource_vm.ml`, sha1 `d2394899`; it builds. The 60 test
  runs pass on that build against a build of H alone (`gates/perinst_tests_with_H.out`), so with H too no root
  figure moves. Interaction: none found. H changes how a loop region's memory is laid over time in the caller
  (`absorb`'s events); this patch changes only the number compared with the contract in `apply_contract`. Both
  read the summary's `peak`; neither writes it.

## Not done, and limits

- The per-instance figure is an upper bound of the largest instance, not always equal to it (correlated
  symbols; peak and union largest at different instances).
- More than 4,096 points, or a symbol with no finite range, keeps the region bound. Not tried on a listing
  where that matters.
- Inside parametric and whole-range walks the existing rule stays (walk refused when sites may coincide).
- No full GE2021 run. The review's second shape (`ge2021UnlookPhaseup`, printed 2,443,368 against 3,245,757) was
  not examined: it may be a different cause (one loop, pitch 2,303 ns), and the extracts here do not isolate it.
- `symbol_without_range` and `site_not_placed` have no test.
- The ftq_vm OCaml test modules were run on the binary before the marker edit, not on the final one.
- Independent of this patch: the review found a soundness defect in the tree VM (reuse by address translation
  drops a fixed borrowed site, `review/vm_perinst/t/reuse_bug/`). This patch neither causes nor changes it: its
  six listings give equal reports on the tree and the patched binary.
