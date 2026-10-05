# p6_helpers: why the LP24 helper units cost ~2,700 s in "P6"

Read-only study. Nothing was run or edited. Profile log used:
`FormalRV/Audit/CainXu2026/Resource/System/Full/staged_compile_f_stopped_in_listing_checks.stderr.log`
(the file named `staged_compile_f.stderr.log` in the task was renamed at 05:28).

## 1. Main finding

The "P6 <unit>" timer does not time the scheduler alone. It wraps
`Sysc_schedule.unit_` AND `Sysc_keep.k6` (K6 + the C6 dependence check `c6_order`):
`compiler/lib/sysc.ml:391-404` (working tree; the timed closure calls `unit_` then `keep "K6 ..."`).

The scheduler's own profile categories account for under 10% of each helper's time:

| unit | P6 timer | profiled inside scheduler (placement + compress + c6_segment + span_of) | remainder |
|---|---|---|---|
| logicalFrameX_ | 119.5 s | 2.2 s | 117 s |
| logicalFrameX_c | 119.2 s | 1.9 s | 117 s |
| logicalFrameY_ | 294.6 s | 6.7 s | 288 s |
| logicalFrameY_c | 280.2 s | 4.9 s | 275 s |
| logicalFrameZ_ | 178.3 s | 3.6 s | 175 s |
| logicalFrameZ_c | 181.4 s | 2.6 s | 179 s |
| logicalLadderX | 248.8 s | 21.6 s | 227 s |
| logicalLadderY | 766.9 s | 56.3 s | 711 s |
| logicalLadderZ | 471.4 s | 36.1 s | 435 s |
| encodeYPlus | 59.3 s | 7.1 s | 52 s |
| (unaryQROMSegCoh) | 7,908 s | 759 s | 7,149 s |

(log lines 510-557, 646-647). `clean` calls are 3 or 6 per arm (4,443 / 8,883) and nearly all memo hits,
so the 1,480-arm `Cases` scheduling itself (sysc_schedule.ml:1839-1867) is cheap: no per-arm
quadratic work, `wmax` over literal spans, `merge_exclusive` linear.

What the profile proves: the remainder is outside every `prof` category.
What I infer from the code: the remainder is K6 + `c6_order`, the only other work inside the timer.
Measurement that would confirm: `test/sysc_listing_replay` on the saved run-F listing with
`SYSC_PROFILE=1` (the working tree already prints `K6+C6 <unit>` per unit, sysc.ml:79-83).

## 2. The superlinear term: `extent` in `c6_order`

`compiler/lib/sysc_keep.ml:468-518`. `extent` turns a control statement into one flat list of accesses:

    let join a b = match a, b with Some x, Some y -> Some (x @ y) | _ -> None      (471-473)
    | S.Seq _  -> List.fold_left (fun acc it -> join acc (extent binders it)) (Some []) (s_items x)   (488)
    | S.Case (_, arms) -> List.fold_left (fun acc (_, b) -> join acc (extent binders b)) (Some []) arms (498)

`x @ y` copies the accumulated prefix at every step. For a helper (one top-level `Case` of k = 1,480 arms):

- across arms (line 498): copies = E * (k-1)/2, E = accesses in the unit;
- inside one ladder arm (line 488): copies ~ ops_j * acc_j / 2 per arm.

E is the profile's "footprint entries calls" for frame helpers (one entry per site):

| unit | E | cons cells copied across arms | bytes (24 B/cell) | timer | implied rate |
|---|---|---|---|---|---|
| logicalFrameX_ | 654,568 | 4.8e8 | 11.6 GB | 119 s | 97 MB/s |
| logicalFrameZ_ | 1,051,482 | 7.8e8 | 18.7 GB | 178 s | 105 MB/s |
| logicalFrameY_ | 1,566,488 | 1.16e9 | 27.8 GB | 295 s | 94 MB/s |
| logicalLadderX | ~1.97 M (2 per gate + route of w+1) | 1.45e9 | 34.9 GB | 249 s | 140 MB/s |
| logicalLadderZ | ~3.16 M | 2.34e9 | 56.0 GB | 471 s | 119 MB/s |
| logicalLadderY | ~4.70 M | 3.48e9 | 83.5 GB | 767 s | 109 MB/s |

Ladders add ~3.3e9 more short-lived cells inside arms (logicalLadderY). The accumulated list is
larger than the minor heap, so every copy is promoted into a 6.5-8.7 GB major heap. A steady
~100 MB/s of promoted garbage across six units is what one would expect if this copying is the
whole remainder. This is an inference from allocation volume, not a measurement.

Route size: the machine gives one route up to 1,000,000 qubits (routing 1e6 qubits/us x 1,000 ns,
sysc_syscall.ml:158-161), so each ladder arm is: 1 route over w+1 qubits, w gates, optional Z.

The same pattern exists at every nesting level of every unit (`extent` is called per control
statement per scope, then `scope` recurses and calls it again on the sub-bodies, 564-589), so it is
the likely cause of unaryQROMSegCoh's 7,149 s unprofiled remainder too. Not examined here.

## 3. K6 + C6 run twice when the allocated units are kept

`Sysc.listing_report` reruns `Sysc_keep.k6` over every kept unit (sysc.ml:72-83). Units are kept
when `keep_ir`, `not listing_checks`, or `SYSC_DUMP_LISTING` is set (sysc.ml:373-374 region,
`keep_asc`). Run F dumped its listing, so the listing checks began by repeating all of K6+C6:
by the table above about 9,600 s (2.7 h) before C6 spans, L1, L2, L3 start. Run F's binary
predates the `K6+C6` profile line, so its log shows nothing for this phase.

The rerun is not identical to the P6-time run for units with calls: `c6_gadgets` is set only in
`listing_report` (sysc.ml:67), so a call's footprint is compared only in the rerun. For units
without calls (all ten helpers) the two runs compute the same thing.

## 4. Smaller items

- Port-window log when `pack-calls` is off: sysc_schedule.ml:1596-1597 and 1606-1615 summarize every
  top-level barrier (`summarize` + `compress`) into `win_log`, which is read only under
  `if !pack_calls` (1952-1972). The log shows `footprint compress` but no `footprint` category, so
  run F had pack-calls off and this was wasted: 56 s of compress on the helpers (1.6+4.3+4.2+19.2+2.6+2.6+12.1+1.9+7.6).
- C4 syscalls (59 s, no per-unit timer): sysc_check.ml:85 tests `List.mem ka r && List.mem kb r`
  on a route held as a string list. One route of w+1 keys per arm gives sum_j w_j^2/2 string
  compares: about 8e8 (Y) + 3.7e8 (Z) + 1.4e8 (X). Inferred to be most of the 59 s.
- P2 (112 s): 88 s is in synthItemZ5 (42 s) and synthItemZ21 (46 s), the first users that force
  lazily built helpers (`need_helper`, sysc_expand.ml:301-302) and the encoder. `factor_row` for Y
  (sysc_expand.ml:199-215) uses `List.assoc_opt` per site: O(wx*wz) per row, recomputed for each of
  the three Y helpers. Which helper each of the two units builds was not determined; a
  `timed_hook` around `Lazy.force` in `need_helper` and around `y_plus_encoder` would say.
- C2 representatives is 5 s (log line 92); C2's 39 s is merges, not helpers.
- `Sysc_lin.Phys` (sysc_lin.ml:369-373) hashes structurally (`Hashtbl.hash`, 10 meaningful words)
  but compares physically. Structurally equal, physically distinct nodes share one bucket chain.
  `helper_block` (sysc_expand.ml:258-259) builds a fresh `dbase + q` node per site per arm, so each
  of the 5,278 qubits has 120-300 duplicates per helper. Effect size unknown.
- encodeYPlus: 52 s unprofiled with no `Case` (straight-line body, no `extent`). Linear K6/C6 cost
  per operation therefore looks high (4 key strings per op: `asc_key` and `listing_key` in both
  `k6_scope` and `c6_order`; `lit_diff` = 2 `exact` + 2 sorts per comparison). Gate count of the
  encoder not known, so the per-op cost is not established.

## 5. Proposals (details in the structured output)

1. H1 linear `extent` (S). 2. H2 one K6 pass when units are kept (S-M, owner decision on refusal text).
3. H3 skip the window log without pack-calls (S). 4. H4 route sets in C4 (S).
5. H5 share keys between k6_scope and c6_order (M). 6. H6 memoize `factor_row`, share `dbase+q` nodes (S).
7. H7 per-unit K6/C6 timer split (S, measurement only). 8. H8 on-disk cache of helper results (L).
9. H9 closed-form arm schedule: not recommended, placement is under 30 s per helper.

## 6. Not established

- No timing of K6 vs c6_order vs extent in isolation (needs H7 or the replay).
- Whether run F had pack-calls on (inferred off from the missing `footprint` category).
- The working tree differs from run F's binary (sysc.ml, sysc_keep.ml have uncommitted edits by the
  compiler's owner); line numbers are the working tree's.
