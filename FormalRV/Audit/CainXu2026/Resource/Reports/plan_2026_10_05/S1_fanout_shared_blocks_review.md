# Review of S1_fanout_shared_blocks (read-only, 2026-10-05)

Verdict: NEEDS_CHANGES. The Phase 1 core is sound and obeys the owner's rules. But one guard claim is
wrong (C6 trips), one design choice wastes a large live-qubit peak (cat path for serial members), and
some statements about owners, verification level and effort need correcting.

## Verified against the source

- `sysc_expand.ml`:
  - `member` (992-999) refuses a symbolic logical index;
  - `dispatch` (903-910) hard-wires `c0`;
  - the cat family branch (1042-1052) registers `family_binders` and pushes the side-condition string;
  - the extraction family loops register the binder at 1192 and 1312;
  - `rep_member` is at 1068-1070.
- `sysc_schedule.ml:1282-1291`: `family` makes binder-moving data accesses non-conflicting (`member i p`).
  This is the only reader of `family_binders` (grep), so not registering it is enough on the P6 side.
  `independent_trips` (1089-1112, 1931) does not read it and needs its own disjointness proof. A `/1480`
  patch cannot pass that proof, so the loop stays serial.
- `sysc_templates.ml`:
  - `family_instances` (423-563) keeps distinct-block valuations only (476);
  - shapes with more than 6 variables silently give 0 instances (463);
  - shapes with more than 4 variables use the values [1;2;3] (458);
  - `inst` refuses `Call` (510), so dispatched members would be a C2 mismatch today.
- `Sysc_lin.exact` keeps a truncated subtraction linear only when the subtraction provably does not
  truncate, and makes `/`, `%` and table reads opaque atoms. So `members_injective`, as specified, fails
  safe for CainXu's `(rv_database+qecParam8+v)/1480`. GE2021's only family patch,
  `rv_database + qecParam26 + i`, gives c = 1. Gidney2025 has no family merges. So the claim of
  byte-identity is plausible.
- `Ladder.lean`'s `ctrl_list_prod` ("on distinct or on the same block") and `CanonicalProduct.lean:7-13`
  match the design. So does `QEC_STORAGE_SURGERY_CAPABILITIES.md:38`.
- `rules1.ml lower_fanout`: parents = 1 + (hi - lo) extraction slots (1323-1330). This is consistent with
  `expand_extract`'s `required`.
- Effect arithmetic, recomputed from report §4.2/§4.3:
  - XX merge = 24 × (29.721 + 0.951) ms = 0.736 s, and patch ≈ 0.082 s;
  - per address, 2048 × 1.576 s = 3,228 s, against 2048 × 0.736 s + about 2 s ≈ 1,510 s, a factor of 2.14;
  - lookup 9.05 M d; program 53.8 M d (×1.19), and 14.73 M d after S2 (×1.70).
  - Phase 2: 2.6 s per block, so 1-3 blocks plus about 2 s gives 4.6-10 s. Program ×1.43, and ×4.37 after S2.

## Issues

1. **The C6 trips guard is overstated.** `sysc.ml:96-106` refuses only `trip_open`, which is a definite
   conflict on literal cells. A loop that is not compared, or a pair not proved apart, goes to
   `trip_unverified`, which is only listed as "C6 trips unverified" (see also the handoff doc l.235).
   For a `/1480` block index, `patch_of` fails and calls `fail "reads an index other than linearly"`.
   The loop is then uncompared, so it is reported, not refused. The design's guard table and its
   mutant 3 ("force family_binders, expected refuser C6 trips") are therefore wrong as stated. As
   designed, the only independent guard against overlapping members on one block is the VM replay,
   and CainXu has none. Fix one of these:
   - (a) make C6 trips refuse a `trip_unverified` entry whose loop binder moves a data access of a
     family loop;
   - (b) teach `patch_of`/`cells_meet` the floor-quotient case `(a+v)/K`, so that a shared-block pair
     becomes a definite conflict;
   - (c) at least, make the mutant's expected outcome "refused OR listed as C6 trips unverified", and
     require 0 such entries for the fused units in the CainXu acceptance.
2. **Do not take the cat path for members that are not injective.** CainXu runs with `cat-checks`
   (`scripts/regenerate_paper_listings.py:42,68`), so the fused family enters the cat branch (1042).
   With members serialised per block, the cat gives no time benefit. It still hoists
   24 × (1 + 2048) ≈ 49k physical cat qubits (`Def (g, total, GPhys)`, 963-965), which are live for the
   whole merge (about 23 % of the 211k data register). It also adds a 2049-bit parity per round, and
   the symbolic-size cat with dispatched members is the design's own C5 risk. Add `&& members_injective fn`
   to the `cat` condition (1010-1012). Non-injective families then use the plain `fan_ladder` from `c0`.
   The runtime is the same, without the cat peak, and with fewer later-refusal risks. GE2021 stays
   byte-identical.
3. **Space statement.** "Data register unchanged" holds. But the per-member extraction slots re-extract
   the same LP24 block once per member (about 1480 times per round). In the listing that is
   24 × 2049 × ~3.8k SSA ancilla frames, and the same number of syndrome bits per fan-out. Live counts
   stay bounded only because the slots are serial. State this, together with the decoder and
   classical-bandwidth load of 2049 slot decodes per round. Charge it; do not assume it away.
4. **The verification level of the R1 side is not stated.** The time saving in Phase 1 comes from R1
   `fuse-fanout`. That pass is VQECᴿ (`QPPM_TO_QEC_PASSES.md:1087`, `optional_passes.ml:57`): it is not
   in the Lean-verified chain (`MergedBlock` has no family, l.1143), and "distinct targets, c ≠ t(v)"
   are counted as obligations (`rules1.ml:1919-1920`). The owner already approved it in GE2021's opt
   list. Even so, the design must say explicitly what verifies it: the `fused_cx.ml check_fanout`
   dense-state test, the obligations, and C2 instances on the R2 side. It must also discharge the
   "distinct targets" obligation for CainXu (consecutive logicals base+i are distinct), not leave it
   counted.
5. **Owner and lane.** The newer substantive commits to `sysc_expand.ml`/`sysc_templates.ml` are
   f3439200, 6a70e9b3 and e976e7ad: multi-code layouts and yoked cold storage P1-P4. These are later
   than 23fe3052 and e5f5d31b. Coordinate with that lane as well as with formalrv-45. Also,
   `under_unit_facts` lives in `sysc_templates.ml:679`, not in `sysc_expand`. Using it from
   `members_injective` needs a move or a copy, and a fact-dependent `exact` result is not memoized.
6. **Phase 2 definition gaps** (owner approval needed anyway):
   - the masked block-product needs a Z on cq iff an odd number of selected rows are negative;
   - it must be restricted to one Pauli kind per op, or Y phases must be handled;
   - C2 must compute the product independently, as the design says;
   - the run-time GF(2) job's bandwidth must come from the machine, not from a reaction time. The design
     already notes this.
7. **Effort is optimistic.** 4-5 days assumes no hidden refusals. The design itself lists L2 census, C5
   and C6 spans as likely next refusals behind the first one, and each CainXu full compile is about
   3.5 h, one at a time. 6-8 days is more realistic. Issue 2 removes the C5 cat risk.
8. **Test details.**
   - LP2 needs `--codes-from` with a file that declares LP2; `--code LP2` alone will not find it.
     `MultiLogical.qec` holds the code block, but the test needs its own stage folder.
   - Add a mutant that registers `family_binders` but keeps C2 green. It shows that the time-overlap
     hazard is caught only by the guard chosen in issue 1.
   - In the CainXu acceptance, add three requirements:
     - "C6 trips unverified" lines for the fused units are 0, or are listed explicitly;
     - "C2 family instances > 0", with straddling instances;
     - the side-condition line for `cPrepMasked` is absent.
9. **Side finding.** `Resource/System/Full/README.md:14` lists `--opt fuse-fanout` in the installed command.
   But l.21-26 say it was dropped, and the installed `CainXu2026.qec` has no `PROD` family. The README
   command is inaccurate and should be corrected.

## What is right

- The fix is general (P2/C2), with no `.prog`, language or VM change in Phase 1.
- It turns an assumed side condition into a proved fact, or into serial execution.
- It honestly reports ×1.19 rather than the report's ×1.43.
- Phase 2 is correctly flagged for owner approval.
