# Review of S4 design `fan-ladders` (2026-10-05)

Verdict: NEEDS_CHANGES. The core arm rule is sound. The design leaves the caller-side workspace obligations unchecked and overstates the speed-up. It also cites one legacy test and misses one header edit.

## Confirmed against the code
- `ladder_alt` sysc_expand.ml:364, `ladder_helper` :369 (formals sel, cq, dbase), `dispatch` :903, `round_of` :911, `cat_checks` :498, cat literal-only gates :1010-1017, `None, None -> round_of` :1041. All as described.
- C2 `check_dispatch` sysc_templates.ml:628-667 and the comment :565-576. L1 `check_dispatch` sysc_listing.ml:298-359. P6 `Cases` max-arm sysc_schedule.ml:2204-2232; `apart` :280-283.
- The CainXu listing has only data helpers: `logicalLadderZ` (124 refs), `X` (59), `Y` (5), and no `...LogicalAncilla`. Risk 1 (port helpers) therefore does not affect CainXu.
- `Ladder.lean` has `ctrl_list_prod` (:51) and `ctrl_neg` (:57).
- Legacy `rules2.ml:2295` `cat_check` exists, behind the `FORMALRV_CAT_CHECK` flag.

## Soundness: the arm rule
The one-variable GF(2) copy tracking is exact. In the branch cq = c, each control holds s(x)*c; CNOTs between controls permute basis states, and a C-P is diagonal on its control. So, given workspace |0> on entry, the arm equals ctrl(±K[j]) with the workspace returned to |0>. The rule must be an in-order walk; today's C2 test uses `List.partition` and ignores order, so it cannot just be patched. L1 sorts by (at, ord) and `hold` refuses overlapping uses of a qubit, so the time order is well defined.

## Problems
1. **Unchecked caller obligations (soundness of the composition).** The arm rule is correct only if `cw..cw+M-2` is |0> on entry, lies inside a live group of width >= M-1, and is disjoint from cq and from the block. Nothing refuses a caller that violates these:
   - C2/L1 check the helper alone.
   - The merge certificate (`cert_loop`) uses inline ladders from c0, not the call.
   - C5 is cited, but at CainXu's point C5 only reports: 40 allocation separations are unproved (report).

   Needed: a refusing caller rule in C2 and L1. The `cw` argument must be the base of a group requested in this unit, of width >= the helper's literal max offset + 1, and touched only by fan-ladder calls between request and release, so it is |0> by induction. As with cq today, its disjointness stays a stated P4/C5 side condition.

   Alternative: hoist one workspace per merge, as the hoisted cat at l.963 does, and reuse it across all 24 rounds. The rule proves the workspace returns to |0>, and this also removes the 100 us request (`reset_ns`) per round.

2. **P6 serialises cq against cw: the effect is overstated.** cq and cw are different signatures in the same ancilla space, and the helper has no facts relating them. So `apart` fails and `ready` waits for the latest write on the other signature (sysc_schedule.ml:290-297). With k_0 = cq:
   - every doubling layer contains an op on cq, so each fan layer roughly doubles;
   - chunk 0, controlled by cq, serialises against the cw chunks.

   Estimate: about 44 gate layers per Z arm (0.88 ms), not 22. The round becomes about 1.8-1.9 ms instead of 1.40 ms, the CX about 0.15 s (×10.5-11), and the program after S1-S3 about 1.05-1.1e5 d, just outside the report's 1.0-1.5 ms band.

   Fix (general, no rule change): root the tree in the workspace. Use one CNOT cq -> cw+0, fan within cw (one signature, so P6 tracks it per cell), put every chunk on cw, then unfan and one CNOT back. cq then sees only 2 CNOTs and the Z. The rule already covers this: cq's copy is moved into cw. That brings the arm back to about 2*log2(m) + ceil(w/m) + 2 layers.

3. **Wrong test reference.** `surgery_semantics.ml:345` `check_dynamic_logical` runs **legacy Rules2** (`compiled` at :267 calls `Rules2.merge_circuit`), not the staged compiler. Its state-vector interpreter also fails on "release of live unmeasured" (:183), which the workspace release would trigger. The staged k=2 symbolic example is the corpus input cited at QEC_TO_SYS_PASSES.md:977, which runs through `sysc_listing_mutants` (a .qec input, with no built-in "k = 2 symbolic" program). A staged state-vector check of the emitted arm is needed: reuse the interpreter, accept a workspace whose state is verifiably |0>, and use test 2 (stabilizer simulation).

4. **Missing edit.** The gadget header totals for derived helpers are built at sysc.ml:686-697 (`t_anc = (block) + (cq + 1)`); listing line `logicalLadderZ[... ancilla: cq + 1 ...]`. It must cover cw, for example `cq + 1 + cw + (M-1)`, which is a bound in the existing syntax. The design names only `derived_contract` (:722-751).

5. **VM risk is smaller than stated.** `ftq_vm` (`sysprog.py`, `ocaml/resource_vm.ml`) has no unmeasured-release rule, and L1 `walk_line` accepts it. Only the test interpreter in item 3 refuses. Keep the Z-readout fallback out unless needed: it costs 400 us and adds records, which breaks the "no new records" property.

6. **Smaller points.**
   - Max/mean arm ratio: the w=128 arm is 14 layers and the mean is about 19, so the ratio is about 1.15-1.2, not 1.1.
   - Listing growth: per-chunk routes add about m route lines per arm, about +1.1 M beyond the 2.3 M CNOTs. L1/C2/K6 time and memory grow, and compiles must stay one at a time.
   - Owner attribution: every commit is "John ye", so the formalrv-45 lane comes from the memory notes, not from git.

## Rules
- General, optional P2 pass in the existing syntax: OK.
- Verified by translation validation (C2 + L1): OK for the arm, once item 1 adds the caller rule.
- No .prog/.qppm/.qec change, so no Lean semantic proof breaks.
- No owner approval needed. Exact per-arm spans, correctly, are not proposed.
- The non-FT caveat is stated correctly.

## Effort
5-7 days rather than 3-5: the caller rule in two checkers, the totals edit, the root-in-workspace scheduling, and a staged semantic test. The Lean lemma is +1-2 days.
