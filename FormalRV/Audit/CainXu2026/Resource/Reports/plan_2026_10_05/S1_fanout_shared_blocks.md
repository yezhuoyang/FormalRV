# S1 design: fan-out families whose members share a code block (staged `.qec -> .sysprog`)

Read-only design, 2026-10-05. Nothing was built or compiled. Sources read:
`compiler/lib/qec_to_sys/sysc_expand.ml` (expand_merge 880-1096, expand_extract(_multi) 1104-1327),
`sysc_templates.ml` (check_merge 319-411, family_instances 413-563, check_dispatch 628-667),
`sysc_schedule.ml` 1265-1345 (pipeline, `family` flag), `sysc_keep.ml` 1200-1229 (C6 trips),
`qppm_to_qec/rules1.ml` 1274-1369 (`lower_fanout`), `FormalRV/Compile/Code/CanonicalProduct.lean`,
`FormalRV/Compile/SysPasses/Ladder.lean`, `docs/design/QEC_STORAGE_SURGERY_CAPABILITIES.md:38`,
`docs/design/QEC_TO_SYS_PASSES.md` 380-388, 490-506, 1110-1114, the CainXu gap report sections 1, 4, 5, 10.

## 0. Findings that shape the design

1. **No `.qec` language change is needed.** `blocks=distinct(family,block)` in the `canonical_product`
   descriptor is *not* a precondition. It means the merged code keeps each distinct operand block once
   (`CanonicalProduct.lean:7-13`: "The input `q` is the direct sum of the distinct physical blocks, not one
   copy per Pauli factor"). `QEC_STORAGE_SURGERY_CAPABILITIES.md:38`: several logicals of one packed block
   in one product are "Supported by canonical surgery; distinct-parent accounting does not forbid this
   case". Ordinary merges already handle shared blocks (C2 `check_merge` enumerates block partitions). Only
   the staged compiler's *family* path reads the descriptor as "members are distinct blocks" and uses it
   as an unproved assumption. That reading is ours. It appears in three places:
   - `sysc_expand.ml:1047-1049`: the cat path registers the member loop in `family_binders`;
   - `sysc_expand.ml:1192-1194` and `1312-1314`: the family extraction loops do the same;
   - `sysc_templates.ml:476`: C2's emitted-family instances keep only distinct-block valuations.
   Today this is reported as a side condition. It is never proved, even for GE2021. There it happens
   to hold, because k = 1 and the patch is affine in v.
2. **The first refusal is a second, separate limitation.** `member` (`sysc_expand.ml:992-999`) needs a
   literal logical index. CainXu's member index `(rv_database + qecParam8 + v) % 1480` is symbolic. The
   non-family path already dispatches symbolic indices through `logicalLadder<K>` helper calls
   (`dispatch`, 903-910). The family path does not.
3. **R1 already lays out one extraction slot per member** (`rules1.ml:1321-1330`: width = (1 + hi - lo) *
   rounds * |S|). So "extract each member's block, under its mask" is exactly the `.qec`'s band layout,
   even when blocks repeat. No R1 change is needed.
4. **The scheduler trusts `family_binders`.** `sysc_schedule.ml:1282-1291` treats a data access that moves
   with the binder as never conflicting across trips. With shared blocks that is unsound: two trips
   would run gates on the same physical qubits at the same time. This is the real soundness hazard.
   The `blocks=distinct` refusal currently protects against it.
5. **Lean already covers shared blocks for one control.** `Ladder.ctrl_list_prod` holds for any list of
   controlled operators, "on distinct or on the same block" (`Ladder.lean:14-16`). Controlled-P_1, then
   controlled-P_2, from one control is controlled-(P_2 P_1), whatever the supports. For a cat, member i is
   controlled from cat qubit i. On the cat subspace span{|0^m>, |1^m>}, the composition is |0^m>ψ +
   |1^m>(P_m ... P_1)ψ, again for any supports. Program order on shared qubits fixes the product's order,
   and X-type members commute anyway.

## 1. The change (Phase 1: no language or VM change)

All edits are in formalrv-45's lane (`compiler/lib/qec_to_sys/sysc_*.ml`). They form a general P2/C2
generalisation, not a CainXu pass.

### 1a. `sysc_expand.ml`: a proved member-injectivity test in place of the assumed side condition

```
(* members v and v + d (d >= 1) name different blocks: patch(v + d) - patch(v) is exactly c*d, c <> 0 *)
let members_injective (fn : Qec_ast.fan) : bool
```

It uses a fresh natural `d` and `Sysc_lin.exact`:
`fsub (form_of patch[v := v + d]) (form_of patch) = [(d, c)], c <> 0`. A patch with a non-linear atom in
v (`/`, `%`, a table read) gives no such form, so the test fails safely.

- Cat path (1042-1052): register `family_binders v` and push the `family_conditions` string **only if**
  `members_injective fn`. The string is no longer a side condition, because it is now proved: report it
  as a proved fact, or drop it. Otherwise the member loop is an ordinary loop. P6 then uses its normal
  access-conflict analysis, which serialises trips whose dispatched ladder calls may touch one block.
  That gives the "sequential ladders for members sharing a block".
- Non-cat path (`fan_ladder`, 1000-1005): it is already sequential from `c0` and never registered. Only
  the dispatch change (1b) applies.
- `expand_extract` (1291-1320) and `expand_extract_multi` (1176-1200): same rule. Register
  `family_binders` only when the members are injective. Otherwise keep the per-member slots exactly as
  R1 laid them out, which repeats a block's round once per member in it, and leave the loop to P6.
  Extracting a block's base checks again is a stabiliser re-measurement on the code space: no effect on
  the state, only redundant syndrome. It is a superset of the merged code's checks and matches the
  `.qec` band layout. `width_ok` and `bound_all_presence` are unchanged.

### 1b. `sysc_expand.ml`: dispatch symbolic member indices

- `member` (992-999) returns `(f, Lit j | sym l, mask)` instead of refusing.
- `dispatch` gets `?ctl`. The check qubit is `ctl`, not always `c0`, and its address is
  `rv_base_<g> + x` for `QG (g, x)`, as now.
- In both family ladders, a literal j is inlined as today. A symbolic one becomes
  `Call (logicalLadder<K>[__code], [ l(v); cq(v); block_base f(v) ])`. `need_helper` adds the helper once.
  `check_dispatch` already proves each alternative equals the declared row's controlled ladder.
- The C2 certificate (`rep_member`, 1068-1070): for a symbolic member, take representative 0, as `reps`
  does for symbolic fixed factors. Set `mc_dispatched` and keep `mc_parametric = true`.
- `dispatch_limit` does not apply. The helper is written once; the CainXu listing already holds
  `logicalLadderX` with its 1,480 alternatives at L3204501.

### 1c. `sysc_templates.ml`: C2 families as emitted, with shared blocks and dispatched members

- `family_instances`, `inst` (499-510): accept `Call (name, [sel; cq; dbase])` when `name` is a
  ladder helper (`Sysc_expand.is_dispatch_helper`). At the instance, `sel` is literal. Inline that
  alternative's body from `Sysc_expand.dispatch_units`, with `cq` mapped back to `QG (g, x)` through
  `Sysc_expand.group_of_base_var` and `dbase` substituted. This is the call's own body-substitution
  semantics, and the helper is checked independently by `check_dispatch`. Guards and cases stay refused.
- The instance choice (463-480): drop the requirement that all blocks are distinct. Key `chosen` by
  `(size, masks, block partition)`, so each size 1..3 and mask pattern is simulated with all members
  in one block, with two sharing and one apart, and with all apart. Each such partition must be
  reachable from the parameters.
- Valuation candidates: besides `[0;1;2;3;5;6;7;11]`, add `K-3 .. K-1, K, 2K-1` for every literal
  divisor K under `/` or `%` in the member's patch or logical. Without them, LP24's K = 1480 never
  straddles a block boundary.
- When `shape` has more than 6 variables, as `unaryQROMSegCoh` (posBase, posStride, segLen, segStride, W,
  base, tOff, rv_database) may: today the function silently checks 0 instances. Change it to sample
  seeded random valuations (for example 20,000) over the same candidate set. If no shared-block instance
  and no distinct-block instance is found for a family, push an `obligations` line naming it, instead
  of silently passing. This also fixes an existing silent gap.
- The declared product at an instance (522-546) already multiplies rows site by site and cancels
  repeated X on a shared qubit, so it needs no change.

### 1d. Unchanged

R1 (`lower_fanout`), the `.qec` text and descriptor, `.sysprog` syntax, both VMs, and Lean
definitions all stay as they are.

## 2. Why it is sound, and what checks it

| Obligation | How it is discharged | Guard |
|---|---|---|
| A family round measures P_port * prod_{mask} X_{L(v)} even when blocks repeat | `ctrl_list_prod` (any supports) for the single-check path; the cat-subspace composition for the cat path; at instances, a stabiliser simulation of the emitted statements | C2 families as emitted (extended: shared-block partitions, inlined dispatch calls); C2 `check_merge` at representative 0; `check_dispatch` per alternative |
| Each dispatched call is the declared row's controlled ladder | already checked per alternative | `check_dispatch` (C2 l.1) |
| No two gates on one qubit at once | `family_binders` only when members are proved injective; otherwise P6's own conflict analysis | C6 trips (independent: `cells_meet` treats a non-injective patch as possibly equal); K4-K6 keep-checks |
| Repeated extraction of a shared block equals the merged code's extraction | a re-measured commuting stabiliser is the identity on the code space; per-member slots are the `.qec`'s own band | L2 census (rounds per family member, `QEC_TO_SYS_PASSES.md:900`); L3 decode-after-write (masked slots are already handled, `:928`) |
| GE2021 and Gidney listings unchanged | their families have affine patches, so `members_injective` holds and the code path is identical | byte-identical regeneration (test 4) |

No new Lean theorem is needed for Phase 1. Optional and cheap: a lemma `cat_ctrl_prod` in `Ladder.lean`
for the cat-subspace composition. Today that step rests on C2 instances plus template uniformity, as
the existing cat path already does.

## 3. Effect on CainXu (MODEL on the report's COMPILED constants)

Per lookup CX today: ZZ merge 0.758 s + XX merge (member X ladder at the heaviest arm, 29.72 ms × 24)
+ patch ≈ 1.576 s. In the fused family, a member costs only its share of the XX merge:
24 × 29.72 ms + 24 × 0.951 ms (its block's extraction slot) = 0.736 s. The ZZ merge, port readout and
patch are paid once per address (≈ 2.3 s) instead of once per word bit.

| | lookup component | program | factor |
|---|---:|---:|---:|
| today | 19.385 M d (30.2 %) | 64.13 M d | — |
| Phase 1, applied first | 9.05 M d | 53.8 M d | **1.19** (lookup 2.14×) |
| Phase 1 after S2 | 9.05 M d | 14.73 M d (from 25.06 M d) | **1.70** |
| report's S1 assumption (one fused CX per address) | ≈ 0 | 44.75 M d | 1.43 (4.4 after S2) |

Phase 1 alone does not reach the report's S1 factor. The member ladders still run one after another,
each at its own representative weight. The ladder's gate count is unchanged; what goes is the ZZ merge
per bit. Space is unchanged in the data register. One LP24 logical-ancilla block per fan-out replaces
one per CX, which is fewer.

### Phase 2 (NEEDS OWNER APPROVAL: `.sysprog` language plus both VMs)

This is the step that realises the 1.43 / 4.4 factor. It adds a masked block-product ladder op: one
controlled ladder per block of the XOR of the selected members' rows, so at most n = 5,278 CNOTs per
block per round, instead of the sum of the members' weights. In the listing it reads, for example,
`ladder X cq onto LogicData block b over v in [lo,hi) if mask(v) rows logical(v)`.

- Semantics: CNOT(cq → q) iff parity_q = XOR over selected v with patch(v) = b of [q ∈ supp X_{L(v)}].
- Cost: n gate slots per block, plus a classical GF(2) job of (members × row weight) bit-ops, charged at
  the classical bandwidth. It is never a free reaction time: the mask is a table bit (`T` is unbindable),
  so the parity is computed at run time.
- Needs: a parser and printer in OCaml and in Lean (`QParamSys/Parser.lean`), the OCaml and Python VMs
  (charge, footprint = the block), C2 (simulate the op at instances, product computed independently),
  and the L2 census.
- MODEL effect: ≈ 4–9 s per address (1–3 blocks, ladders of n) against 3,228 s today. Lookup becomes
  ≈ 0.2 % of today's. Program ×1.43 if applied first, ×4.37 after S2.
- It also survives S4. Under S4, Phase 1's members still serialise per block, while Phase 2's per-block
  product is one ladder that S4's parallel lowering can split.

Do not count on cross-block concurrency for the lookup. Its target index
`posBase + posStride·((W-j-1) mod segLen) + segStride·((W-j-1)/segLen)` is not provably monotone without
gadget facts, so grouping members by block statically is fragile. Even when it applies, the gain is
at most ≈ 2048/1480 = 1.4× on the ladder.

## 4. Effort and owner

- Owner: **formalrv-45** (the `sysc_*` lane; the last real commits to `sysc_expand.ml` and
  `sysc_templates.ml` are 23fe3052 "C2 on emitted family merges" and e5f5d31b, before the 77733f0f
  stage-folder move). R1 is untouched.
- The CainXu `.qec` regeneration with `--opt fuse-fanout` touches the audit artifact
  (`FormalRV/Audit/CainXu2026/CainXu2026.qec`). Snapshot it first, and coordinate with whoever installs
  CainXu stages. That was formalrv-45 per `System/Full/README.md`.
- Phase 1: about 4–5 days. 1a: 0.75 d. 1b: 0.75 d. 1c: 1.5 d. Tests and corpus: 1–1.5 d. The CainXu
  fused `.qec` plus one full staged compile (about 3.5 h) plus reading the checker report: 1 d.
- Phase 2: about 7–10 days after approval (syntax and Lean parser 2, two VMs 3, C2/L2 2, tests 2).

## 5. Risks

- **Later refusals** hidden behind the first one: L2 census of ladder calls inside masked family loops,
  C5 for the symbolic-size cat with dispatched members, C6 spans for the `/`/`%` patch presence. Find
  these by compiling the fused `cPrepMasked` and `unaryQROMSegCoh` units alone before the full program.
- **C2 cost:** simulating LP24 instances (n = 5,278, rows up to 1,486, 24 rounds, ≤ 3 members, up to
  about 3 × 8 mask and partition keys) is comparable to today's 287 merge shapes. Fine, but measure it.
- **The emitted-family check for wide shapes** is sampled, not exhaustive. State it as such. The
  uniformity argument for sizes above 3 is unchanged and remains the open part.
- **Byte-identity:** a family whose patch is affine but whose `exact` form is only provable under facts
  could flip to the sequential path and change GE2021 or Gidney listings. Test 4 catches that. If it
  happens, evaluate `members_injective` under the unit's facts (`under_unit_facts`).
- **Report wording:** the "side condition: members are distinct blocks" lines disappear from GE2021's
  report, because they become proved. The listing is unchanged.
- **Overstating:** report S1 as Phase 1 = ×1.19 (×1.70 after S2) until Phase 2 is approved and built.
  The report's ×1.43 assumed a cost Phase 1 does not deliver.

## 6. Smallest tests that show it works

1. **Unit test, one gadget, k = 2 code.** The corpus code `LP2 [[6,2,2]]`
   (`FormalRV/Examples/ResourceComposition/MultiLogical.qec`: logX[0] = X0X1, logX[1] = X1X2X4, which
   overlap on qubit 1). Use a gadget `fanMasked(ctrl, base, cst, n)` with
   `for i < n: if (cst >> i) % 2 = 1: <ppmc CX(q[ctrl], q[base+i])>`, the `cPrepMasked` body,
   through `prepare_qec --code LP2 --opt fuse-fanout`. Members `(rv_database+base+i)/2`,
   `%2`: shared block, straddling and cancelling rows. Then:
   - P2 with and without `cat-checks`: no refusal;
   - C2 families as emitted reports at least one shared-block instance per size;
   - a dense-state check in the style of `compiler/test/fused_cx.ml` `check_fanout`: for every table
     (cst ∈ 0..7) and basis input, every branch equals the ideal masked fan-out.
2. **Corpus example** `FormalRV/Examples/FanoutSharedBlock/` (a stage folder: `.qppm`, the generated
   `.qec`, `.machine`, `.sysspec`) with a `main` that calls the gadget at literals (ctrl = 0, base = 1,
   cst = 0b101, n = 3). Run `python scripts/check_staged_corpus.py FanoutSharedBlock`: both VMs admit, and
   L1-L3/C/K pass.
3. **Mutation controls** (`compiler/test/sysc_listing_mutants.ml`). Each must be refused:
   - drop one member call;
   - swap a member's selector to another representative;
   - force `family_binders` on the shared-block loop, so two members' ladders overlap in time on one
     block (expected refuser: C6 trips, or P6 superposition). If this one is accepted, that is a checker
     gap and must be reported, not waived.
4. **Regression:** regenerate the GE2021 and Gidney2025 listings and confirm they are byte-identical
   (md5), and the corpus is 65/66 as before.
5. **CainXu:** regenerate `.qec` with `fuse-fanout`. Run the staged compile on the fused `cPrepMasked`
   and `unaryQROMSegCoh` alone, then the full program (about 3.5 h, one heavy run at a time). Expect C2
   families above 0 instances and the lookup component ≈ 9.05 M d, which is the 1.19 check of this model.

## 7. Approval summary

- Phase 1: no language change, no VM change, no `.prog` change. It is a general P2/C2 generalisation.
  It also replaces an assumed side condition with a proved one.
- Phase 2: **a `.sysprog` language and VM change; propose it to the owner.**
