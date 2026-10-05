# S4 design: fan-out ladders for dispatched logical measurements (`--opt fan-ladders`)

Read-only design, 2026-10-05. No build, compile or VM was run. Numbers are MODEL from the report
`FormalRV/Audit/CainXu2026/Resource/Reports/CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md` (s4.3, s4.4, s5).

## 1. What is slow, exactly (code reading)

- Every CainXu merge has a symbolic logical index. `Sysc_expand.expand_merge`
  (`compiler/lib/qec_to_sys/sysc_expand.ml:880-1096`) emits, per round,
  `H c0; Call logicalLadder<K>(sel, c0, dbase); CNOT c0->h; Meas X c0; H c1; CNOT c1->h; Meas X c1`
  (`round_of`, l.911; `dispatch`, l.903).
- The helper `ladder_helper` (l.369) is `Cases(sel, j -> ladder_alt j)`; `ladder_alt` (l.364) is the
  row's controlled Paulis, all from the single control `cq`. So arm j is w_j gates in series on `cq`.
- P6 charges a `Cases` at its longest arm (`sysc_schedule.ml:2204-2232`). LP24 Z: 1,532 gates =
  30.64 ms per call, charged for every representative (mean/max 2.09x Z, 3.14x X; report s4.3).
- `cat-checks` does not apply: its family branch needs a fan (`mfan`) with literal fixed factors
  (l.1010-1012) and its literal branch needs every factor literal (l.1015-1017). A dispatched
  factor always falls to `None, None -> round_of ladders` (l.1041).
- Legacy R2 had the same idea in scratch (`legacy_r2/rules2.ml:2295-2351`, `cat_check`; and
  `FORMALRV_CAT_CHECK` fan families l.2419-2530): spread the check qubit into a doubling tree of
  helpers, ladder `cat_chunk` sites from each, unspread, read helpers in Z. It was under env flags,
  never checked; no checker in R2.

## 2. The change

New optional pass `fan-ladders` (P2, off by default, general: any code, any dispatched factor).

Arm j of `logicalLadder<K>[LogicalAncilla]` becomes, for its own literal fan size m_j:

```
F_{m_j}   : ceil(log2 m_j) doubling layers, CNOT k_i -> k_{i+2^l}, k_0 = cq, k_i = cw + (i-1)
L_j       : row K[j]'s sites cut into m_j chunks of ceil(w_j/m_j), chunk c controlled by k_c,
            emitted chunk-major (P4 then gives each chunk its own route bundle)
F_{m_j}^-1: the layers in reverse
Z cq      : iff the row is negative (unchanged)
```

- m_j = argmin over powers of two m <= cap of 2*log2(m) + ceil(w_j/m); cap = min(256, machine
  gate capacity). The helper gains one formal `cw`; workspace width M-1 = max_j m_j - 1 (literal,
  from the code). m_j = 1 is today's arm exactly.
- Caller (`expand_merge`, `dispatch`): per round, `Def (fresh "fanw", M-1, GPhys)` and pass its base
  as `cw` (as `cat_round` already does for its literal cat, l.948). P4 `lifetimes` requests it
  before the call (request = fresh |0>) and releases it after.
- No new records, no decode, no parity: the arm is still exactly controlled-K[j] from `cq`, so the
  merge round, its C2 certificate and the template lemma are untouched. This is the main reason to
  prefer the coherent fan-out over a measured (Shor) cat for dispatched helpers: a measured cat
  would make the helper write records and change the merge's outcome (parity of m bits), which the
  helper interface and the merge certificate do not have.
- Derived contract (`sysc.ml:745-751`): qubits `helper_n + 1` -> `helper_n + M` (block, cq, cw).
- Files: `sysc_expand.ml` (ladder_alt/ladder_helper/dispatch, option flag beside `cat_checks`),
  `sysc_templates.ml` (`check_dispatch`, l.628-667), `sysc_listing.ml` (L1 `check_dispatch`,
  l.298-359), `sysc.ml` (option parsing, derived contract), `docs/design/QEC_TO_SYS_PASSES.md`
  (s4.2a + s4.6a), mutants in `compiler/test/sysc_listing_mutants.ml`.

## 3. Soundness: the invariant and its checker (translation validation)

Rule (per arm, linear in its gates), replacing the "every gate controlled by cq" test in both C2
`check_dispatch` and L1 `check_dispatch`:

```
state s : control -> {0, 1}     s(cq) = 1, s(cw+i) = 0 for i < M-1   (cw fresh |0>)
CNOT a b, a,b controls          s(b) := s(b) xor s(a);  b <> cq
C-P a t, a control, t block site  require s(a) = 1;  collect (t, P)
Z a, a control                  require a = cq   (sign)
anything else                   refuse
end                             require s(cw+i) = 0 for every i;
                                collected sites sorted = declared row, no site twice (as today);
                                #Z on cq = row negative (as today)
```

Why it is exact: on the control register's computational basis, in the branch cq = c every control
holds s(x)*c, because CNOTs permute basis states by XOR and a controlled Pauli is diagonal on its
control (|0><0| (x) I + |1><1| (x) P). A C-P from a control holding c applies P^c to the data.
Targets lie on the block, disjoint from the controls. So the arm maps
sum_c a_c |c>|0...0>|psi_c>  to  sum_c a_c |c>|0...0> (+-K[j])^c |psi_c>,
i.e. it equals controlled-(+-K[j]) on cq with the workspace returned to |0> (Paulis on distinct
sites commute, so chunk order is immaterial: `Ladder.ctrl_list_prod`; sign: `ctrl_neg`).
Everything the merge certificate assumes of the helper (the C2 comment at
`sysc_templates.ml:565-576`) still holds. m_j = 1 degenerates to today's rule, so the existing
corpus is re-checked by the new rule.

Guards already in place that keep covering it: C2 (IR) and L1 (listing) both re-check every arm;
C5 checks the workspace group's addresses are distinct from other live ancillas (the caller's
fresh SSA group); P4/`⊢wc` checks route-before-gate and request/release; C6 checks spans and
capacities (gate parallelism m_j against the machine's gate capacity); K4-K6 keep the units'
operations after P4-P6.

Side condition (same as today's `cq`): in a `LogicalAncilla` helper the workspace and the port
block share the `ancilla` register; their disjointness is the caller's (C5), not provable inside
the helper.

Lean (optional, 1-2 days): `Ladder.fanout_ctrl` in `FormalRV/Compile/SysPasses/Ladder.lean`:
the copy network conjugating per-copy controlled ladders equals `ctrl` of the product on the
workspace-|0> subspace. The checker above is the guard; the lemma states why it suffices.

Out of scope (owner rule: compiler verification scope is ideal): fault tolerance. The coherent
fan-out spreads a single control fault onto up to m data chunks; the measured-cat (Shor) form with
flag readout is the FT one. Today's serial single-ancilla ladder of weight 1,532 is not FT
either (hook errors), so neither lowering is an FT claim; the report must say so.

## 4. Heaviest-arm charge

With fan-out, arm spans are 2*log2(m_j) + ceil(w_j/m_j) gate layers: 14 (w=128) to 22 (w=1,532)
at cap 256. The `Cases` maximum then over-charges the mean arm by about 1.1x (was 2.09x / 3.14x).
Exact per-arm spans would need a call span that reads a listing table at the selector, i.e. a
listing/VM change (`case` is charged at its maximum by the VM, DECLARED_TRIP_CLOCKS.md):
NEEDS OWNER APPROVAL and is not proposed now; its remaining yield is <= 10 %.

## 5. Effect (MODEL)

| cap | Z arm (w 1,532) | merge round | x on the round |
|---:|---:|---:|---:|
| 1 (today) | 1,532 layers, 30.64 ms | 31.59 ms | 1 |
| 64 | 36 | 1.68 ms | 18.8 |
| 256 | 22 | 1.40 ms | 22.5 |
| 512 | 21 | 1.38 ms | 22.9 |

- Logical CX: 2 merges x 24 rounds x 1.40 ms + 0.059 s non-merge = 0.126 s (was 1.576 s): x12.5.
- Standalone on today's listing: about 6.41e7 / 12.5 = 5.1e6 days (merge-dominated components all
  scale; the doubled unlookup pitch and QCLA pitch scale with them).
- In the report's ladder (after S1-S3, 1.17e6 d): a 1.40 ms round sits inside the 1.0-1.5 ms band
  of S4, x12.3-12.6, about 9.3-9.5e4 days.
- Physical space: +255 transient ancillas per live merge check (about +7 % of a 3,822-qubit round
  band). Gate parallelism per arm up to 256.

## 6. Smallest tests

1. `Code.two_logical` (k = 2) symbolic-index merge, the example `surgery_semantics.ml:345` and the
   mutants' "k = 2 symbolic logical index" program: compile with `--opt fan-ladders` and a tiny cap
   forced (m = 2 or 4), C2 and L1 accept; listing mutants refused: an unfan CNOT dropped (workspace
   not 0), a chunk gate moved before its copy, a site dropped or doubled, Z moved to a workspace
   qubit, the workspace argument aliased to an earlier live group (C5).
2. Independent cross-check: stabilizer-simulate 3 LP24 arms (rows 0, the heaviest Z, a negative Y)
   on (cq, cw, block) with the C2 `simulate` machinery: controlled-K[j] and workspace |0>.
3. One CainXu gadget: `unaryQROMSegCoh` leaf (one logical CX) with and without the option:
   `logicalLadderZ` gspan 30.64 ms -> about 0.45 ms, merge round 31.6 -> about 1.4 ms.
4. Both VMs on test 1's listing (unmeasured release of the workspace; if a VM refuses, read the
   workspace in Z into an invented band, deterministic 0, off the critical path).
