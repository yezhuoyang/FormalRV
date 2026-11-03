# Jacinto2026: the paper's undemonstrated claims, for the gap attribution

[Inputs](../README.md) · [Feature closure](../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md) · [Two-lane split](../../../../../../docs/maintenance/CLOSURE_SPLIT_2026-11-02.md) · [Premise layer](../../../../../../docs/design/PREMISE_LAYER.md)

The inventory for the per-paper gap attribution (owner decision, 3 November 2026; method in [#27](https://github.com/yezhuoyang/FormalRV/issues/27#issuecomment-6605721869)). It lists every claim the paper relies on, without demonstrating it, that bears on the runtime or the qubits. Line numbers are in arXiv:2504.08891v2's source (`Library/2504.08891/src`).

Each claim has one of four classes:
- **(a)** already a value of [`monolithic.machine`](../monolithic.machine) or of [`Closure_services`](../Closure_services/);
- **(b)** expressible with an existing premise kind (`bridged_measure`, `in_block_measure`, `one_round_prep`);
- **(c)** needs a new premise kind;
- **(d)** the paper states no cost, or the claim is not an operation the premise layer can price.

| Claim | Where | Stated cost | Class |
|---|---|---|---|
| Two CCZ factories, factory 4 of the two-level synthillation protocol (F19) | `Resource_estimation.tex`:41; `appendix_magic_state_v2.tex`:49, 88, 90 (`tab: factories`, after Litinski 2019) | 69,716 qubits, 109.3 code cycles per state; the factory's inside is simulated, not built | (a): `factories: 2`, `factory_ccz` with a 70,317-qubit workspace and a 109,300 ns latency |
| Code cycle `t_c` = 1 µs (F23) | `main.tex`:35; `Resource_estimation.tex`:22 | 1 µs per syndrome round | (a): gate, measurement and reset times that give a 1,000 ns round |
| Measurement and classical control in `t_r` = 10 µs (F24) | defined in `appendix_magic_state_v2.tex`:157; the value appears only in the author code (`LowLevelOpts(tr=10e-6)`) | 10 µs | (a): `decoder_latency_ns: 10000` |
| Fix-ups at their expectation: 1.5 expected CNOT or CZ corrections per Toffoli on a reactive controller (F09) | `appendix_magic_state_v2.tex`:159, 173 (`T_CCX = 7d + 1.5 T_CX + t_r`, with `T_CX = 4 d t_c` at `appendix_lattice_surgery.tex`:24) | 1.5 × 140 µs = 210 µs per Toffoli at d = 35 | (c): a new kind, `expected_fixup`; see below |
| Compact nearest-neighbour layout with patch moves (F22) | `Minimalist_architecture.tex`:134 | the CNOT at `4 d t_c` "in this layout", with no full schedule and no cost for the moves | (d); a credit to the paper, since modelling the moves would slow our figure |
| Decoders and classical bandwidth (F26) | `Introduction.tex`:117 (an MWPM decoder) | no count and no bandwidth | (d); our values are non-binding |
| Coset deviation per step (F31) | the coset representation's deviation bound, App. on Shor | a deviation per step, summed linearly | (d) for the premise layer: a success-model claim, not an operation. Its linear count does not follow from the deviation bound (`PaperPointCompl.linear_count_not_implied_at_point`); it bears on expected time through the shot count |
| Seam surgery, the 377 + 2 processor chain, the Bell-pair service (F18, F27, F28) | `Definition_seam.tex`; architecture appendix | outside the monolithic point | not priced at the audited point |

So no claim of class (b) exists. With no new kind built, A (the closure recipe plus every stated premise) equals C (the closure recipe).

## The draft for class (c): `expected_fixup`

[`monolithic_premise.machine`](monolithic_premise.machine) is the monolithic machine plus `spec premise.expected_fixup`.
- **Latency:** 210,000 ns, the paper's 1.5 `T_CX` at d = 35 and `t_c` = 1 µs.
- **Workspace and services:** 0. These are **ours**; the premise holds the blocks its corrections name.

The lowering was built after this draft, in the shared batch 048b629fa (`--opt premise=expected_fixup`, with `expected_fixup2` for a two-correction run; `docs/design/PREMISE_LAYER.md`). The paper-point A run with it is pending. The sketch it was built from:
- **What it matches:** after each CCZ injection, the group of record-guarded CZ corrections, three in `jcAdder`'s cells and two in a lookup node's AND. Each is guarded by a fresh X-measurement record of the injection, `when c[r]: CZ …`.
- **What it emits:** one premise op naming the corrections' blocks, at the declared cost of 1.5 CNOTs for the cell's three corrections. A two-correction group (a node) would get its own declaration at 1 CNOT, since the paper states 1.5 only per Toffoli.
- **Order:** the records the corrections read must still be complete before the op starts, so the op waits for the injection's decode, as today.

A figure compiled this way is `conditional_on_premises`. Its difference from C is the paper's claim that a reactive controller applies only the corrections that fire.
