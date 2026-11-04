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

So no claim of class (b) exists, and A (the closure recipe plus every stated premise) is C plus the one class-(c) premise, `expected_fixup`.

## Class (c): `expected_fixup`

[`monolithic_premise.machine`](monolithic_premise.machine) is the monolithic machine plus two premise specs:
- **`spec premise.expected_fixup`:** latency 210,000 ns, the paper's 1.5 `T_CX` at d = 35 and `t_c` = 1 µs, for a group of three corrections (a Toffoli's).
- **`spec premise.expected_fixup2`:** latency 140,000 ns, **ours**, for a group of two corrections (a lookup node's AND): 1 `T_CX`, our reading of the paper's 1.5 per Toffoli, since the paper states no cost for two. No group of two occurs at the paper point: each lookup node's AND in `jcQROM` is a CCZ injection with three corrections. The run uses it 0 times and the figure does not depend on it. It is declared because `--opt premise=expected_fixup` enables both kinds.
- **Workspace and services:** 0 for both. These are **ours**; the premise holds the blocks its corrections name.

The lowering is in the shared batch 048b629fa (`docs/design/PREMISE_LAYER.md`).
- **What it matches:** after a CCZ injection, the run of consecutive record-guarded surgery corrections, `when c[r]: …` with a merge in each body.
- **What it emits:** one premise op on the data blocks the merges name. The records the bodies write (the merge outcomes and logical readouts) are written at its end.
- **Order:** the op starts after a classical read of every record its guards read, so it waits for the injection's decode, as the guards did.

## The A run (3 November 2026)

- **Recipe:** C's, the closure recipe at the paper point ([Two-lane split](../../../../../../docs/maintenance/CLOSURE_SPLIT_2026-11-02.md), Jacinto2026), plus System `premise=expected_fixup`, on this machine with [`monolithic.inputs`](../monolithic.inputs) and background maintenance. The QEC listing is C's: the compiler, lane big's #34 fix 3aef26d3f on verify-mac 0dc3004b8, prepares it byte for byte (md5 `f6d0332d`).
- **Compile:** 14 constructions lowered to `expected_fixup`, 0 to `expected_fixup2`. It took 1,200 s and 8.6 GB.
- **Strict VM** (`070b95d3`, `FORMALRV_VM_STRUCTURE_LIMIT=4000000000`): `RESOURCE_VALIDATED`, `conditional_on_premises`, at **1,487,740,536,997,510 ns = 17.219 d** with 22,790,265 peak qubits (C's peak), in 1,078 CPU-s and 14.3 GB. Listing md5 `a6088939`, machine md5 `966a48ad`, in scratch.
- **Before #34's fix:** at 6b10e7645 (listing `1667396a`) it validated at 1,487,738,672,010,228 ns. The fix starts frame-table updates that follow a guard's last read 1 ns later, which adds 1.9 s.
- **Coverage:** `expected_fixup` runs 1,604,348,336 times, the VM's count of CCZ injections, so each injection's fix-ups are priced once.
- **Per step** (`jcLookupAdd`, contract), C to A:
  - lookup 1.218 s to 1.099 s;
  - adder 1.921 s to 1.680 s;
  - unlookup 0.199 s to 0.162 s;
  - in all, 3.338 s to 2.942 s.
- **C − A = 2.308 d,** 11.8% of C. It is the paper's claim that a reactive controller applies only the corrections that fire, where C reserves all three. That claim is the authors' to demonstrate.
- **Expected time:** 25.83 d (Λ 0.266, success 0.6666, 1.500 attempts), against C's 30.33 d.

A figure compiled this way is never a figure of record.
