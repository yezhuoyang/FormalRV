# Feature closure, started 2026-11-01

[Documentation guide](../README.md) · [Code map](../codemap/README.md)

Work to implement the features of the seven RSA-2048 audits that the feature guide (`Feature.pdf`, 1 November 2026) lists as closable by us. Branch `closure/missing-features`. The stored paper points are not changed by this work: every new pass is off by default and a recipe selects it.

## What the figures mean

| Mark | Meaning |
|---|---|
| **VM** | `resource_vm --validate-resources --require-specs` returned `RESOURCE_VALIDATED` on the listing |
| **compile** | the program contract `qec_sys_staged` derived; no VM verdict |

A compile figure can be refused by the VM later: `transversal-layers` was refused twice in earlier forms. Run factors compare with each paper's published runtime, as in the guide. The figures below predate the batch of 2 November: none of its passes has run on a whole paper.

## Passes added

| Option | Stage | Module | What it does | Test |
|---|---|---|---|---|
| `transversal-layers` | System | `Sysc_expand`, `Address_separation.declare_apart` | a transversal gate declares its two blocks apart, so its pairs start together | `test/qppm_to_qec/transversal_gates.ml` |
| `late-holders` | System | `Sysc_schedule` | the as-late-as-possible pass also moves calls and loops that hold ancillas | no unit test; measured per paper |
| `reset-once` | System | `Sysc_expand` | a destructive readout followed at once by a `prepare` of that block keeps one re-encoding | none yet |
| `frame-layers` | System | `Sysc_schedule` | a loop that only updates Pauli frames overlaps its trips, since frames commute | none yet |
| `merge-prep` | System | `Sysc_expand` | a fresh block prepared right before a merge keeps only its physical layer; the merge's rounds establish its checks | none yet |
| `clone-requires` | System | `Sysc_expand` | a clone-by-value copy reads its `requires` clauses at the values its name records, so its fan-out members are told apart | none yet |
| `transversal-autoccz` | QEC | `Transversal_rules.transversal_autoccz_window` | an AutoCCZ consumption couples by transversal gates and Z readouts | `test/qppm_to_qec/transversal_gates.ml`, state vector |
| `transversal-ghz` | QEC | `Transversal_rules.lower_fanout_ghz` | a table word goes through a measurement-prepared GHZ copy of the control | `test/qppm_to_qec/transversal_gates.ml`, state vector |
| `toggle-fold` | QPPM | `Toggle_fold` | a CNOT right before an X readout of its target folds into a Z frame on its control | `test/qppm_to_qec/toggle_fold_tests.ml`, state vector |
| `read-frames` | QPPM, chain | `Read_frames`, `Lower_fuse.match_reset` | an X readout with a lone frame or no correction becomes a destructive read and reset | `test/qppm_to_qec/carry_fold_tests.ml` |
| `pauli-autoccz` | QPPM | `Pauli_autoccz`, `Ppmc.auto_ccz_axes` | seven π/8 helpers on three commuting Pauli axes become one AutoCCZ consumption | `test/qppm_passes/pauli_autoccz_tests.ml`, state vector |
| `carry-fold` | QPPM | `Carry_fold`, `Cnot_conj` | a Gidney adder's carry CNOTs fold into the next CCZ products; use with `merge-batches` | `test/qppm_to_qec/carry_fold_tests.ml`, state vector |
| `case-windows` | System | `Sysc_schedule` | a `case` or presence loop with a numeric span becomes a segment item with per-block windows | `test/qec_to_sys/case_windows.ml` |
| `call-windows` | System | `Sysc_schedule` | a packed call's accesses sit at the callee's windows; source records are published at their decode | `test/qec_to_sys/call_halves.ml` |
| `exact-clocks` | System | `Sysc_schedule` | a `dyadic-clocks` step keeps a subtracted constant when the step is proved at least that constant | `test/qec_to_sys/call_halves.ml` |
| `stream-records` | System | `Sysc_schedule` | a record band written over at least two rounds decodes streamed; needs `stream-decodes` | `test/qec_to_sys/frame_records.ml` |
| `div-blocks` | System check | `Round_blocks.divided_block` | accepts block argument (x/m)·n when x < count·m, in a family at base 0 | `test/qec_to_sys/frame_records.ml` |
| `rank-copies` | QPPM, `--point` | `Rank_copies` | a recursion with a numeric rank becomes one gadget per level | `test/qec_to_sys/rank_copies_tests.ml`, `test/qec_to_sys/prefetch_ahead.ml` |
| `shape-copies` | QPPM, `--point` | `Shape_copies` | a gadget copy per point value of a formal that reaches a loop bound | `test/qec_to_sys/rank_copies_tests.ml` |
| `prefetch-requests` | QEC | `Prefetch_magic` | a gadget's first top-level request moves to its callers even after other statements | `test/qec_to_sys/prefetch_ahead.ml` |
| `magic-in-apart` | System | `Sysc_lin` | delivered blocks (`rv_magicin<i>`) are apart from the unit's own ancillas | `test/qec_to_sys/prefetch_ahead.ml` |
| `late-requests` | System | `Sysc_schedule` | a request moves toward its use, one factory latency ahead | `test/qec_to_sys/prefetch_ahead.ml` |
| `patch-loads` | System | `Sysc_schedule` | the scheduler charges a patch's maintenance from request to release; the contract sweeps patches with services | `test/qec_to_sys/patch_loads.ml` |
| `replan-once` | System | `Sysc.compile` | admission control stops when a replan repeats the same finding | `test/qec_to_sys/patch_loads.ml` |
| `seam-layer` | System | `Expand_merge.expand_merge` | with `cat-checks`: one cat qubit per product site, so the data contact is one layer | `test/qec_to_sys/seam_rounds.ml` |
| `seam-rounds` | System | `Sysc_seam_rounds`, `Sysc_expand` | a merge's checks and rounds in one loop, the next cat prepared inside the trip | `test/qec_to_sys/seam_rounds.ml` |
| `clone-fan-widths` | QPPM | `Split_residues.fan_bounds` | a gadget copy per word width its calls pass, so the family merge has a literal size | `test/qec_to_sys/seam_rounds.ml` |
| `merge-batches` | QEC, System | `Merge_batches`, `Expand_merge.expand_batch`, `Sysc_seam_rounds.fuse_batch` | a run of surgeries on commuting products, two sharing a block, becomes one `mergebatch`; the staged compiler now accepts it | `test/qec_to_sys/merge_batches_tests.ml` |
| `software-frames` | System | `Sysc_schedule` | a frame update touches a table, not its qubits: surgeries do not wait for it, guards do; the listing's update names no qubit | `test/qec_to_sys/software_frames.ml` |
| `transversal-s` | QEC, R1 | `Transversal_rules.transversal_s_window`, `Expand_states.expand_transversal` | a Z quarter rotation on a k = 1 code that declares S or Sdg without a move is that gate and one round | `test/qec_to_sys/transversal_s.ml`, state vector |
| `record-fanout` | VQEC, R1 | `Fused_fanout.lower_fanout ~select`, `Qec_ast.fan.frec`, `Expand_operands.member_present` | a row of CZs or CNOTs from one control, each guarded by its own record, becomes those records and one product they select (`mask=record c[E]`) | `test/qec_to_sys/record_fanout.ml`, state vector |
| `gradient-readout` | QPPM | `Gradient_readout` | a readout's guarded rotations become one addition onto a phase gradient made once; adds 2G+1 wires with G = 32 | `test/qec_to_sys/record_fanout.ml`, state vector |
| `compact-layout` | QPPM, `--point` | `Compact_layout` | registers named by base parameters take only the wires they touch and share wires between non-overlapping top-level statements; a reused wire is reset | `test/qec_to_sys/compact_layout_tests.ml`, state vector |
| `point-ends` | System check, with `point-checks` | `Declared_spans.closed_at_point` | an end and a span closed at `--point` compare by value; no schedule changes | `test/qec_to_sys/compact_layout_tests.ml` |
| `defer-frames` | QEC | `Defer_frames` | a loop's frame updates move to a loop of their own right after it, when every later operation on their blocks commutes with them; use without `frame-layers` | `test/qppm_to_qec/defer_frames_tests.ml` |
| `carry-ahead` | QPPM | `Carry_ahead`, `Cnot_conj` | a ripple chain runs each trip's trailing CNOTs after the next trip's body; slower at today's prices; not with `pipeline-carry` | `test/qppm_passes/carry_ahead_tests.ml`, state vector |
| `independent-decodes` | System | `Sysc_expand`, `Sysc_schedule` | with `parallel-decode`, a merge's per-block decode jobs start together | `test/qec_to_sys/clone_injective.ml` |
| `factory-supply` | System | `Sysc_machine`, `Factory_decl` | a machine whose factory contract declares `output_period` and `delivery` is compiled under the VM's supply rule | `test/qec_to_sys/factory_supply.ml` |
| `merged_code.exe` | probe | `Merged_code` | the gauging merged code of one logical: exact checks, expansion bounds, distance upper bounds, a `.qec` declaration with extraction; no lowering uses it | `test/qppm_to_qec/merged_code_tests.ml` |
| `merge-grids` | QPPM | `Merge_grids`, `Phase_grid` | two phase grids in a row on the same wires become one, its guards the XOR of both tables | `test/qppm_to_qec/phase_tables.ml`, state vector |
| `pending-release` | QPPM | `Pending_release` | a power-product release keeps its corrections as a table the next phaseup on that address applies | `test/qppm_to_qec/phase_tables.ml`, state vector |
| `half-lookup` | QPPM | `Half_lookup` | a lookup runs over two half products with a wandering AND | `test/qppm_to_qec/phase_tables.ml`, state vector |
| `parallel-copies` | QPPM, System hint | `Parallel_copies`, `Expand_checks.trips_independent` | CNOT trips on separate wires start together | `test/qppm_to_qec/phase_tables.ml` |
| `semiclassical-readout` | QPPM | `Semiclassical_readout` | a coherent inverse Fourier readout is read bit by bit, each controlled phase a rotation guarded by the earlier outcome | `test/qppm_to_qec/semiclassical_readout_tests.ml`, state vector |
| `recycle-exponent` | QPPM | `Semiclassical_readout` | each exponent window is prepared, used and read before the next, on the same wires | same |
| `drop-read-copies` | QPPM | `Semiclassical_readout` | a readout's coherent copy of its outcome onto wires nothing else names is dropped | same |
| `literal-members` | System | `Expand_checks.members_enumerated` | a family over a literal range whose member patch is R + h(v) is proved distinct by counting h over the range, so its members go through the cat in one layer | `test/qec_to_sys/literal_members.ml` |
| `set-bits` | System | `Loop_clocks.selected_bit`, `qec_sys_staged --point` tables | a `case` or presence loop on a bit of a concrete point table lasts its selected arm, read through a printed bits table; with `trip-clocks` a word costs its set bits; a wrong bits table is refused (`STEP_FIT`) | `test/qec_to_sys/set_bits.ml` |
| `merge-maintenance` | System | `Footprints.call_services` | a call of a block's round helper is charged without that block's maintenance load (it is the block's maintenance round); needs the VM rule awaiting approval | `test/qec_to_sys/merge_maintenance.ml` |
| `contact-rounds` | System | `Round_helpers.contact_trip`, `round_helper_named`, `Round_templates.without_contacts`, `Round_helper_check.check_round` | a fused merge's cat contacts run first inside a variant of the block's round helper, sharing its route; slower today, since a call holds the cat over its whole span | `test/qec_to_sys/contact_rounds.ml` |
| `defer-fixups` | QPPM, `--point` | `Defer_fixups` | an in-place CZ fix-up of a measured uncomputation joins a later phaseup grid with a cell on its two wires, when nothing in between has an X factor on them | `test/qppm_to_qec/phase_tables.ml`, state vector |
| `site-blocks` | System check, with `local-rounds` | `Round_blocks.round_blocks` | L2b reads a formal every call of its gadget passes as one literal, so a moved stream-in call names one block | `test/qec_to_sys/stream_z_tests.ml` |
| `pending-release` (extended) | QPPM | `Pending_release` | also a release inside a guard whose grid follows it (an untaken guard's records read 0), and formals the hygiene renamed | `test/qppm_to_qec/phase_tables.ml`, state vector |
| `half-lookup` (extended) | QPPM | `Half_lookup` | its release gadgets carry `x + 1 ≤ t ∧ y + 1 ≤ t`, so `reset-read` applies | `test/qppm_to_qec/phase_tables.ml` |
| `compact-layout` (extended) | QPPM, `--point` | `Compact_layout` | a program whose body is one call is placed from that call's body; registers keep their order | `test/qec_to_sys/compact_layout_tests.ml`, state vector |
| `case-rotations` | QPPM | `Case_rotations` | a readout row's guarded rotations become one rotation per bit, a case over the last m outcomes, rotations past m dropped (at most π/2^(m+1) a bit) | `test/qppm_passes/case_rotations_tests.ml`, state vector |
| `record-cases` | System | `Sysc_record_cases`, `Sys_lines.record_case` | a guard and its negation on one band become one case of two arms from one start, printed `case record`; needs the VM rule awaiting approval | `test/qec_to_sys/record_cases.ml` |
| `ancilla-rotations` | QPPM | `Ancilla_rotations` | a synthesised Z rotation runs on a fresh ancilla and is teleported by one Z⊗Z coupling; the other outcome takes twice the angle on the next level, down to a Pauli frame | `test/qppm_passes/ancilla_rotations_tests.ml`, state vector |
| `root-inline` | QPPM | `Root_inline` | the program body's calls become their gadgets' bodies, so each phase is a statement of the program frame, where the idle cadence sees idle blocks | `test/qppm_passes/root_inline_tests.ml`, state vector |
| `idle_period` machine input | System | `Sysc_machine.idle_period` | a machine's `spec inputs.maintenance { idle_period }` is printed on `spec maintenance` and required as a machine input | Zhou2025 small point, VM |
| `pipeline-carry` on transversal boxes | QEC (R1) | `Spacelike.conjugate_frame`, `Spacelike_chain.trip` | a deferred frame passing a transversal CX, XCX, CZ, H, S or Sdg is conjugated; a box with no two-factor merge teleports by transversal CX and destructive reads | `test/qppm_to_qec/spacelike_transversal.ml`, `test/qppm_to_qec/spacelike_bridge.ml`, state vector |
| `spacelike-trips` | System | `Sysc_schedule` | a spacelike trip keeps a fine footprint, publishes the records none of its items reads at once, and logs its own port windows, so the next trip starts once the carry is handed over | `test/qec_to_sys/spacelike_trips.ml` |
| `shape-copies` (extended) | QPPM | `Shape_copies`, `Code_layout.clone_values`, `Qec_requires` | a copy's `requires` states the values it was made for, so the System prover can use them (Zhou's small point 7,539.5 → 3,007.2 ms) | `test/qec_to_sys/rank_copies_tests.ml` |
| `guard-cuts` | System | `Sysc_schedule` | a guard on one record band is a barrier of its unit, so a reactive run that skips it starts what follows earlier; the worst case can lengthen | `test/qec_to_sys/guard_cuts.ml` |
| `boundary-contacts` | QEC, with `merge-batches` | `Merge_batches` | commuting products with different Paulis on a shared block join one batch, contacts ordered only on shared qubits | `test/qec_to_sys/boundary_contacts.ml` |
| `--frame-contracts`, `--frame-entries`, `--frame-loops` | PSSPC generator | `Pbc_frame`, `prepare_beverland_psspc` | gadget exit frames exported to callers; copies conjugated by an incoming frame; frames across loop trips (residue arms) and equal-frame joins. On Beverland's source the 20 materializations stay | `beverland_psspc_cases.ml` |
| `factory-ancillas` | QEC | `Factory_ancillas` | a fix-up's fresh \|+⟩ ancilla is a block of the magic state its teleport has read in X, with a frame Z on that outcome | `test/qppm_to_qec/factory_ancillas_tests.ml`, state vector |
| `interleave-carry` | QPPM | `Interleave_carry` | Draper's carry tree and its inverse as two interleaved sweeps, 2H + 2 trips against 4H − 2 levels | `test/qppm_to_qec/interleave_carry_tests.ml`, state vector |
| `clifford-frames` | QPPM | `Clifford_frames`, `Pbc_frame` | a body's unconditional quarters are a compile-time Clifford frame, flushed at its boundaries | `test/qppm_passes/clifford_frames_tests.ml`, state vector |
| `level-clocks` | System | `Loop_clocks.dyadic_clock` | with `dyadic-clocks`, a level loop of span (a − v)·c·2^v gets a telescoping step | `test/qec_to_sys/level_clocks.ml` |
| `zone-to-use` | QPPM, `--point` | `Zone_to_use`, `Compact_layout.footprint ~unroll` | a shared address zone reserved as M strides is sized to the one stride the program touches; registers above it move down, and every footprint is re-read | `test/qppm_passes/zone_to_use_tests.ml`, state vector |
| one-basis machine input | System | `Code.with_basis_phases`, `Sysc_machine.check_bases` | a CSS code whose maintenance rounds alternate its X and Z checks on one ancilla set; needs VM rule 5 | `test/qec_to_sys/one_basis.ml` |
| `record-frames` | QPPM | `Record_frames`, `Pbc_frame` | a record-guarded quarter (a CZ fix-up) joins a run-time Clifford frame within its body; later measurements are measured conjugated, with record-selected factors or as two guarded measurements of one record | `test/qppm_passes/record_frames_tests.ml`, state vector |
| `monus-keys`; K6 widths | System, System check | `Sysc_keep` | magic-request depths keyed in one form; K6 compares a range's ends by summands (always on, accepts only what it refused) | `test/qec_to_sys/k6_widths.ml` |

`Expand_operands.port_of` also accepts a block inside a `LogicalAncilla` allocation of symbolic width. A listing that used this was refused before, so no existing listing changes.

## Evaluators and inputs added

- `bin/factory_rate.exe` (`Factory_rate`): production against demand per repeated loop, read at sampled trips, so its figures are estimates. About 1 s and 1.1 GB on the stored GidneyEkera2021 listing, where it reads 341.7 h.
- `bin/service_check.exe` (`Factory_yield`, `Table_delivery`): factory failures and rejections, and table delivery, against an evenly spread demand. Bursts are not covered.
- `Resource/Inputs/Closure_*`: named machine and service inputs that no stored row reads. Each declared value is an assumption and closes no physical claim.
- `bin/distance_budget.exe` (`Distance_budget`): `pick`, the smallest odd distance whose logical failure on the VM's run stays within the budget; `scale`, the machine at that distance by the distance rule. Model: `Beverland2022/Resource/Inputs/Assumed/Closure_distance/`.
- `service_check factory requests=N` (`Factory_yield.reserve`): the per-slot reserve that carries a supply-checked run through a factory's rejections, and its price. Machine: `Pinnacle/Resource/Inputs/Assumed/Closure_supply/`.
- `service_check batch` (`Factory_batch`): the consumed-batch factory's bound, VM runtime + ⌊(R − 1)/b⌋·T, proved in `FormalRV/Resource/Runtime/FactorySupply.lean`; not the VM's verdict.
- `FormalRV/Audit/Zhou2025/Semantic/Compilation/IdleCadence.lean`, `FormalRV/Descent/Passes/Noise/IdleCadence.lean`: the idle-cadence success model (`idleSplit_ge`, `zh_idle_not_cheaper`).

## Status of the 88 closable features

Status after round 4 (2 November 2026), from small examples of each paper's own program only. Owner's audit stance (2 November 2026): we expose the papers' gaps; we do not help the authors. A construction the paper leaves unspecified, unpublished or undemonstrated is recorded as the **authors' gap**, with what it leaves out, and is not our closure; a value only the paper states is the **paper's premise**. Owner's instruction for round 4: implement every feature we can support in principle; verification on the actual papers and bug fixing come later.

- **done**: built as an opt-in pass, unit-tested, and run on the paper's own gadget at a small point (VM `RESOURCE_VALIDATED`), or proved, and covering what the paper prices. A done feature can be slower than without it: then the paper's construction, faithfully built, costs more at our prices, and the entry says so.
- **partial**: part of it, or not yet run on the paper's own program.
- **authors' gap**: we built what the paper specifies; what remains rests on what it leaves out.
- **blocked**: waits for an owner decision.

| Paper | Done | Partial | Authors' gap or premise | Blocked |
|---|---:|---:|---:|---:|
| GidneyEkera2021 | 8 | 1 | 2 | 0 |
| Gidney2025 | 13 | 3 | 4 | 0 |
| CainXu2026 | 5 | 3 | 4 | 0 |
| Beverland2022 | 9 | 2 | 3 | 0 |
| Pinnacle | 3 | 3 | 2 | 1 |
| Zhou2025 | 7 | 1 | 3 | 0 |
| Jacinto2026 | 9 | 0 | 2 | 0 |
| **Total** | **53** | **14** | **20** | **1** |

Round 3 stood at 23, 37, 14 and 14.

- **Done:**
  - GE21 F10, F11, F16, F26, F28; F18 (`literal-members`: the leaf write's members in one layer through the cat, 421 → 37.1 µs a write, small point 20.676 → 14.806 ms); F27 (factory supply at the paper's 28 factories, 135 µs); F29 (`stream-decodes`, `cell-decode`: 20.817 → 19.224 ms).
  - G25 F02 (round 5, owner's approval: the residue system of 20,980 primes, largest first plus one double swap, against the stored 21,696 and the paper's 20,806, installed as `Resource/Inputs/Instance/rsa2048.inputs` from the tracked generator; the Lean witness regenerated by `emit_residue_lean` and every paper-point theorem re-proved at it; the System listing recompiled by the recipe of record, 6.785 d, VM `RESOURCE_VALIDATED` in strict mode, against 7.017 d; the hierarchy's rows 3.619 h, 39.747 h, 44.341 h); G25 F12, F19, F25, F26; F10 and F16 (`half-lookup` with its `requires`, `exact-clocks`: 44.016 ms against 38.750 ms without, the paper's construction at our prices); F18 for Pauli corrections (`software-frames`; a guarded Clifford correction waits for its decode, the paper's reaction premise); F23 (`seam-rounds`, all 148 merges); F27 (supply at 6 × 150 µs; at the paper point it does not fit the stored machine: maintenance 365,806 + supply 112,320 = 478,126 parallel gates against the machine's 461,136 (#33). On `Resource/Inputs/Closure_supply`, with supply on `factory_autoccz` and each service raised by its 6 factories' load (ours), the compile gives 6.978 d, but the VM refuses at 1,153,445 qubits against 1,054,000, the always-on factories' qubits); F31 (the 10 µs decoder plus our transfer term, `derive-decoders`); F34 (the multi-run event, below); F29 (round 7, per-subroutine `compact-layout`: our bug fixed. The carried `requires` paired renamed formals (`qecParamN`) by their numbers, wrong after two hygiene runs or a gone formal (`Qec_requires.pair_renamed`, `test/qppm_to_qec/requires_renames.ml`); under `compact-layout` a carried conjunct false at a call the point closes is dropped (`drop_false_at_calls`). Small point `gOnePrime(0)`: 37,196,427 → 37,351,615 ns, 369,032 → 321,570 qubits, both VM-validated).
  - CX26 F04 (`interleave-carry`, state vector at n = 4–9; no System gain, Lean re-proof deferred), F05 (`level-clocks`: `decQROMCopies` at d = 4, 5,368.2 → 1,978.9 ms), F18 (`factory-ancillas`), F20 (the consumed-batch bound, proved in `FactorySupply.lean`, `service_check batch`); F22 (owner, 2 November 2026: the address zone sized to its use, `zone-to-use`: `cuccaroMAJ(0, 1, 2)` at the paper point 403,970 → 185,570 qubits, runtime unchanged, VM-validated; one check basis, alternating X and Z maintenance rounds (`check_bases`, VM rule 5, owner-approved, installed with the round-5 VM edit): 149,261 qubits on the draft VM; the freed factory qubits for the operation zone are the paper's premise, given only as a total).
  - B22 F21, F29; F10, F19 (existing options; CCZ synthesis free and 0τ are the paper's premises); F12 (`ancilla-rotations`, slower: every correction level is priced statically); F13 (certified words, 3.30 T a request against the paper's 21); F30 (`distance_budget`: the stored row needs d = 17); F31 (proved at the assumed point, `bv_source_success_at_assumed`: the parsed program reads a recoverable outcome with probability at least 0.9958, against the paper's 1; premises only the instance's factorisation, logarithm and period guard, and the declared register `dim = ctrl + 1 + recSlots`; `Composition/Chain`, `Lower`, `Program`, `Point`); F33 (`expected_runs_at_assumed`, 1.259 runs, on F31, independent runs, and the paper's fault model describing the compiled run, which needs F20's fault-tolerant write).
  - P26 F26, F32; F25 (the engine under the supply rule, `jonesFourT` 22.478 → 21.901 ms; its rejection reserve does not fit the paper's footprint).
  - Z25 F19, F20, F21, F31; F14 (`pipeline-carry` across transversal boxes, the bridge qubits, with `spacelike-trips`: slower, 3,864.7 against 3,007.2 ms); F25 (supply at 192 factories); F30 (the 8 ms storage cadence, `root-inline`: 7,373.4 → 7,013.3 ms; `zh_idle_not_cheaper`: at the paper's own premise the cadence cannot raise the success bound).
  - J26 F05, F10, F15, F16, F20, F21; F14 (bits = 2: 26.290 → 14.288 ms, the write one 35-round merge, 40.25 µs, against the paper's 140 µs CNOT); F17 (`seam-rounds`, all 42 merges); F24 (the adder at bits = 3: 4.891 → 2.897 ms; `reset-once` −2.9%, `call-windows` no change).
- **Partial:**
  - GE21 F24: the second child waits for the toggle on the node's AND output; further overlap rests on the paper's d/2-cadence layout (F21, F23). At the paper point, `rank-copies` removes 13.5% of the closure recipe's runtime (270.47 h without it on VM `3e1d8ee4`, 233.90 h with it on `070b95d3`; lane big).
  - G25 F14: `defer-fixups` is built and fires on no site of the paper's program, also now that frames cross gadgets (`Pbc_frame.across`): at the small point it finds 0 sites, since `clifford-frames` takes the quarters into a frame first and the adder's remaining fix-ups have no later grid on their wires. G25 F17: guarded releases defer (39.934 → 38.750 ms); `gLoop1` and `gLoop3Step` still release in place. The release-first half-split grid is not built: it is `half-lookup`'s construction on the phaseup after the release, and `half-lookup` is slower at our prices (44.016 against 38.750 ms). G25 F30: `site-blocks` proves the stream-in's rounds local on a reduced program. At the paper point (20,980 primes, the stored strict recipe plus `site-blocks`) it changes nothing: 586,232,220,930,274 ns, `RESOURCE_VALIDATED`, the stored verdict. L2b keeps every route of the yoked round helper `surfaceRound__YokedSurface2D_d11_w16_ws__inner`, since its calls' window `(rv_database + base + k)/194·34969` is not proved to be one block of the yoked family.
  - CX26 F07, F08: K6 now passes (`canonical_width`, `monus-keys`); the 2-bit readout piece then passes 6 GB in the compile, so no VM verdict. Its added gadgets' contracts sit in a scratch sysspec, not installed. CX26 F10: `record-frames` is built and agrees with the state vector; on the stored program 21 quarters join a frame and none is conjugated, since no gadget measures after its fix-ups; carrying the frame across calls is `--frame-contracts`.
  - B22 F09: `case-rotations` and `record-cases` built, and the record-case VM rule is installed (owner, 2 November 2026; below). The readout row with both is `RESOURCE_VALIDATED` at 839,596,960 ns, against 105,249,730 ns without `case-rotations`, because one certified word per arm needs words for π·o/2^e, o odd. B22 F20: the multi-target write is the fan-out work; any weight in one step is F17, which the paper does not demonstrate.
  - P26 F21: removing the readout needs F13. P26 F27: the prover share; the reaction share is the paper's gap. P26 F29: the fold belongs at the records' producers in each prime's loop 1, not built.
  - Z25 F12: done at QEC (each entry one GHZ fan-out); the `.qppm` form needs a product over a binder, a Lean AST constructor.
- **Authors' gap or premise:**
  - GE21 F25: the spacelike sweep has no cycle-level surgery schedule. GE21 F35: no table generation or delivery rate is stated.
  - G25 F09: n−1 Toffolis omits the carry-out its own F08 reads. G25 F15: no construction absorbs the last carry CNOT at fixed weight. G25 F22: the 25 µs layer is a mock-up; our residual is the cat contact per round (1,325 against 1,175 ns). G25 F35: its deviation step does not follow (`PaperPointMultiRun.linear_count_not_implied_at_point`).
  - CX26 F09, F12, F15, F21: the merged code is built for LP24 (`Merged_code`), but the graph meeting Cheeger ≥ 1 while LDPC, the light basis, a proved merged distance, the decoder and the τs schedule are unpublished ([113]).
  - B22 F11: the paper states no CCZ or AutoCCZ factory (`pauli-autoccz` is built). B22 F22: the factory is given only as totals. B22 F25: the 400 ns round's CNOT order, hook-error argument and X preparation are not given.
  - P26 F09: no optimal tuple is published. P26 F34: no surgery error rate is given.
  - Z25 F08 (lane mac, paper point): `case-rotations` and `record-cases` are built and now checkable by the installed record case, but the truncation that makes one rotation per bit costs at most π/2^(m+1) a bit in operator norm, so over Zhou's 3,029 readout bits it fits the 10⁻⁴ synthesis budget only at m = 26: 2^26 ≈ 67 million arms per bit. One rotation per bit needs the run-time angle synthesized online, which the paper prices and does not construct. Z25 F18: one-round preparation rests on correlated decoding (F28). Z25 F22: no fold S is a data-layer gate of the rotated surface code (`test/qec_to_sys/transversal_s.ml`); the mid-cycle construction is not given.
  - J26 F19: two factories, factory 4 (paper's premise). J26 F31: the linear count does not follow from the deviation bound (`PaperPointCompl.linear_count_not_implied_at_point`).
- **Blocked:** P26 F20 (`merge-maintenance` compiles Pinnacle's fused merges at 21.800 ms; rule 4b as installed credits data blocks only, and Pinnacle's patch rounds are another gadget on symbolic bases, so the listing is still refused).
- **G25 F34, stored row replaced (owner, 2 November 2026: "replace if this is paper faithful").** The paper recovers from s + 1 = 9 samples (Ekerå, DCC 2020); its Assumption 2 is stated per shot (main.tex l.785–792). A run is a useful sample with probability at least 0.9252 before faults (`paper_point_useful_mass`) and `exp(−Λ)·(0.9252 − 2·10⁻⁹·32)` under faults (`paper_point_success_fault`, through `Compilation.rec_success_fault_of_mass`), 0.3253 at the System row's Λ = 1.0451; nine useful runs take at most 27.67 expected runs (at the 20,980-prime instance of round 5; 0.9249, 0.3138 at Λ = 1.0807 and 28.69 runs at the 21,696-prime one). The shot count (`compiler/analysis/system_sensitivity/shot_count.ml`) and the success hierarchy (`FormalRV/Audit/Gidney2025/Resource/Runtime/README.md`) now use this event: the System row's expected time is 188 days (201 days at the 21,696-prime instance), against 4.08 years with one good pair at 1/8. ResourceVC's `figures/expected_attempts.json` still holds the old row.

## VM rules installed on the owner's approval ("Approve all", 2 November 2026)
One VM edit, each rule opt-in by its syntax or option, with a design note and cases. A first independent review found eight holes and two false refusals, a second three more holes (a write after the guard's read or in a skippable arm counted as surely written; one basis reserving the larger of the two streams' decoders and counting base rounds per base round); all are fixed by tightening, each listing a case (`ftq_vm/ocaml/test/cases/review_r5.cases`, `review_r5b.cases`). Rule 4b's credit rests on a stated machine premise: a background round in flight when a program round takes the block is stopped or done. The round-6 drafts, the premise rule and the table count certificate (owner-approved), are merged into the same edit. The third and fourth reviews found three points of the premise rule (a premise in a round body, a name that carried JSON into the verdict, the charge not listed) and certificate checks that wrapped at the machine integers or crashed on an empty certificate, or let two certificates of one table disagree; all are fixed by tightening, each listing a case (`review_r5c.cases`, `review_r5d.cases`). Installing it changes `resource_vm.ml`'s hash and invalidates every stored verdict. No stored row uses any of them.
**Rule 6, the reactive replay, is dropped from this edit (owner decision, 2 November 2026).** It was merged, reviewed six times and made sound by restriction: every replayed schedule written out and checked by the main pass, contracted guarded gadgets, classical memory and coins of a fixed outcome refused. So restricted, it refuses Jacinto's adder (its machine's `decoder_window_rounds` turns classical memory on, and its adder gadgets have printed contracts and run guards), the case it was for. Its code, note, cases, the reviews' listings and runs are archived in `compiler/_scratch/r5-vm-2026-11-02/archive_rule6/`. Rule 7 keeps its number. J26 F09 (and G25 F32, P26 F06, F07, priced at their expectation) stays a design limit of the VM: rule 4 counts no guard there. The replay's earlier small-point result, Jacinto's `a3_base` at 40 samples, 4,313,605 ns against the verdict's 4,891,356 ns, is an uncertified estimate only: it rests on the replay before the sixth review's restrictions, which refuse that listing.
| Rule | For | Design | At a small point |
|---|---|---|---|
| Reactive expected time (`--reactive-uniform`, rule 4; a second pass that never changes the verdict) | J26 F09, G25 F32, P26 F06, F07 | `docs/design/VM_REACTIVE_EXPECTED_TIME.md` | Jacinto's adder at bits = 3, base recipe + `guard-cuts`: 4,802,361 ns, `RESOURCE_VALIDATED`; the reactive bound counts no guard after the review's tightening (a guard's bits must be written by a statement of its frame and no child of it, and nothing open beside it), so it is the worst case. Before the review: 3,783,381 ns from 21 guards |
| Record case (`case record b…:`) | B22 F09, Z25 F08 | `docs/design/VM_RECORD_CASE_DRAFT.md` | the readout row with `case-rotations` + `record-cases` (Beverland's full recipe without `software-frames`, `call-windows`): 839,596,960 ns, `RESOURCE_VALIDATED`, against 105,249,730 ns without `case-rotations`; the arms are certified words over the earlier outcomes, so the row is slower |
| Per-trip idle windows (rule 3b) | Z25 F30 at the paper point | `docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md`, rule 3b | Zhou's small point has no loop at the program frame: unchanged, 7,013,274,680 ns, 100,888 idle rounds with `root-inline`; the paper point needs a paper-size recompile with `idle_period` |
| A data block's round is its maintenance round (`round_credit`, rule 4b) | P26 F20 | `docs/design/VM_MERGE_MAINTENANCE_PROPOSAL.md` | data blocks only; Pinnacle's patch rounds are another gadget on symbolic bases under `maintenance@PinnacleGB254`, so P26 F20 stays blocked (what is missing: the note's last section) |
| One check basis (`check_bases`, rule 5) | CX26 F22 | `docs/design/VM_MERGE_MAINTENANCE_PROPOSAL.md`, `check_bases` | `one_basis.cases` |
| Set-bit certificates of bounded tables (`certificate T pop=… pos=… base=… width=… md5=…`, rule 7; `CERTIFICATE` refusals) | P26 F22 | `docs/design/VM_TABLE_CERT_DRAFT.md` | Pinnacle's `pnLoop1(0)` at P = 1, lean recipe with `table-cert`: 18,405,713,660 ns, 6,888 qubits, `RESOURCE_VALIDATED`, 128 certified words with 525 set bits, unchanged by the third review's checks (exact integers, zero padding; the certificate's premise stated). The same recipe without the certificate, or with the table concrete, did not compile in 3,000 s (the draft's runs). At the paper point the certificate gives counts, not a verdict (the note's last section) |
| Premise (`spec premise.NAME`, the operation `premise name=NAME`; the verdict lists `premises_used` and is `conditional_on_premises`) | P26 F18, F19, Z25 F18 | `docs/design/PREMISE_LAYER.md`, section "The VM's premise rule" | Pinnacle's `jonesFourT`: 22,596,080 ns without premises; 19,951,580 ns with `bridged_measure` (35 uses), 4,567,700 ns with `in_block_measure` (37), 1,923,400 ns with both; all `RESOURCE_VALIDATED`, the last three conditional. A listing that uses a premise its machine lacks is refused (`MACHINE_MISMATCH`). After the third review: each premise used lists what one execution is charged, a premise's name is an identifier, and a premise in a maintenance round body is refused |

Two older false refusals are fixed in the same edit: a timing base whose distance from the inherited one has no free symbol is taken at its value; and a guard whose body runs nothing reads nothing (it was laid at 0, and refused the readout row: `RECORD_NOT_READY`, "read at 0 ns"). With `software-frames` and `call-windows` the readout row is still refused, `RECORD_NOT_READY` (a read at 941,510 ns of a record written at 105,209,850 ns), not yet diagnosed.

## Design-limited features (round 6)

Owner (2 November 2026): build designs so that what remains of Pinnacle's and Jacinto's gaps can be attributed. Four designs, all opt-in; the premise rule and the table certificate are in the single round-5 VM edit (reviewed with it); the replay was dropped.

| Design | Features | Built | Small-point evidence |
|---|---|---|---|
| Reactive replay (VM rule 6) | J26 F09, P26 F06, F07, G25 F32 | dropped from the edit (owner, 2 November 2026) after six reviews: sound only by restriction, it then refuses Jacinto (classical memory, contracted guarded gadgets); archived in the r5-vm worktree's `compiler/_scratch/r5-vm-2026-11-02/archive_rule6/` | uncertified estimate only: Jacinto's adder at bits = 3, 4,313,605 ns against 4,891,356 ns at N = 40, of which 8.9% is slack our static scheduler leaves; J26 F09 stays our design limit |
| Symbolic frame families (`frame-families`, `Pbc_frame`) | P26 F13, F24, B22 F14, CX26 F11 | Clifford frames as families over loop indices (affine wires, ladders, index splits), selections at joins; the round-4 Y-basis defect was the test harness's phase normalisation, fixed | frames now cross gadgets in the QPPM pass too (`Pbc_frame.across`, shared with the PSSPC generator; entry copies keyed by the pulled-back frame, families included; T and CCZ helpers read conjugated; piecewise wires split into affine pieces). Pinnacle `pnForwardStep` at the assumed point: 2,408,481,100 → 2,346,704,400 ns (−2.57%), VM-validated. A ripple chain's cells (`cuccaroMAJ`, `cuccaroUMA`) keep no frame: trip i + 1 acts on the carry wire trip i's exported frame holds, so the trips neither commute nor are disjoint, a property of the circuit. Pinnacle's F13 payoff then rests on its widened products, priced by the premise layer (F19) |
| Premise layer (`spec premise.NAME`, `--opt premise=NAME`, VM premise rule, `bin/premise_attribution.exe`) | P26 F19, F18; Z25 F18 as a cross-check | a construction the paper relies on but does not demonstrate lowers to one premise op at the paper's claimed cost; a verdict using one is `conditional_on_premises` and lists them; the figure without premises stays the audited one; `docs/design/PREMISE_LAYER.md` | Pinnacle `jonesFourT`: audited 22.596 ms; `bridged_measure` (F19) 19.952 ms; `in_block_measure` (F18) 4.568 ms; both 1.923 ms. Pinnacle `pnForwardStep` at the assumed point: 2,408.5 ms audited, 685.2 ms with both premises (−72%); with frame families 2,346.7 ms and 663.5 ms. Zhou `gLaRunwayAt`: 22,112.8 → 20,978.9 ms with `one_round_prep`. The premises' services and Zhou's round time are ours; Pinnacle's section numbers are unchecked (its text is not in `Library/`) |
| Table count certificate (`table-cert`, `gen_table_cert`, VM rule 7) | P26 F22 | an OCaml evaluator computes Pinnacle's T from RSA-2048's N, the primes and generators, streaming; a bit-by-bit word write runs one trip per certified set bit; the VM refuses a certificate it can contradict; agreement with T rests on the evaluator, named by T's digest | `pnLoop1(0)` at P = 1: 18,405,713,660 ns, 525 of 1,016 bits set; the uncertified compile did not finish in an hour (derived 20.704 s). Paper point: the evaluator runs in 1,333 s, 244 MB; at 4.68 ms a clear bit the L1 fan-out alone saves about 2,796 s a prime, derived, not a verdict |

Found on the way, ours: the assumed Pinnacle point (29,960 twenty-bit primes) is not a valid residue system (588,842 bits against the 600,064 that N^W1 needs, and the deviation condition fails); small Pinnacle pieces take about an hour to compile, in `Exact_forms.exact`.

## Results

| Paper | Published | Stored row | Latest VM | Latest compile | Recipe |
|---|---|---|---|---|---|
| Zhou2025 | 5.573 d | 4,359.1 d (VM `0a2ebfcc`: the listing of record with lattice surgery at full distance since 9 November 2026; the listing before, 4,376.5 d, gives its figures on the same VM in 1.7 GB) | none for the closure recipe: it was compiled without `lattice-surgery`, and on `3e1d8ee4` and older VMs it exceeded 13 GB | 880.2 d (×158), the round-5 recipe at the paper point, compiler `a4a827721` (lane mac; 285.5 d with round 1's) | below |
| GidneyEkera2021 | 5.05 h | 341.6 h | 240.7 h (×47.7): the recipe below with `factory-supply`, on `Closure_supply/GE2021_qubits.machine` (VM `0a2ebfcc`, as on `3e1d8ee4`; compiled after the main merge, 6e1efd006, with main's readout fix 33231d593; before the merge 233.9 h on VM `070b95d3`; lane big) | 240.7 h; without `factory-supply`, 243.3 h, refused at the root on the title machine by 9 decoders | below |
| Jacinto2026 | 20.37 d | 37.21 d (rerun on VM `3e1d8ee4`, 6 November 2026: the same) | 19.53 d per run (×0.96), strict, round 7's closure recipe on the stored machine, on VM `3e1d8ee4` with compiler b00d4a233 (#34's and #37's fixes); below the paper only through our routing model (F22's credit), and 30.33 d expected against the paper's 20.72 d (×1.46) | 19.53 d, the same listing | below |
| Gidney2025 | 12.07 h | 162.8 h (168.4 h before the round-5 instance) | 141.7 h (×11.7), strict, round 7's closure recipe at the 20,980-prime instance | 141.7 h, the same listing | below |
| Pinnacle | 54.08 h | 117,618 h (VM `3e1d8ee4`) | none: VM `3e1d8ee4` stops with `STRUCTURE_LIMIT` (more than 2·10^9 summary nodes, 8 h) at the entry gadget's first loop; the stored row's 117,618 h stays the best validated figure (owner, 7 November 2026; lane big) | 117,618 h (×2,175): S and `late-requests` remove nothing (the stored row + 122 s), compiler 744e75475, listing `dbb7010b`; no recompile after the main merge (owner, 6 November 2026) | |
| Beverland2022 | 17.72 h | 11,864 h (VM `3e1d8ee4`) | 6,075.6 h (×343): the recipe below without `software-frames`, the closure QEC stage (VM `3e1d8ee4`, compiled after the main merge, 6e1efd006, with or without main's readout fix 33231d593; run on lane mac's computer; before the merge 6,057.3 h on VM `070b95d3`; lane big) | 6,075.6 h; 5,208.7 h (×294) on the installed stage, no VM verdict (more than 17 GB) | below |
| CainXu2026 | 88.5 d | 2,541 yr (VM `0a2ebfcc`) | 2,495.7 yr (×10,300): S and `late-requests`, all 18 pieces (VM `0a2ebfcc`, as on `3e1d8ee4`; compiled after the main merge, 6e1efd006; lane big) | 2,495.7 yr | below |

The steps on Zhou2025 (compile), each adding to the one before:

| Step | Runtime | Lookup-addition |
|---|---:|---:|
| Stored row (the listing before, products by ladders and cats) | 4,376.5 d | 340.1 s |
| `reset-read-linear` (existing, off) | 2,648.7 d | 204.2 s |
| `transversal-layers` | 1,936.0 d | 148.2 s |
| `transversal-autoccz` | 1,279.5 d | 98.4 s |
| `late-holders` | 1,221.3 d | 94.2 s |
| `toggle-fold` | 1,217.9 d | 93.9 s |
| `transversal-ghz` | 337.2 d | 24.6 s |
| `reset-once`, `frame-layers` | 285.5 d | 20.5 s |

Recipes, as options added to each paper's stored recipe:

- Zhou2025: QEC `reset-read-linear`, `toggle-fold`, `transversal-autoccz`, `transversal-ghz`; System `late-holders`, `transversal-layers`, `reset-once`, `frame-layers`; `SYSC_C4=report`.
- GidneyEkera2021, VM: QEC as stored; System `stream-decodes`, `cell-decode`. Compile: QEC `reset-read-linear`, `toggle-fold`; System also `prompt-releases`, `heavy-route`, `late-prep`, `wide-loops`, `guard-windows`, `transversal-layers`.
- Jacinto2026, VM: QEC `reset-read-linear`. Compile: System also `stream-decodes`, `cell-decode`, `prompt-releases`, `heavy-route`, `late-prep`, `wide-loops`, `guard-windows`.
- Gidney2025 (round 7, VM and compile): the stored strict recipe (`Strict_q1054k_shares`) plus QEC `clone-fan-widths`, `defer-frames`, `toggle-fold`, `parallel-copies` and System `merge-prep`. Round 1's 151.4 h was QEC `reset-read-linear`, `toggle-fold` and System `factory-holds`.
- Beverland2022: QEC `reset-read-linear`, `toggle-fold`; System `pipeline-loops` (off in the stored recipe after a VM refusal, `RECORD_NOT_READY` in `powerProductRelease`, which this figure does not resolve), `clone-requires`, `reset-once`, `frame-layers`, `merge-prep`.

## Gap attribution

Owner decision, 3 November 2026; method in [the premise layer](../design/PREMISE_LAYER.md#attributing-a-gap). The columns:
- **P:** the published figure.
- **S:** the stored row.
- **C:** the closure recipe at the paper point.
- **A:** C with every stated premise (never a figure of record).

S − C is what our closure features removed, C − A the premises' share (the authors' to demonstrate), and A − P the residual. Each lane fills its papers' rows.

| Paper | P | S | C | A | S − C | C − A | A − P, named |
|---|---:|---:|---:|---:|---:|---:|---|
| Jacinto2026, per run | 20.37 d | 37.21 d | 19.53 d (VM `3e1d8ee4`, strict, compiler b00d4a233) | 17.22 d (VM `3e1d8ee4`, strict, compiler b00d4a233, `conditional_on_premises`; no class-(b) premise, the one class-(c) claim granted: F09's 1.5 expected corrections per Toffoli, `expected_fixup`) | 17.68 d | 2.31 d | −3.15 d: our routing model's credit (F22: the paper's layout moves one routing patch at a time; the guide prices 0.93 s a step, about 5.4 d), less about 2.3 d of ours (our lookup and unlookup are slower than the paper's) |
| Jacinto2026, expected time | 20.72 d | 75.35 d | 30.33 d | 25.83 d | 45.03 d | 4.50 d | +5.11 d: the success bound (our proved source success and idle Λ against the paper's 0.983; F31's linear count does not follow) |
| Zhou2025, per run (C and A compiler contracts without `lattice-surgery`, no VM verdict) | 5.573 d | 4,376.5 d, the listing before, the construction C and A share (VMs `0919f047` and `0a2ebfcc`); the listing of record since 9 November 2026, with lattice surgery at full distance, is 4,359.1 d (VM `0a2ebfcc`) | 880.2 d (compiler `a4a827721`) | 772.2 d (`one_round_prep`, the one class-(b) claim, compiler `069ee71ba`, against its C of 886.0 d) | 3,496.3 d | 113.8 d (12.8%) | +766.6 d, not attributed: the four class-(d) claims (one rotation per bit, F08; the exponent length; the factory latency; decoding at scale) carry no number, and `pipelined_round` (class (c)) was not compiled at the paper point (−0.7% at the small point) |
| Gidney2025, per shot | 12.07 h | 6.785 d (VM `3e1d8ee4`; the stored points rerun on 6 November 2026 with unchanged figures) | 5.906 d (VM `3e1d8ee4`, strict); 5.644 d on our raised machine (1.2 M qubits, 1,800 decoders: the paper's largest lookup, in loop 1, is inline in the source, so no premise covers it) | 2.664 d (VM `3e1d8ee4`, strict, raised machine, `conditional_on_premises`: the 25 µs surgery step `@Surface` and the 2 ms additions and lookups). On the stored machine A is refused: 1,184,698 qubits against 1,054,000, 1,738 decoders against 1,550 | 0.879 d | 2.980 d (58.0% of C − P; the surgery step alone 1.356 d, the operation costs alone 2.451 d), like for like on the raised machine; the raise itself 0.262 d (ours) | +2.161 d: loop 1's inline lookup and every phaseup, which no premise reaches (inline); our extra additions against the tallies; cold streaming (d); our schedule |
| Gidney2025, expected time (nine samples) | 4.96 d | 188 d | 142.8 d; 131.1 d raised | 39.2 d (raised) | 45 d | 91.9 d (raised) | +34.2 d |

## Small-point recipes

Final check, 2 November 2026: every applicable option of rounds 1 to 3 together, on a small piece of each paper's own program, compiled and checked by the edited VM (frame table, factory supply, idle cadence, and the record and step fixes). **These are small-point figures. They predict no paper's factor**, and no stored row changes. Each row ran prepare, the staged compiler and `resource_vm --validate-resources --require-specs` (CainXu2026: the VM as its `reproduce.sh` runs it, `--provenance`, no `--require-specs`). Runtimes and qubits are the VM's bounds; every listing in the table is `RESOURCE_VALIDATED`. Scripts, points and machines: `compiler/_scratch/closure-2026-11-01/small/` and `final/`.

| Paper | Program | Baseline | All new options | Ratio | Factories |
|---|---|---|---|---:|---|
| Gidney2025 | `gOnePrime(0)`, one prime at P = 1, m = 4, D = 5, f = 4, d = 25 | 90.455 ms, 189,306 qubits | 39.934 ms, 369,032 qubits | 0.44 | supply: 6, P = L = 150 µs |
| GidneyEkera2021 | `gLaRunwayAt`, bits = 8, d = 27 | 27.296 ms, 632,055 qubits | 20.676 ms, 10,240,255 qubits | 0.76 | supply: 28, P = L = 135 µs |
| Jacinto2026 | `jcUnlookup`, bits = 4, jL = 6, d = 35 | 16.196 ms, 219,144 qubits | 10.175 ms, 366,081 qubits | 0.63 | supply: 2, P = L = 109.3 µs |
| Zhou2025 | `gLaRunwayAt`, bits = 8, d = 27 | 22,112.8 ms, 386,869 qubits | 7,373.4 ms, 714,175 qubits | 0.33 | stored contracts |
| Zhou2025 | same | | 7,539.5 ms, 14,826,211 qubits | 0.34 | supply: 192, P = L = 34 ms |
| Beverland2022 | two PSSPC MAJ and two UMA cells (`test/fixtures/psspc_toffoli.qppm`), d = 13 | 16.316 ms, 27,528 qubits | 8.410 ms, 112,665 qubits | 0.52 | supply: 18 T factories, P = L = 72.8 µs (`Assumed/Closure_supply`) |
| Pinnacle | the stored stage's `jonesFourT` | 22.596 ms, 86,023 qubits (stored + `patch-loads`) | 22.478 ms, 86,023 qubits | 0.99 | stored contracts |
| CainXu2026 | the stored stage's `cuccaroMAJ(0, 1, 2)` at the paper point | 1,000.847 ms, 403,970 qubits | 909.551 ms, 403,970 qubits | 0.91 | stored contracts |

Factories follow the audit stance: each paper's stated count and latency, P = L, the delivery D the machine's own route latency (not a paper value); the whole run carries every factory's workspace and finished state, so qubits rise. CainXu2026 runs without supply, since the slot rule is more generous than its batch rule (a new batch only once the last is used). Beverland2022's earlier 1.951 ms used `pauli-autoccz` with an AutoCCZ factory priced as a T factory, which the paper does not state; it is withdrawn, and the row runs without `pauli-autoccz`.

Recipes, as options added to each baseline (the paper's stored recipe without `unroll-small`). S stands for `transversal-layers`, `reset-once`, `frame-layers`, `merge-prep`, `clone-requires`, `case-windows`, `call-windows`, `exact-clocks`, `stream-records`, `div-blocks`, `magic-in-apart`, `patch-loads`, `replan-once`, `seam-layer`, `software-frames`, `point-ends`, `point-checks`, `split-hulls`, `closed-spans`; `trip-clocks` stays in every stored recipe that has it. With `factory-supply`, `late-requests` is dropped (the driver refuses the pair).

- Gidney2025: QEC `toggle-fold`, `merge-grids`, `pending-release`, `parallel-copies`, `shape-copies`, `clone-fan-widths`, `prefetch-magic`, `prefetch-requests`, `carry-fold`, `merge-batches`, `record-fanout`, `defer-frames`; System S without `stream-records`, plus `seam-rounds`, `factory-supply`; the stored recipe without `frame-order`.
- GidneyEkera2021: QEC `toggle-fold`, `rank-copies`, `shape-copies`, `clone-fan-widths`, `parallel-copies`, `prefetch-requests`, `record-fanout`, `merge-batches`; System S, `seam-rounds`, `factory-supply`.
- Jacinto2026: QEC `toggle-fold`, `shape-copies`, `clone-fan-widths`, `parallel-copies`, `prefetch-requests`, `merge-batches`, `merge-grids`, `pending-release`, `record-fanout`; System S, `seam-rounds`, `factory-supply`.
- Zhou2025: QEC `transversal-gates` (stored), `toggle-fold`, `transversal-autoccz`, `transversal-ghz`, `transversal-s`, `rank-copies`, `shape-copies`, `clone-fan-widths`, `parallel-copies`, `prefetch-requests`; System S, `late-holders` (and `late-requests` without supply), or `factory-supply`; `SYSC_C4=report`.
- Beverland2022: QEC `toggle-fold`, `parallel-copies`, `prefetch-requests`, `merge-batches`, `read-frames`; System S, `pipeline-loops`, `independent-decodes`, `factory-supply`.
- Pinnacle and CainXu2026 compile their stored `.qec`, so only System options apply: Pinnacle S and `late-requests`; CainXu2026 S and `late-requests` without `transversal-layers`, `div-blocks` and `seam-layer`.

Found in this check and fixed: under `factory-supply` the VM ends a request's frame at its slot window, so a loop whose window outlasts its period holds every trip the window covers at once; the compiler's qubit derivation read the request's extent to its delivery only and printed too small a contract (Zhou2025's `relocMajChain__s6`: 70,665 against 24,774, `GADGET_BUDGET`). It now reads the extent to the window's end (`Gadget_qubits.op_hold`; test `test/qec_to_sys/factory_supply.ml`). The VM's own rule is conservative here and older than the edit: a loop whose trips overlap holds each trip's peak over its whole frame, also without supply (`final/late_event_loop.prog`: 86 qubits against 21 written out, on the edited VM and on the VM of `main` alike).

The stored Gidney2025 listing's table-guarded frame fan (`for … step 40*(Tanf[…]/2^j%2) ns`) passes the step check: a reduction of that shape (`final/tanf_concrete.prog`, `final/tanf_bound.prog`) is `RESOURCE_VALIDATED` on the edited VM with a concrete and with a bounded table.

**Stale after round 4.** `shape-copies` now writes each copy's values into its `requires`, which takes Zhou2025's small point from 7,539.5 to 3,007.2 ms. The Gidney2025, GidneyEkera2021 and Jacinto2026 rows above also use `shape-copies` and were not rerun, so their figures are out of date until the paper-level check.

Not composed:

- No piece of a readout ran (GidneyEkera2021's `gIdealIQFT` with rotation synthesis passed 6 GB at the baseline), so `semiclassical-readout`, `recycle-exponent`, `drop-read-copies`, `gradient-readout`, `compact-layout` and `half-lookup` were not run with the others.
- Jacinto2026's `jcAdder`, `jcLookupAdd` and GidneyEkera2021's whole multiply-add pass exceed the memory or time limits at their small points.
- Beverland2022's own window program (`gLaRunwayAt`, prepared with `--closed-program --specialize bits=4 wExp=1 wMul=1`) is not in this table; round 3 measured it at 48.34 → 22.47 ms.
## Buffered factories (withdrawn)

Earlier figures set `magic_state_latency_ns` and the factory contracts' latencies to 1 µs, so a request no longer waited for its factory, and nothing checked that production kept up. That is a rate no paper states, a stand-in on the authors' behalf, and the owner's audit stance (2 November 2026) excludes it: those figures are withdrawn. The VM's factory supply rule (`docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md`) replaces it: a factory makes a state at most every latency, at the count and latency each paper states, and the VM checks the supply.

## VM edit (owner approval, 2 November 2026)

`ftq_vm/ocaml/resource_vm.ml` gains three opt-in rules: the frame table (`pauli_frame_update table`), factory supply (`output_period`, `delivery`) and the idle cadence (`idle_period`, Zhou2025 F30). Four independent adversarial reviews found 27 defect classes. Some were in the rules; others were older soundness defects of the VM itself, in record order, step loops, moved bases, `case` under a guard, qubit windows, contract field scope and bounded tables. All are fixed by tightening only, each as a test case; the fourth review found no invalid listing accepted. The rules, their soundness arguments and the defect tables: `docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md`. The supply lemma is proved in `FormalRV/Resource/Runtime/FactorySupply.lean`. Every stored verdict pins the VM's source hash, so every stored machine point must go through the VM again before install; `check_audit_layout.py` fails on the stale hashes until then.

## Limits of these figures

- **Zhou2025's qubits.** The program contract rises from 19.96 M to 32.97 M, because the GHZ copies and their check ports are blocks of their own. The paper's figure is 19 M.
- **`transversal-ghz` and fault tolerance.** The `.qec` has no extraction of a `LogicalAncilla` block, so the copies get no rounds between their gates. Like the paper's own form, this rests on correlated decoding (the guide's Z25 F28), which nobody has demonstrated at this scale.
- **`SYSC_C4=report`.** The compiler's group-bounds check cannot prove the GHZ block indices (`(n + 1)/2` loop bounds). The switch reports the failures instead of refusing, and the VM checks register bounds itself. To remove it, teach `Sysc_check.group_bounds` halved loop bounds.
- **Scheduling hints.** `declare_apart` and `Expand_checks.trips_independent` are not proved. The VM decides every overlap, so a wrong hint is a refused listing, not a wrong figure.
- **Lean.** No new pass has a Lean proof. `transversal-autoccz` and `transversal-ghz` run on R1 only, which is outside the verified chain.
- **Small examples.** A saving on a small example does not predict a paper's factor. `half-lookup` is correct but slower at today's prices: 50.32 → 99.85 ms on a 4-bit lookup. `gradient-readout` is slower at 8 bits (788 → 1,848 ms) and faster at 40 (36.09 → 4.20 s), at three times the qubits.
- **`software-frames`.** The listing prints `table` updates with their targets, and the VM's frame-table rule checks that every guard follows every earlier update. It found three compiler bugs (a guard tied with an update, `frame-layers` overlapping guarded trips, a release before an update of its qubits), all fixed with tests. Without `software-frames`, `frame-layers` overlaps only untargeted frames, since a targeted update holds its qubit.
- **Zhou2025 under factory supply.** On `relocMajChain__s6` the VM reserves 85,962 qubits against the compiler's contract of 24,774 (`GADGET_BUDGET`); not yet fixed.
- **`merge-batches`.** Two products on one patch in one round are ordered contacts; no geometry is modelled and fault tolerance is not argued (the guide's C-share item).
- **`mask=record`.** It has no Lean semantics, and the verified chain never emits it.

## Dead ends

- Writing a transversal pairing as a `%`, `/` closed form: the VM refuses it (`QUBIT_BUSY`). As nested row and column loops: `LOOP_BORROW_OVERLAP`, since the second block's hulls interleave across outer trips.
- `specialize-requires` on Beverland2022: `prepare_qec` refuses it (natural index multiplication overflow).
- All of `frame-order` with Gidney2025's other options on GidneyEkera2021: refused at the record-extent check.
