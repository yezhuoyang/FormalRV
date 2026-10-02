# GE2021 physical candidate — validation in progress

The staged candidate uses the RSA2048 workload, distance-27 rotated surface
code, two 1024-bit arithmetic pieces, 38 padding/runway bits, five-bit lookup
windows, and the actual 2026 + 1003 exponent-bit split. It is **not yet a
full-body VM admission or a formal proof**. Canonical sources and their active
source-bound proof build remain unchanged.

The implementation tools stage authored candidates in
`compiler/_scratch/three_paper_pipeline/physical_ge2021`. The OCaml compiler
produces every downstream program stage. No generated program is hand edited,
and no QParamQEC primitive was added.

## Implemented components

- Padded coset preparation works at 2086 bits. Preparation inserts and
  entangles the internal runway, including subtraction from the upper piece;
  independently preparing zero or plus runway bits would be incorrect.
- The short runway fold uses a 39-bit adder and one carry, borrowing the
  source register's idle lookup buffer. It is reversed after each multiply-add
  pass. The virtual source control word has 2087 bits and 418 lookup windows.
- Multiplication factors handle the exponent-register boundary inside window
  405 and the final four-bit window. The program uses exactly 3029 exponent bits.
- Five exponent wires are recycled. Measured outcomes are retained in **3029
  encoded qubits**, and these basis-state values control later rotations. This
  explicitly charged workaround differs from the paper's classical-memory
  feedback schedule; the compiler currently refuses that cross-window record
  access. It is not a reproduction of the original physical schedule.
- All feedback rotations are explicit Clifford+T circuits. The staged QEC
  contains **zero opaque rotation operations**. Only magic-state production
  retains the allowed service contract.

The resulting dense initial data allocation is **11,512,368 physical qubits**.
Temporary ancillas, factories, maintenance and execution time must still be
checked by the whole-program VM run; initial data alone is not a peak bound.

## Approximate readout

[Rotation sequences](ROTATION_SEQUENCES.json) are generated with pygridsynth
2.0.0 and checked independently by 90-digit matrix multiplication. The actual
OCaml-parsed source circuits are additionally checked against the desired
controlled rotations, including a complex correlated spectator and mutation
controls. Generated gate strings are not treated as correctness certificates.

The ladder retains gaps through 28. Every exponent bit physically executes
28 controlled-rotation circuits; register prefixes use a clean lookup-address
wire as control zero in the ideal reference. All **84,812** calls are charged,
including 812 prefix calls. Their approximation error is also included.
The telescoping operator-norm bound is below **0.000038346**: less than
0.000034748 from omitted rotations and 0.000003599 from synthesis. This is an
analytic/numerically checked readout bound, not a Lean proof, arithmetic-error
bound, or fault-tolerant failure probability. The physical candidate does not
retain the ideal reference's exact scratch-state postcondition.

## Inputs and resource scope

The complete scalar input uses the public RSA2048 challenge modulus from the
local literature archive, with the GE2021 estimator geometry. Its modular
inverse for preparation is computed modulo `2^2086`. It does not substitute a
small modulus or a known-factor toy computation.

`T` and `Tbar` have too many entries for a finite-array VM input. The native VM
now accepts universally bounded guard tables, with explicit extents and value
ranges. Arithmetic table words lie in `[0,N-1]`; each ANF word packs 32 bits.
The bound quantifies over every table in those domains. It does not fabricate
entries, certify a particular table, or admit approximate physical addresses.
Only closed optional regions may use these bounds; exact timing, addressing
and allocation quantities still require exact values.

The machine retains the selected 20-million-qubit/28-factory capacity and the
existing authored engineering timing/bandwidth assumptions. Those assumptions,
the encoded outcome-memory workaround, and the serialized compiler schedule
prevent interpreting a future admission as a reproduction of the paper's
20-million-qubit/eight-hour headline.

## Evidence and reproduction

All **37 GE component test methods pass**: workspace reuse, exponent
boundaries, padded preparation/folding, recycled feedback, explicit rotations,
and folded tables. All **72 focused compiler/VM integration methods pass**,
including six new bounded-table and 16 existing execution-input methods. The
complete OCaml compiler `dune runtest` passes, as does the separate inverse-name
contract test. The previous complete exponent candidate also retains identical
QEC bytes after export-summary compaction. A broader 942-method repository discovery has
19 failure entries and 14 errors involving stored fixture specifications,
stale compiler paths, and normalization comparisons; it is not a green suite.
The layout check reports one unrelated missing bound program,
`FormalRV/Examples/Shor/Shor_LP2.qppm`, which is staged for deletion by other
work. That deletion and its Lean binding are preserved.

Repeated complete QPPM and QEC generation passes. Generation and input
provenance are in `generation.json`, `execution_provenance.json` and
`rotation_budget.json` in the staged directory. The current compiler receipt
and eventual native result are `structural_substitution_full/system.json` and
`structural_substitution_full/vm.json`; earlier run directories preserve superseded
receipts. A missing VM receipt is not admission.

The fresh-owner continuation keeps the same staged source, QPPM, QEC,
machine and execution inputs. Scoped occurrence caching, exact DAG routing
comparison, bounded exact equality and structural expression memoization
address observed compiler bottlenecks. Eight focused compiler suites pass. A
complete physical rotation component has observed wall times of 270.551 seconds
versus 471.002 seconds before the structural cache change during concurrent host
work, with identical 2,055,165
SysProg bytes (SHA256 `30e39eac940cdbe2350cdb934cb50d6ead42ace0ebf397146ab22d2b14d47b05`).
All 72 focused compiler/VM integration methods now pass, including the previously
timed-out compact-span test under its original 60-second compilation limits. This is component evidence, not a full
GE2021 resource result. The complete compiler regression suite also passes on
the corrected source; three ordinary SysProg artifact controls remain byte
identical. Logs and receipts are linked from the progress JSON.

The component VM exposed a real export defect: `prepareYReturn` arguments
omitted the caller's physical-ancilla and syndrome bases. The exporter now
validates the preparation signature and applies both frames. Native compiler
re-rendering changes only the 16 corresponding call-argument lines. All 16
nested guarded controls (two codes, four machines, inline/outlined variants)
pass native resource validation and conservatively bound literal all-taken
execution. VM storage checks remain unchanged. The two permanent frame integration methods
pass, including rejection when the caller ancilla base is deliberately omitted.

The corrected component advances to `GADGET_PROFILE_NOT_ADMITTED`:
`geSynthT` has a conservative ancilla-bandwidth reservation of 1,057 against
the supplied limit of 20. This is a refusal, not an admitted full-program resource result. Its receipt
is `physical_ge2021/rotation_component_control/frame_vm.json`. The offending
operation acquires 142,688 factory workspace qubits over 135,000 ns;
`ceil(142688 * 1000 / 135000) = 1057` qubits/us. A standalone diagnostic of
this exact supplied factory contract independently refuses with the same
1,057 demand in both native and literal VMs; see
`physical_ge2021/factory_contract_control/receipt.json`. No machine capacity,
factory contract or canonical source was adjusted to avoid this failure.

The prior complete runs were explicitly stopped with receipts before replacing
their compiler. The current full backend continuation is recorded in
`physical_ge2021/full_render_cache/system.json`, with a native VM follow-up
after successful compilation and a saved compiler AST for reproducible
backend diagnosis. **No complete full-body result exists yet.** The progress
JSON keeps the preceding validation checkpoints separate from current results.
The original handoff and manifest remain historical snapshots. Canonical GE
sources and Lean snapshots are unchanged; the new preparation export rule
requires separate formal coverage.

A later hotspot in `geSemiclassicalWindow` is expression substitution. The
superseded run has a stop receipt, and its completed lowering is recorded in
`physical_ge2021/structural_substitution_full`. The candidate preserves
unchanged substitution branches and memoizes equal syntax only within one
fixed environment. It passes 108,900 literal substitution comparisons and
preserves the corrected physical rotation artifact exactly (observed compile
time 124.778 seconds); the component VM still reports the same factory refusal.
It passes all 72 focused integration methods and completed full-source readout
lowering in 64.094 CPU seconds. Its complete compiler regression passes.
The readout input and complete pre-outline SysProg AST checkpoints are frozen
with hash receipts. The complete AST is 99,566,094 bytes; no source gadget or
body was removed. A pass-owned syntax cache reduces the same saved
`cuccaroMAJ` scope validation from 151.172 to 35.359 CPU seconds. The corrected
checkpoint resume restores helper state from the same pre-outline AST and
passes the exact physical component artifact control, recorded in
`physical_ge2021/backend_resume_v3_control`. Complete checkpoint backend replay
is running in `physical_ge2021/resumed_full_v3`. The validated substitution change and its independent oracle test are now
promoted to the production source; the production oracle also passes.
Scope validation now retains free-name results by expression identity, avoiding
costly structural comparison of independently copied clocks. It still checks
free names in every lexical scope. The same saved `unaryQROMSegCoh` validates
in 2.156 CPU seconds. Shared DAG, 20,000-offset, changed-scope, empty-body,
negative-literal and 23 negative structural controls pass, alongside exact
component bytes and 200 expression-sharing literal comparisons. This narrow
scope-cache change is promoted. A later retained hash-bucket bound avoids
quadratic scans in readout: 96 colliding-name scope escapes are all refused,
and the complete initial scope pass finishes in 18.875 CPU seconds. Preparation
outlining finishes in 88.625 CPU seconds, with its complete 55,671,828-byte AST
saved and hashed. Pure export memos use the same bounded retention; the full
scalar-name pass finishes in 8.735 CPU seconds. Exact physical component output
still matches. The full compaction now passes: 30,961 singleton bindings in 64.516 CPU seconds,
with a complete 56,097,858-byte compacted AST checkpoint. Each lexical region is
interned before identity-based reuse accounting; exact component output, 200
literal comparisons and 96 collision/escape controls pass. These fixes are
promoted and the ordinary compiler rebuilt. The renderer is running in
`physical_ge2021/full_export_region`, with automatic native VM follow-up. The ordinary component compile passes in 61.904 seconds with identical bytes;
its native VM repeats the same factory refusal. A scratch complete-suite attempt
lacked the copied CLI build rules and is explicitly incomplete. The consolidated
production compiler regression is running. The renderer name memo also uses
bounded pure retention; 484 printer comparisons, scope/refusal controls and exact
component bytes pass. Rendering resumes directly from the complete compacted
checkpoint in `physical_ge2021/full_render_cache`. Pass-owned backend caching and
checkpoint replay remain diagnostic tools.

```powershell
python FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_ge2021_physical_candidate.py --compile
python FormalRV/Audit/GidneyEkera2021/Resource/Tools/run_ge2021_physical_vm.py
```

The source generator pins the unchanged canonical include closure. Existing
Lean snapshots do not cover this candidate. Source/proof reconciliation remains
separate from executable resource validation.

## First complete full-body VM result (Claude continuation, 2026-09-25, scratch only)

**Verdict: not admitted.** The complete program was walked end to end for the
first time. Every machine capacity and all 230 per-gadget contracts were
admitted at their measured values. The only refusal is `PROGRAM_BUDGET` on
runtime: the upper bound is 1,951,929,983,771,975,562,804 ns (about 62,000
years), against 4e18 ns, the largest limit the compiler or VM can represent.
This is not a formal proof and nothing here is canonical.

### What was checked

| Item | Value |
|---|---|
| Source | Staged candidate with one exact loop restructuring: the main loop runs pairs `m = 2*mm, 2*mm + 1` plus an empty remainder (`pair_rewrite.py`). This keeps `(m + pass)%2` register roles constant per trip. Same call sequence for every `numMults`. Shared prog SHA256 `30b46b18...` (staged original `0ea3ab2a...`). |
| Stages | QPPM `a0fc2dba...` and QEC produced by the OCaml compiler; nothing hand edited. |
| SysProg compiler | Scratch tree `compiler/_scratch/ge_perf_tree2`, flags `FORMALRV_COLLECT_SUMMARY=1`, `FORMALRV_CONSERVATIVE_IDLE_CLOCK=1`, `FORMALRV_PARALLEL_IDLE=1`, `--compact-expressions`, no preparation outlining. The parallel-idle flag fails two compiler tests that pin the serial maintenance formula and a fixture's gate contract. |
| VM | Scratch big-integer VM `compiler/_scratch/vm_bigint/frozen/resource_vm_bigint_v30` (source `d12cccf3...`), not the canonical `ftq_vm`. |
| Specs | Loose-first per owner direction: `full_loose3` (machine qubits, gates, decoders 1e9; bandwidths 1e12; factories, latencies and factory contract unchanged). Tight contracts then derived from the measurement with `tighten2.py`. |
| Inputs | Staged `execution.inputs` (`624fd1fe...`), unchanged. |

### Results

| Quantity | Measured bound | Candidate machine / paper |
|---|---|---|
| Peak physical qubits | 23,186,782 (initial data 11,512,368) | 20,000,000 |
| Runtime upper bound | 1.952e21 ns (about 62,000 years) | about 8 hours |
| Parallel gates | 5,759,572 | 96 |
| Decoders | 15,823 | 12 |
| Factories in use | 1 | 28 |
| Classical data bandwidth | 78,624,000 bits/us | 192 bits/us |
| Qubit routing bandwidth | 1,677,238 qubits/us | 12 qubits/us |
| Ancilla bandwidth | 34,557,432 qubits/us | 20 qubits/us |

- **Loose run** (`pairs_loose3`, measurement mode): full walk in 648 s wall.
- **Tight run** (`pairs_tight_v30`, normal mode with contract substitution):
  - SysProg compile 734 s, VM 555 s.
  - Identical totals.
  - Same single runtime refusal.

### Runtime diagnosis (compiled schedule, not the VM)

- **Serialized surface-code rounds.** The generated distance-27 `surfaceRound`
  measures its 728 stabilizers in about 30 sequential waves of 13–27 each, at
  1.5 µs route latency per wave. That is 53,760 ns per round, so one 27-round
  logical step takes 1,451,520 ns instead of about 27 µs. The loose machine
  yields the same round schedule.
- **Bit-serial lookup writes.** The lookup writes the 2048 table bits of each
  leaf one at a time, at 34,273,361 ns per bit. One depth-10 lookup is
  therefore bounded by about 72,300 s.
- **One factory at a time.** Magic-state requests are serialized to a single
  factory in use.

Reaching the paper's schedule needs compiler scheduling changes, not VM
changes.

### VM changes that made the full walk feasible

- **Starting point.** The earlier VM would have needed about 18 hours: about
  30 lookup contexts, each walking the 2,047-node `unaryQROMSegCoh` tree.
- **Soundness of the changes.** Each change is exact or conservative. A new
  rule that refuses falls back to the previous exact walk.
- **Parametric call summaries.**
  - What: formals used only as operand or table offsets and in call arguments
    are walked as universal symbols, then substituted.
  - Deferred checks: register-bound, bounded-table extent and
    parameter-domain checks become obligations. These are hulled over loops
    and checked at substitution.
  - Effect: one lookup went from 2,047 walks to 11.
- **Relevant bounds in call keys.** Call keys keep only the loop bounds of
  symbols that occur in the arguments.
- **Frame-checker indexes.**
  - Retired identities are stored as merged disjoint intervals.
  - Live entries are bucketed by size class.
  - Tail-recursive port maps handle 3.5 million identity ranges.
- **Reuse across split regions.** A callee proved over a loop's whole range
  is reused by every split region of that loop.
- **Empty-loop rule.** A loop whose upper bound never exceeds its lower bound
  over the region runs no trip.
- **Constant-quotient division.** Multi-index division and remainder whose
  dividend stays inside one divisor block over the region are evaluated
  exactly, with a constant quotient and an affine remainder.
- **Validation.**
  - Each corpus-tested version matched the earlier big-integer VM (v20) on
    every differential run: v21 on 1,312 runs, and v24 through v30 on 1,314
    runs each (657 SysProgs in 2 modes). The intermediate builds v22 and v23
    were checked only on the lookup repro.
  - The OCaml-VM unit modules, run for v24, v25, v28, v29 and v30, show the
    same 25 pinned failures as v19.
  - Isolated depth-3 and depth-10 lookup repros gave reports and measurements
    identical to v20. At depth 10, v20 took 2,631 s and v24 took 23 s.

### Status

| Item | Status |
|---|---|
| Full body walked | Yes |
| Full body admitted | No |
| Formal proof | None |
| Canonical compiler | Opt-in `qec_sys` flags `--colored-rounds`, `--tight-division`, `--local-checks` only; default output byte-identical; full compiler test suite passes |
| Canonical VM, `.prog`, QEC and Lean files | Unchanged |

Adopting the VM rules, the compiler flags or the paired source requires owner
approval and a rebase onto the current canonical compiler.

Evidence lives under `compiler/_scratch/ge_cp_repro`:

- `pairs_loose3/vm_v30.json`, `measured_v30.txt` and `diag_v30.txt`
- `pairs_tight_v30/vm_admit.json` and `measured_admit.txt`
- `tight_v30/`
- `REPORT_DRAFT.md`

VM differential logs are `compiler/_scratch/vm_bigint/differential_v2*.log`.

## Scratch whole-program admission after lattice-surgery CX/CZ (2026-09-25)

Scratch only: `compiler/_scratch/ge_perf_tree2` with environment flags, VM
`resource_vm_bigint_v31`. The staged candidate source, the canonical compiler
defaults and all Lean files are unchanged. Details, correctness evidence and
the faithfulness classification are in `FAITHFULNESS_LEDGER.md`, section
"Lattice-surgery CX and CZ, and the local |Y+⟩ encoder".

What changed in the scratch compiler:
- An encoded |+⟩ preparation (transversal H, then d rounds), approved by the
  owner.
- An opt-in `.qppm` to `.qec` fusion of ppmc's three-rotation CX (80 sites) and
  CZ (2 sites) into the lattice-surgery gate. Each fused block is checked equal
  to CNOT/CZ as a simulated channel through the production R1/R2.
- A transversal (one-layer) destructive readout.
- The |Y+⟩ encoder emitted without per-CNOT routes and in re-verified ASAP
  layers, following the owner's local-checks decision.

Result against the paper-shared machine:
- Runtime upper bound 1.594×10¹⁸ ns (about 50 years), down from 1.53×10¹⁹.
- Peak 23,160,094 qubits.
- With the 230 gadget contracts derived bottom-up from measured demand, frozen
  v31 reports `RESOURCE_VALIDATED`. This is the first whole-body admission.
  It certifies consistency of the compiled schedule with the paper-shared
  machine. It is not a paper-level result: the program runtime budget and the
  extension capacities are loose placeholders.

Remaining dominant terms per window: the lookup (2^w leaves × W fused CX writes,
1.42×10¹² ns) and the unlookup (W phase fix-up calls, 1.40×10¹² ns). The
approved fan-out and record-parity changes address them.

Evidence: `compiler/_scratch/ge_cp_repro/pairs_fuse_enc/tight/vm_admit.json`
and the `claude_continuation_stage1` entry of `FULL_GE2021_PROGRESS.json`.

### Record parity in the unlookup (2026-09-25, scratch, not proof-covered)

The owner-approved record-parity guard, `when ⊕ i < n . (c[e] ∧ P)`, replaces the
unlookup's W per-bit phase fix-up calls with one masked CZ pass. It is exact:
the CZs commute and square to the identity.
- The scratch candidate places the grid inline in `ge2021UnlookPhaseup`. This is
  a scratch-only deviation from the agreed separate `maskedPhaseParity` gadget,
  which R1 cannot yet lower (no caller-record import).
- One unlookup falls from 1.40×10¹² to 7.6×10⁹ ns.
- The whole-program runtime bound falls to 8.88×10¹⁷ ns (about 28 years).
- Contract mode with 229 tightened contracts and frozen VM v32:
  `RESOURCE_VALIDATED`.
- The lookup (2^w leaves × W CX writes) is now about 90% of each window; the
  approved fan-out addresses it.

Evidence: `compiler/_scratch/ge_cp_repro/pairs_parity/tight/vm_admit.json`;
`claude_continuation_stage1b_record_parity` in `FULL_GE2021_PROGRESS.json`;
section "Unlookup record parity" in `FAITHFULNESS_LEDGER.md`.

## Fan-out, CCZ-state Toffolis and loop pitch (2026-09-25, scratch only)

Same candidate and scope as above: scratch compiler flags, contracts derived
from measured demand, a loose program runtime budget and loose extension
capacities. This is not a paper-level claim.

| Step | Runtime bound (ns) | Mode |
|---|---|---|
| Record parity (above) | 8.88×10¹⁷ | contract, v32 |
| Cat-state joint check | ≈7.56×10¹⁷ | measurement |
| Fan-out fusion | 1.99×10¹⁷ | contract, v32 |
| CCZ-state Toffolis | 1.62×10¹⁷ | measurement, v33 |
| Dead-port readout | 1.24×10¹⁷ | measurement, v33 |
| Family cat tree | 8.53×10¹⁶ | measurement, v33 |
| Toffoli without Hadamards | 8.04×10¹⁶ | contract, v33 |
| Exclusive branches (loop pitch) | 7.18×10¹⁶ | measurement, v33 |
| Peel the program's last trip (loop pitch) | 3.14×10¹⁶ (≈1.0 year) | contract, v33 |
| Case-split loop bound (loop pitch) | **1.49×10¹⁶** (≈0.47 years) | contract, v33 |

- All runs use `full_paper/paper_shared_ccz.machine`, which adds a CCZ factory
  contract with the paper's 135 µs period and 91-tile workspace.
- The last three steps change no quantum operation. They tighten how loop
  periods are bounded:
  - the two guard branches of an `if … else` were charged together;
  - a term real only on the final exponent window was charged to all 303
    windows;
  - the window copy's trip counts were bounded term by term (interval
    arithmetic's dependency problem).

  Every loop's declared period is now within 5% of its measured width.
- Against the paper's roughly 8 hours (2.9×10¹³ ns), the remaining factor is
  about 500×. The largest known contributors, each an artifact (A) in
  `FAITHFULNESS_LEDGER.md`:
  - a merge costs about 250 µs against the paper's d cycles (routed joint
    checks, and maintenance after rather than during the merge);
  - Toffoli corrections are charged unconditionally;
  - merges run strictly in sequence.

Evidence: `compiler/_scratch/ge_cp_repro/pairs_tof/tight/vm_admit.json` and
`pairs_pl/tight/vm_admit.json` and `pairs_cb/tight/vm_admit.json`;
`claude_continuation_stage2_ccz_toffoli`, `claude_continuation_stage2b_loop_pitch`
and `claude_continuation_stage2c_case_bound` in `FULL_GE2021_PROGRESS.json`; the
sections from "Cat-state joint check" onward in `FAITHFULNESS_LEDGER.md`.

## Merge model (2026-09-26, scratch only)

Same candidate and scope as above. A merge used to run its joint checks, then
the parents' rounds, then the idle patches' rounds, then two decodes, all one
after another: about 250 µs. It is now d rounds of the merged region, each
holding the joint checks and every parent's own round. It uses one route per
merge, starts its decodes when the rounds end, and uses the rotated surface
code's standard four-layer round. That is about 85 µs per merge.

| Step | Runtime bound (ns) | Mode |
|---|---|---|
| Case-split loop bound (above) | 1.49×10¹⁶ | contract, v33 |
| Merged rounds, one route, decodes together | 8.17×10¹⁵ | contract, v33 |
| Standard four-layer round | 6.92×10¹⁵ | contract, v33 |
| Joint readout overlapped with the ancilla check | 6.54×10¹⁵ | contract, v33 |
| Every patch maintained inside each merged round | 5.11×10¹⁵ | contract, v36 |
| AutoCCZ Toffolis, just-in-time factory requests, grouped reads | **3.53×10¹⁵** (≈0.11 years) | contract, v37 |

- The factor to the paper's roughly 8 hours is now about 121×.
- AutoCCZ states (the paper's own Toffoli fuel, main.tex 773–775) are a factory
  system call; their delayed-choice fixups are measurement bases chosen after
  the decode, so no Clifford correction touches the data. The remaining factor
  is dominated by our timelike carry chain: the paper tiles the MAJ blocks
  spacelike, so only its classical decisions are serial.
- The last row needed two scratch VM fixes (v34, v36; identical on the
  corpus). Before them, a loose interval on an abstracted call argument and an
  over-strict overlap check on borrowed views refused the program or made the
  walk exceed 10⁹ nodes.
- Every rule is checked against the Lüders instrument, or against a stabilizer
  repeat/flip test, by simulating the emitted circuit.
- A merge is now about 57 µs. What remains beyond it: merged rounds of 1.7 µs
  rather than 1 µs, Toffoli corrections charged unconditionally, independent
  merges run in sequence, and one factory.

Evidence: `compiler/_scratch/ge_cp_repro/pairs_mm/tight/vm_admit.json`,
`pairs_mm2/tight/vm_admit.json` and `pairs_mm3/tight/vm_admit.json`;
`claude_continuation_stage3_merge_model` in `FULL_GE2021_PROGRESS.json`; "Merge
model" in `FAITHFULNESS_LEDGER.md`.

## Against the paper's own board (2026-09-26, scratch only)

The machine now has no placeholder. Each extension capacity is the demand of the
paper's own 226 × 63 board running its QEC cycle, as the VM charges it
(`compiler/_scratch/ge_cp_repro/full_paper/paper_system.machine`; derivations
in that directory's README and in `FAITHFULNESS_LEDGER.md`, "The system
specification"). Decoding is streamed (VM v38), so a syndrome bit is charged
once, on the measurement that produced it.

**Admission against the system:** refused, `CAPACITY_NOT_ADMITTED`, peak qubits
23,207,597 > 22,325,184. Every service exceeds by the same factor as our live
logical blocks exceed the paper's tiles (15.9k / 14,238 ≈ 1.1). This is our
source layout, not a paper gap: 15,792 data patches against the paper's ≈ 6,780
register tiles (two lookup-output areas, idle acc/add registers, 3,029 encoded
records).

**Compiler steps measured the same day** (loose capacities, VM v38 measuring
build; every row `RESOURCE_VALIDATED`):

| Step | Runtime bound (ns) | Lookup-add step |
|---|---|---|
| AutoCCZ configuration, streamed decodes | 3.50×10¹⁵ | 6.82 s |
| + MAJ/UMA CNOTs as lattice-surgery CX (fan-out pair, permuted CX) | 3.01×10¹⁵ | 5.87 s |
| + Hadamard readouts as X read and `reset` (owner-approved primitive) | 2.47×10¹⁵ | 4.82 s |
| + H·CX·H as one lattice-surgery CZ | 2.13×10¹⁵ | 4.14 s |
| + background maintenance (VM v39/v40; `decoder_bandwidth` 728 bits/µs) | 2.01×10¹⁵ | 3.90 s |
| + the two runway pieces in parallel (paper l.820) | 1.49×10¹⁵ | 2.87 s |
| + independent merges together (merge groups) | 1.35×10¹⁵ | 2.60 s |
| + call port timing: pipelined MAJ/UMA chains (VM v41, time-resolved borrowing) | 1.23×10¹⁵ | 2.37 s |
| + the lookup's recursive calls start their private prefix early | 1.20×10¹⁵ | 2.31 s |
| + merge groups inside the recursive lookup | **1.14×10¹⁵** | 2.19 s |

- MAJ 632 → 353 µs, UMA 820 → 651 µs; unlookup 1.10 → 0.35 s; lookup
  2.64 → 1.65 s.
- The factor to the paper's roughly 8 hours (2.9×10¹³ ns) is now about 39×; per
  lookup-add step (paper about 36 ms: 14 ms lookup, 22 ms addition) about 61×.
  Lookup 1.34 s, addition 0.55 s, unlookup 0.30 s.
- Call port timing: the next MAJ starts once this MAJ's last use of the carry
  can precede the next one's first use (pitch 227 → 141 µs; UMA 515 → 379
  µs). It costs space, 23.56M → 24.65M peak qubits, because overlapping boxes
  hold their ancillas at once.
- Space: the data register alone (15,792 patches × 1,457 qubits with their
  maintenance) is about 23.0M, above the board's 22.33M, before any ancilla.
  So the qubit refusal is the source layout's, whatever the compiler does.
- Background maintenance: every live block's QEC cycle is a declared service
  charged by the VM (the data register for the whole run, each logical-ancilla
  block while allocated), so operations no longer maintain every block
  themselves and independent ones can overlap.
- Remaining, largest first:
  - The lookup, about 110×. Per address, about 0.9 ms in the unary-iteration
    node (a 135 µs factory wait, three parity merges of about 58 µs each, a
    lattice-surgery CX, the uncompute) and about 0.5 ms in the leaf's
    W-target fan-out (27 cat-tree rounds of about 14 µs).
    - The fan-out's round cost follows from the owner's 2026-09-25 decision
      to keep the code-agnostic product measurement instead of seam lattice
      surgery. It is reported as a modeling limitation.
  - Timelike instead of spacelike carry, about 25× on the addition.
  - Plan: `compiler/_scratch/spacelike/DESIGN.md`.

Evidence: `pairs_sd/system/vm.json`, `pairs_sd/loose/vm.json`,
`pairs_cp/loose/vm.json`, `pairs_rr/loose/vm.json`, `pairs_hz/loose/vm.json`, `pairs_bg/loose/vm.json`, `pairs_pt/loose/vm.json`, `pairs_mg/loose/vm.json`, `pairs_pp2/loose/vm.json`, `pairs_cl/loose/vm.json`, `pairs_mr/loose/vm.json` under
`compiler/_scratch/ge_cp_repro/`; `claude_continuation_stage4_system_spec`, `claude_continuation_stage5_background_maintenance` and
`claude_continuation_stage6_port_timing` in `FULL_GE2021_PROGRESS.json`.
