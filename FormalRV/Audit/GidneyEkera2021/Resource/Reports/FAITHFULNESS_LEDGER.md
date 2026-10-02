# GE2021 faithfulness ledger (2026-09-25)

Purpose: a VM refusal is evidence of a gap in the paper only if our machine
specification, program and compilation rules are consistent with the paper.
This ledger maps each GE2021 assumption to what the current candidate does and
classifies every difference:

- **F** faithful to the paper
- **A** our artifact: a choice or limitation of ours that the paper does not
  make, which must be fixed or justified before claiming a gap
- **G** candidate genuine gap: the paper omits or underestimates a cost that a
  faithful implementation must pay

Paper source: `Library/1905.09749/source/main.tex` (line numbers below).
Measured numbers come from the full-program VM runs in
`compiler/_scratch/ge_cp_repro/pairs_col`: colored rounds, loose machine,
per-gadget span and loop diagnostics.

## Headline comparison

| Quantity | Paper | Current candidate | Class |
|---|---|---|---|
| Physical qubits | 23M in its own section estimate (226·63 logical × 1568; line 928); 20M title from `estimate_costs.py` (lines 930–934) | 23.19M peak | F: matches the section estimate. The 20M title number relies on layout optimizations we do not model. |
| One lookup addition | about 37 ms (line 875) | about 4.7×10¹³ ns (13 h) per window, plus a 24× loop-pitch overestimate | A: see the breakdown below |
| Total runtime | about 7 h (line 888); 8 h title | 5.7×10²⁰ ns (about 18,000 years) | not yet attributable |

## Machine specification

Our machine model is deliberately richer than the paper's, so we do not
simply adopt the paper's numbers. Parameters fall into two kinds.

- **Shared** parameters are stated by both the paper and our model, and must
  be consistent with the paper.
- **Extension** parameters are ones the paper ignores, such as classical data
  bandwidth, routing, decoder capacity and gate parallelism. They get
  reasonable, independently justified values that do not contradict the shared
  parameters. If a faithful program and faithful compilation then exceed a
  reasonable extension limit, that is a candidate gap in the paper (class G),
  not our artifact. The assumption must be stated with the finding.

### Shared parameters (must be consistent with the paper)

| Parameter | Paper | Candidate machine | Class |
|---|---|---|---|
| Surface-code cycle | 1 µs (line 74) | primitives sum to 1.42 µs per round, plus a 1.5 µs route per check wave; round 8.42 µs colored, 53.76 µs uncolored | A: the primitive latencies we choose must compose to the paper's 1 µs cycle for the paper's (planar, nearest-neighbour) round |
| Reaction time | 10 µs, includes decoding (line 75) | decoder latency 12 µs | A (minor): align to 10 µs |
| Code distance | 27 (line 926) | 27 | F |
| Physical qubits per logical patch | 2(d+1)² = 1568, including spacing (line 926) | 729 data + 728 measure per patch, plus explicit workspace | F (finer accounting) |
| Factories | 14 per piece, 28 total (line 800) | 28 declared; the program uses 1 at a time | F for the spec; A for usage (see compilation) |
| Factory period | 5d = 135 cycles | 135 µs | F |
| Physical-qubit budget | 20M title; 23M in the section estimate | capacity 20M in the candidate; measured need 23.19M | F: report against both paper figures |

### Extension parameters (reasonable, independently justified)

The candidate `input.machine` header says its extension values are
"engineering test assumptions, not reported specifications". They need
stated justification, and they must at least be able to run the paper's own
shared model: every patch, every cycle.

| Parameter | Paper | Candidate value | Measured demand of the current program | Status |
|---|---|---|---|---|
| Parallel gates | not considered | 96 | 5,759,572 | 96 cannot run one d = 27 round (about 2,800 two-qubit gates) per cycle, so it contradicts the shared cycle. A reasonable value must be justified from the control architecture; if a faithful schedule still exceeds it, that is a G candidate. |
| Decoders / decoding throughput | not considered (reaction time only) | 12 | 15,823 concurrent | candidate G: real-time decoding of every patch is a cost the paper does not account for. Needs a reasonable decoder-throughput assumption. |
| Classical data bandwidth | not considered | 192 bits/µs | 78,624,000 bits/µs | candidate G: a 1 µs cycle over 20M qubits produces about 10⁷ syndrome bits/µs. Needs a reasonable control-system bandwidth assumption. |
| Qubit routing bandwidth / latency | not considered (planar; routing costs area) | 12 qubits/µs; 1.5 µs route | 11.5M qubits/µs with colored rounds | Keep as an extension, but charge routing only where the modelled hardware actually moves or connects non-adjacent qubits. A route before every nearest-neighbour stabilizer check needs a hardware justification or is an artifact of the generic lowering. |
| Ancilla preparation bandwidth | not considered | 20 qubits/µs | 34,557,432 qubits/µs | as for classical bandwidth; the factory contract alone needs 1,057 qubits/µs |
| Individual gate, measure and reset latencies | not stated; only the cycle | 40 / 80 / 700 / 400 ns | — | chosen by us, but must compose to the 1 µs shared cycle |

**Fix:**

- Align the shared parameters with the paper.
- Replace each extension value with a documented, reasonable assumption that
  is consistent with the shared ones. Keep the current measured demands as
  evidence.
- Report every extension-limit refusal of a faithful schedule as a candidate
  gap, together with the assumption it rests on.

## Program (source .prog)

| Item | Paper | Candidate | Class |
|---|---|---|---|
| Windowed arithmetic, coset representation, oblivious runways, gExp = gMul = 5 | lines 383–391 | same | F |
| Main-loop pairing | — | exact restructuring, same call sequence | F (disclosed) |
| Lookup | unary iteration, 2^(gExp+gMul) Toffolis, output written by fan-out (line 594) | unary iteration; each leaf writes its W = 2048 table bits by 2048 sequential CX | A: the Toffoli structure is faithful, the serial output write is not |
| Unlookup | measurement-based uncomputation, 2√(2^(gExp+gMul)) Toffolis, "negligible" (line 595) | power products (≈2√N Toffolis, faithful), then one `maskedPhaseFlips` per measured output bit, 2048 in sequence; about 2.3×10¹³ ns, the same as the lookup | A: the phase corrections commute and classically combine into one masked phase pattern (XOR of selected table columns) |
| Semiclassical QFT phasing | T factories; cost "ignored" as negligible (line 1014) | explicit Clifford+T synthesis, 84,812 controlled-rotation calls | G candidate: legitimately more detailed than the paper. Judge its cost only after the artifacts are fixed. |
| Exponent feedback | classical control (lines 1013–1016) | measured outcomes kept in 3029 encoded qubits, because the compiler refuses cross-window record access | A: charges extra qubits and time |

## Compilation rules

| Rule | Paper model | Compiled schedule (measured) | Class |
|---|---|---|---|
| Stabilizer round | one cycle per round, all patches in parallel | checks emitted in declaration order chain into about 27 waves; `--colored-rounds` (canonical, opt-in) gives 4 waves | A: fixed opt-in |
| Route per stabilizer check | planar nearest-neighbour checks; the paper ignores routing; the Lean cycle is 4·gate2q + measure + reset | one route op (1.5 µs) per check wave | A unless justified: routing is a legitimate extension, but charging it on every nearest-neighbour check needs a hardware reason |
| Lattice-surgery merge round | one cycle of the merged region | a serial CNOT ladder through one syndrome qubit over d·(patches) sites plus a route: 11.1 µs per round, 27 rounds | A |
| Maintenance during surgery | every patch runs its round in every cycle | after each merge, involved and idle patch groups each get their own 27-round block in sequence (227 µs each); about 46 blocks per CX | A: the dominant per-operation factor |
| One CX | about d cycles (27 µs) | about 11 ms | A (sum of the rows above) |
| Loop pitch | — | window-loop pitch 1.12×10¹⁵ ns against a real per-trip width of 4.7×10¹³ ns: `Gexpr.bound_over` bounds clock differences term by term | A: 24× |
| Lookup cadence | d/2 cycles per unary step, double-access hallways (line 870) | per-leaf serial output writes, about 11 ms each | A |
| Addition cadence | reaction-limited, 2(gSep+gPad)·10 µs ≈ 22 ms (line 873) | about 700 s | A: per-Toffoli surgery cost; one factory in use; piece parallelism to be checked |
| Parallel idle maintenance (scratch flag) | all patches maintained every cycle | concurrent | F |

## What is established

- **VM:** the whole-program check is scalable (about 11 minutes) and matched
  the earlier VM on every differential run.
- **Qubits:** the peak count agrees with the paper's own section-level 23M.
  It does not reproduce the title's 20M, which rests on optimizations we do
  not model.
- **Runtime:** the refusal is **not yet attributable to the paper**. Nearly
  all of the 10⁶ ratio per lookup addition comes from artifacts in rows marked
  A.
- **Extension demands:** the current program's demands on parameters the
  paper ignores are real measurements: 15,823 concurrent decoders,
  78.6M bits/µs of classical data and 34.6M qubits/µs of ancilla preparation.
  They are the most promising candidate gaps. They become findings once the
  program and compilation artifacts are removed, because the artifacts change
  these demands too, and once each is compared against a stated, reasonable
  hardware assumption.

## Surgery model decision and first measurements (2026-09-25)

Owner decision: keep the compiler's code-agnostic product measurement (one
syndrome qubit, serial CNOT ladder) rather than adding seam-based lattice
surgery. Overlap it with patch maintenance and schedule it concurrently where
qubits allow. Any remaining slowdown is reported as a stated modeling
limitation.

- **Concurrent distinct parents.** The per-step extraction of distinct parent
  blocks now starts from one origin (scratch flag
  `FORMALRV_CONCURRENT_EXTRACT`). The CP1 fragment is still admitted and its
  runtime goes from 52.4 to 48.3 ms. The gain is small, because most steps
  have one or two parents.
- **Idle maintenance overlapped with the parents.** The VM refuses this with
  `QUBIT_BUSY`, and correctly so under current semantics. Idle maintenance is
  a loop over all data patches with a guard `[patch ≠ parent]`. The VM
  summarizes the loop by a contiguous hull that includes the parent's patch,
  so the concurrent parent extraction conflicts with it. Enabling this overlap
  needs one of:
  - VM support for port summaries with holes, or
  - maintenance loops emitted pre-split around busy blocks.

  Both are open design items.
- **Loop pitch: root cause found and fixed opt-in.** The 24× was not lost
  clock-difference cancellation. `Gexpr.extremes` bounded a quotient whose
  divisor is a symbolic parameter by its dividend alone, so the runway piece
  count `(bits + gSep − 1)/gSep` (2–3) was charged as `bits + gSep − 1`
  (3,071). A divisor that does not mention the loop binder has one value over
  the range, and natural division is monotone in the dividend for every
  divisor (a/0 = 0), so `low(a)/b ≤ a/b ≤ high(a)/b` is sound.
  - Canonical opt-in `qec_sys --tight-division`
    (`Gexpr.tight_division`); default output unchanged.
  - Multiply-add repro: window pitch 4.06×10¹⁴ ns → 4.70×10¹³ ns, against
    a real trip width of 4.64×10¹³ ns. Multiply-add span 8.6× shorter,
    still admitted.
  - `test/target_loop_bounds.ml` checks 112,000 random total-Nat envelopes
    in both modes, including zero divisors, plus the exact piece-count case.
    The canonical compiler's full test suite passes.
  - The SysProg sequential-loop addition is therefore not needed.

### Full program after colored rounds, concurrent parents and tight division

- **Runtime bound:** 2.25×10¹⁹ ns (about 714 years), down 87× from 1.95×10²¹.
  Still admitted on everything except runtime.
- **Window loop:** pitch 4.37×10¹³ ns against a trip width of 4.31×10¹³ ns.
- **Per-window split:**
  - lookup 21,300 s (49%): bit-serial CX writes
  - unlookup 21,200 s (49%): per-bit phase fix-ups
  - runway addition 611 s (1.4%)

### Local stabilizer checks (canonical opt-in `--local-checks`)

Owner decision: checks of a planar nearest-neighbour code need no routed
connection. Routing stays charged for surgery ladders and routed encoders.

- **Round time:** with colored rounds, the d = 27 round drops from 8,420 ns
  to 2,260 ns. The CP1 fragment drops from 48.3 to 35.5 ms and is still
  admitted.
- **Remaining round excess:** the round still has about 14 gate layers
  against an ideal 4. Each check's ladder is emitted as one unit, so color
  groups chain on shared data qubits. A layer-major, hook-safe schedule would
  change the circuit's CNOT order and needs its own correctness check.
  Recorded as a residual artifact.
- **Tests:** the extraction test checks 384 readout pullbacks in declared,
  colored and colored-local modes. The canonical compiler's full test suite
  passes.

### Full program with all current fixes and paper-aligned shared parameters

Configuration:
- `full_paper/paper_shared.machine`: latencies 25/50/550/250 ns (1 µs cycle
  composition), reaction/decoder 10 µs. Extension parameters stay loose;
  route latency stays at 1.5 µs as a stated assumption.
- Fixes: colored rounds, local checks, tight division, concurrent parents.

Results:
- **Runtime bound:** 1.53×10¹⁹ ns (about 485 years), 127× below the
  original 1.95×10²¹. Peak qubits 23,186,782 (unchanged).
- **Round and maintenance:** the d = 27 round is 1,525 ns; one maintenance
  block (27 rounds plus a 10 µs decode) is 51 µs.
- **One CX:** about 6.9 ms, now dominated by the CX lowering itself.
  `.prog` to `.qppm` expresses CX as three π/4 rotations, each needing a
  |Y+⟩ state. Each |Y+⟩ is prepared by a Clifford encoder emitted as serial
  routed CNOTs (about 1 ms each), so the three preparations cost about 3 ms per
  CX. The paper's lattice-surgery CNOT needs no Y states: |+⟩ ancilla,
  Z_c Z_a, X_a X_t, then Z readout.
- **Qualification:** the record-parity construct was agreed with the GE2021
  proof session (formalrv-9b). It will be a separate gadget,
  `maskedPhaseParity`, in the scratch candidate only, until the Lean support
  and re-proofs exist and after that session's step B.

### Constraints found for the fan-out and unlookup fixes

- **Fan-out.** In the `.qppm`, each leaf CX is three π/4 rotations, each
  needing a |Y+⟩ preparation and a product measurement. The paper's fan-out is
  one multi-target measurement, X_a X_t1 … X_tW. Our QPPM and QEC
  representations only support a fixed list of product factors, and W is a
  parameter. A fusion therefore needs a symbolic-arity product construct: a
  new QPPM/QEC primitive, which requires approval under the project rule. The
  `.prog` to `.qppm` stage must also stay byte-identical to the Lean emitter,
  so a fusion belongs at `.qppm` to `.qec` (`rules1.ml`, not byte-mirrored)
  or later.
- **Unlookup record parity.** This adds a classical construct to `.prog`.
  That affects the byte-identity requirement between `ppmc` and the Lean
  emitter, and the proof session's `.prog` semantics, so it needs
  coordination with the GE2021 proof task.

### Lattice-surgery CX and CZ, and the local |Y+⟩ encoder (2026-09-25, scratch)

Owner approval: add a `.qec` encoded |+⟩ preparation and an opt-in `.qppm` to
`.qec` fusion of recognized CX into the lattice-surgery CNOT, each fused block
verified as an exact channel. The `.prog` and `.qppm` stages are unchanged.
All of this is in the scratch compiler (`compiler/_scratch/ge_perf_tree2`),
behind environment flags; default output is unchanged.

What was added:
- **`prepare |+> -> LogicalAncilla[k,k+1)`** (`PrepState PSPlus`): one
  transversal H layer on the fresh block, then d rounds of its checks, as
  approved. Refused unless the code is CSS with positive X checks and a
  positive X-type logical X0.
- **CX fusion** (`FORMALRV_FUSE_CX=1`, `rules1.ml`). ppmc lowers CX(c,t) to
  three π/4 rotations, each through its own |Y+⟩ port: 17 statements. The
  fusion matches exactly that pattern and emits
  |+⟩_x; M(Z_c Z_x) → m1; M(X_x X_t) → m2; destructive M(Z_x) → m3;
  frames Z_c^m2 and X_t^(m1⊕m3).
- **CZ fusion** (`FORMALRV_FUSE_CZ=1`). Same protocol with target Pauli Z,
  applied to ppmc's k = 0 controlled-phase rung (Z_a, Z_b, Z_aZ_b rotations).
  This extends the approved CX fusion to the one other two-qubit Clifford
  pattern in the program. It is disclosed here as such.
- **Destructive readout timing** (`FORMALRV_TRANSVERSAL_READ=1`). The existing
  `MeasLogical` arm measured the logical representative's sites one after
  another; the flag measures them in one layer.
- **Local layered |Y+⟩ encoder** (`FORMALRV_LOCAL_ENCODER=1`). The existing
  encoder for d = 27 has 1,066 CNOTs and 366 one-qubit gates. It was emitted
  one gate at a time with a 1.5 µs route before every CNOT, about 1.65 ms per
  preparation. The encoder acts inside one block, so, by the same reasoning as
  the owner's local-checks decision, its CNOTs take no route. Its gates are
  grouped into 81 ASAP layers: a gate's layer is one more than the latest layer
  on its qubits, so each qubit keeps its gate order. The layered word is
  re-verified with `Css_prep.verify_y_plus` before emission.

Correctness evidence:
- The 17-statement CX and CZ source patterns equal CNOT and CZ on all 64
  outcome branches (total probability 1). The fused protocols equal CNOT and CZ
  on all 8 branches.
- `test/fused_cx.ml` (scratch) feeds ppmc's own CX and CZ rotations through the
  production R1 and R2, then simulates the emitted physical circuit with the
  surgery test's state-vector executor on a Choi input:
  - fused CNOT and CZ: channel error 5.6×10⁻¹⁷, 32 branches, no qubit left
    live;
  - unfused: also exact, but its three |Y+⟩ ports stay live;
  - |+⟩ on surface d3 and Steane: every branch reads +1 on all X checks and
    logical X0 and is a Z-check eigenstate; total probability 1;
  - layered |Y+⟩ on surface d3 and Steane: all checks and logical Y0 read +1,
    and no route is emitted.
- The unfused first merge carried `commuting=required` when c and t were
  symbolic. The fusion keeps that as a counted obligation: 82 of 82 fused sites
  (80 CX, 2 CZ) have symbolic operands. A literal alias is never fused.

VM: v31 = v30 plus one fix. The fused program raised `NONUNIFORM_LOOP`: a loop
split on an abstracted call argument (`geSynthCP1` called from
`geSemiclassicalWindow` with a `mod nA` address) escaped as an exception.
v31 routes it to the documented exact per-trip fallback. Validation:
- corpus differential against v20: 1,314 of 1,314 reports identical;
- VM unit tests: the same 25 pre-existing failures as v19 to v30.

Full program (paper-shared machine, loose3 contracts, all earlier fixes), VM
in measurement mode (`FORMALRV_VM_ACTUAL_SERVICES=1`: actual per-gadget
service demand, machine capacities and the program budget are checked):

| Configuration | Runtime bound | Measurement-mode status |
|---|---|---|
| before (fix4) | 1.53×10¹⁹ ns (≈485 years) | refused (program runtime budget 4×10¹⁸ ns) |
| + CX fusion, \|+⟩ with no extra rounds (sensitivity only) | 8.46×10¹⁸ ns | refused (same) |
| + CX fusion, \|+⟩ with d rounds (approved) | 8.51×10¹⁸ ns | refused (same) |
| + CZ fusion | 1.92×10¹⁸ ns (≈61 years) | passes |
| + local layered \|Y+⟩ encoder | 1.59×10¹⁸ ns (≈50 years) | passes |

This is the first time the whole GE2021 program passes the measurement-mode
check. Contract mode (frozen v31 without the measurement flag) also checks
each gadget's authored service contract against the machine, and the loose3
placeholders fail it at once (`hadamards` declares 1.58×10¹³ gates against a
machine limit of 10⁹).

**Contract-mode admission (last configuration).**
- `tighten2.py` replaced the 230 gadget contracts' qubit and service fields
  with each gadget's measured maximum. The machine file stays
  `full_paper/paper_shared.machine`, unchanged.
- After recompiling, frozen v31 reports **`RESOURCE_VALIDATED`**: runtime
  upper bound 1.594×10¹⁸ ns, peak 23,160,094 qubits.
- Evidence: `compiler/_scratch/ge_cp_repro/pairs_fuse_enc/tight/`.

What this admission does and does not say:
- It certifies that the compiled schedule fits the paper-shared machine and
  that every gadget stays within a contract equal to its own measured demand.
- It is not a paper-level claim. The program runtime budget (4×10¹⁸ ns) and
  the extension capacities (decoders, bandwidths) are loose placeholders.
- The runtime is still about 5×10⁴ times the paper's ~8 hours, and most of
  that is the remaining artifacts listed below.

Peak qubits are 23,160,094, slightly below the earlier 23,186,782, because
consumed |+⟩ ancillas no longer stay live. The d rounds on |+⟩ cost 0.7%.

Per-gadget spans (VM maximum per evaluation) in the last configuration:
- **One lookup** (`unaryQROMSegCoh`): 1.42×10¹² ns, against 1.45×10¹³
  before. It is now 2^w leaves × W bit writes × one fused CX (≈0.68 ms).
- **One unlookup**: 1.40×10¹² ns, against 1.44×10¹³ before. It is W calls of
  `maskedPhaseFlips` (0.68 s each after CZ fusion).
- **One runway addition**: 1.36×10¹¹ ns. The layered encoder cut every T and S
  correction about 2.7×.
- Lookup and unlookup are each about half of a window. Only the fan-out removes
  the factor W from the lookup, and only the record parity removes it from the
  unlookup, so they are the next two items.

Artifacts still in this configuration:
- A merge round is 6.95 µs: two 1.5 µs routes, a serial ladder over 2d sites,
  and two measurements.
- Every decode holds the schedule for the full 10 µs, even when only a Pauli
  frame consumes it.
- H gates are still three |Y+⟩ quarter rotations.
- One factory; commuting surgery steps on disjoint qubits are still serialized.

### Unlookup record parity (2026-09-25, scratch, not proof-covered)

Owner approval: a minimal classical construct, a guard on the parity of
measurement records selected by a table mask, used so the unlookup applies one
combined CZ pattern. Coordinated with the GE2021 proof session (formalrv-9b).

- **Construct.** `when ⊕ i < n . (c[e] ∧ P):` in `.prog`. The body runs iff
  the XOR over i < n of (record c[e] AND P) is 1. P is a classical predicate
  over tables and parameters and reads no record.
- **Lowering.** One classical step writing one record bit, then an ordinary
  guard on that bit, at every stage below `.prog`:
  - `.qppm`: `parity m[d] <- ⊕ i < n . (c[e] ∧ P)`;
  - `.qec`: `parity c[d,d+1) <- ⊕ i < n . (c[lo(i),hi(i)) ∧ mask)`;
  - SysProg: `parity bits=N …`.
  R1 resolves the family c[e(i)] through the same loop exports a guard uses,
  with the binder scoped for affine inversion and range containment. It
  refuses a family that does not depend on the binder.
- **Program change** (`parity_rewrite.py`, candidate `cand_parity`).
  - `ge2021UnlookPhaseup` keeps its per-bit H, measure and X. Its W per-bit
    `maskedPhaseFlips` calls are replaced by one pass over (mL, mH):
    `when ⊕ i < W . (c[cb + i] ∧ (Tbar[tOff·(W·2^kL) + i·2^kL + mL] >> mH) % 2 = 1): CZ(ppLow + mL, ppHigh + mH)`.
  - The CZs commute with each other and with the per-bit operations on the
    disjoint output wires, and CZ² = I, so the change is exact.
- **Scratch-only deviation.** The agreed form puts the grid in a separate
  gadget, `maskedPhaseParity`. R1 cannot yet resolve a callee's read of records
  its caller wrote, so the scratch candidate places the grid inline. Resources
  are unaffected. Canonical adoption keeps the separate gadget as a condition
  (formalrv-9b), preceded by R1 caller-record import, the ppmc/Lean `when ⊕`
  guard and the `.qppm` `parity` step.
- **Canonical status (2026-09-26).**
  - Implemented and tested: the canonical compiler (from `.prog` to SysProg,
    including the caller-record import) and the canonical OCaml VM.
  - Parked by the owner: the GE2021 source edit and the Lean `Circ`
    constructor. The constructor needs arms at 339 match sites in 87 files,
    for a gain of about 13% of a lookup-add step.
  - The parity unlookup therefore remains a scratch-only deviation that no
    proof covers.
  - Design and status: `docs/design/RECORD_PARITY_GUARD.md`.
- **VM v32** = v31 plus the `parity` instruction.
  - Its duration is the classical frame-update latency.
  - Its `reads` field is the family's hull, used only for bounds. Its traffic
    counts the `bits=` records actually read, because the hull would overstate
    classical bandwidth several hundredfold.
  - It is the only non-measurement instruction allowed to write a record, and
    exactly one bit.
  - Validation: differential against v20 1,314 of 1,314 identical; the same 25
    pre-existing unit failures.

Correctness evidence:
- The per-bit and combined forms agree on 394,240 random phase evaluations
  (kL, kH ∈ {1, 2}, W ∈ {3, 4, 5}).
- `test/fused_cx.ml` lowers `for i < 3: measure q[i] -> c[i]`, the parity step
  and `when m: X q[3]` through the production R1 and R2, then simulates. Over
  all 8 tables × 8 basis inputs and 512 branches, q3 equals the masked parity
  and the measured qubits are undisturbed.
- ppmc output for the unmodified candidate is byte-identical under the
  extended frontend.

Full program (paper-shared machine; all earlier fixes; VM in measurement mode):

| Configuration | Runtime bound | One unlookup | Status |
|---|---|---|---|
| CX+CZ fusion, local encoder | 1.59×10¹⁸ ns | 1.40×10¹² ns | passes |
| + record parity | **8.88×10¹⁷ ns** (≈28 years) | **7.6×10⁹ ns** (185× less) | passes; contract mode with 229 tightened contracts: `RESOURCE_VALIDATED` (frozen v32, `pairs_parity/tight/`) |

- **Per window now:** lookup 1.42×10¹² ns (about 90%), runway addition
  1.36×10¹¹ ns (about 9%), unlookup 7.6×10⁹ ns (0.5%).
- **Lookup is next.** It is 2^w leaves × W fused CX writes. With the approved
  fan-out (one multi-target merge per leaf), an estimate using today's merge
  gives about 19× on the lookup. The merge's joint check is a serial ladder over
  all d·(W+1) support sites; with a log-depth joint check the estimate is
  roughly 3,000×.

### Cat-state joint check and the lookup fan-out (2026-09-25, scratch)

**Cat-state joint check** (`FORMALRV_CAT_CHECK=1`, the owner's
"parallelize the generic rule").
- A merge's joint check P ⊗ X_helper was one syndrome qubit with a serial
  controlled ladder over every support site.
- The check qubit is now spread into a k-qubit GHZ state by a log-depth CNOT
  tree. Each member applies a slice of at most four sites of the same
  controlled ladder, all slices in parallel. The tree is undone, and the check
  qubit is read in X exactly as before.
- The helpers return to |0⟩, are read in Z into R2-owned records, and are
  consumed. Their qubits and records are per-round single-assignment.
- The rule is used only when every factor has one representative, no physical
  site repeats, and the check has more than four sites.
- Verified against the Lüders-instrument harness of `surgery_semantics`:
  - trivial-code 5-factor XXXXX and mixed XZYXZ, surface d3 ZZ and XX, Steane
    XZ and signed Y;
  - with the rule on and off, errors ≈ 10⁻¹⁸, no helper left live.
- Effect: 8.88×10¹⁷ → 7.56×10¹⁷ ns (1.17×). A merge round is dominated by
  its two 1.5 µs routes. The rule matters mainly for large products.

**Lookup fan-out** (`FORMALRV_FUSE_FANOUT=1`, the owner-approved
symbolic-arity product).
- **Fusion.** R1 recognizes `for v: if P(v): <ppmc's CX(c, t(v))>`, where the
  control does not mention v and the target does, and emits one CNOT from c to
  every selected target:
  |+⟩_x; M(Z_c Z_x) → m1; M(X_x ⊗ Π_{v, P(v)} X_t(v)) → m2; M(Z_x) → m3;
  then Z_c^m2 and, for every selected v, X_t(v)^(m1⊕m3).
- **`.qec` form.** The product is a new statement:
  `fanmerge X[x] * PROD v from lo to hi if P . X[t(v)] …`
  (`Qec_ast.FanMeasure` with a `fan` factor family). It carries its merge
  resources, and parent-extraction bands for 1 + (hi − lo) parents.
- **R2.**
  - Every selected member block is routed at the same instant as the fixed
    operands, then joins the serial ladder.
  - All parents are extracted from one origin (concurrent-extract rule).
  - Idle maintenance excludes only the fixed parent. This conservatively
    double-maintains the family blocks after the merge.
- **Obligations.** Distinct targets and c ≠ t(v) are the source's own
  requirements and are counted as obligations.
- **Verified.** `test/fused_cx.ml` lowers ppmc's own CX with symbolic indices
  under `for j < 3: if T[j]&1:` through the fusion and the production R1/R2,
  and simulates it. All 8 tables × 16 inputs (4,096 branches) equal the ideal
  masked fan-out, with no qubit left live.
- **In GE2021.** Three loops are fused: `cPrepMasked` and the QROM leaf of
  `unaryQROMSegCoh`.

Full program (paper-shared machine, all earlier fixes; VM measurement mode):

| Configuration | Runtime bound | One lookup | Status |
|---|---|---|---|
| record parity | 8.88×10¹⁷ ns | 1.42×10¹² ns | passes |
| + cat-state joint check | 7.56×10¹⁷ ns | 1.20×10¹² ns | passes |
| + lookup fan-out | **1.99×10¹⁷ ns** (≈6.3 years) | **9.7×10¹⁰ ns** (12.4× less) | passes (VM walk 35 min); contract mode with 229 tightened contracts: `RESOURCE_VALIDATED` (frozen v32, `pairs_fan/tight/`) |

- **Per window now:** runway addition 1.18×10¹¹ ns (about 53%), lookup
  9.7×10¹⁰ ns (about 43%), unlookup 6.7×10⁹ ns.
- **The fan-out's own ladder is still serial:** about 94 ms per leaf, W·d CNOTs
  per round. A symbolic cat tree for the family would take it to about 1 ms.
  That needs unrolled log-depth layers with Iverson guards. Not yet done.
- **Extension demands changed with the fan-out, and they are not yet
  findings:**
  - Routing: about 37,600 qubits/µs, from routing all W target blocks at once.
  - Classical data: 4.1×10¹⁰ bits/µs. The fan-out decodes the syndromes of
    W + 1 parents over 27 rounds in one coupled decode, and the compiler sizes
    that decode's input-transfer window from the machine's declared, loose,
    classical bandwidth. The measured demand therefore reflects the placeholder
    cap, not a physical requirement.
  - Both need reasonable extension-parameter values, to be agreed with the
    owner, before they can be read as gaps.
- **VM cost.** The family's targets are addressed by `div`/`mod` of the member
  index, so the VM checks the concurrent member loops trip by trip. The whole
  walk takes 35 minutes, against 3–6 minutes before. A depth-3 repro of the
  lookup alone validates in 8 seconds.

### Toffolis by CCZ-state teleportation (2026-09-25, scratch)

Owner decision: implement Toffolis the way the paper does, by teleporting CCZ
states. The paper uses 28 CCZ factories feeding AutoCCZ states at a
reaction-limited rate (main.tex l.773–804, about 3 billion CCZ states,
l.894). Previously ppmc's lowering of each Toffoli became seven T injections,
each with a conditional S correction through a |Y+⟩ port, plus H rotations,
with requests served one at a time.

- **Fusion** (`FORMALRV_FUSE_CCZ=1`, `rules1.ml`).
  - R1 matches ppmc's exact seven-injection CCZ core: Z_a, Z_b, Z_c (+),
    Z_aZ_b, Z_aZ_c, Z_bZ_c (−), Z_aZ_bZ_c (+). It checks every port, record and
    correction wire.
  - It emits one CCZ-state request on three blocks x, y, z, three surgery
    measurements M(Z_a Z_x), M(Z_b Z_y), M(Z_c Z_z) → ma, mb, mc, and three
    transversal X readouts → sx, sy, sz.
  - Corrections: Z_a^sx Z_b^sy Z_c^sz; CZ_bc^ma, CZ_ac^mb, CZ_ab^mc as guarded
    fused CZs; Z_c^(ma·mb), Z_b^(ma·mc), Z_a^(mb·mc) as nested guards.
  - The H rotations around the core, already merged with neighbouring Cliffords
    by ppmc, are unchanged.
- **Correctness.**
  - The protocol equals CCZ on all 64 outcome branches (total probability 1).
  - `test/fused_cx.ml` lowers ppmc's own CCZ core through the fusion and the
    production R1/R2 and samples 400 measurement trajectories with Born
    probabilities. Each final state equals CCZ on an entangled Choi input
    (fidelity 1 to 10⁻⁹), with no qubit left live. With ma, mb, mc each near
    1/2, all eight guarded-fixup combinations occur.
  - Operand distinctness is required: a literal alias is never fused, and an
    unresolved symbolic separation is counted as an obligation.
- **Factory.** `full_paper/paper_shared_ccz.machine` adds
  `spec factory_ccz: output_qubits 2187` (three d = 27 blocks). Its workspace
  (142,688 = 91 tiles × 2(d+1)²) and 135 µs period are the same values the
  existing contract already took from the paper's CCZ factory (5d cycles).
  T requests keep `spec factory:`, standing in for the paper's CCZ→2T
  catalysis.
- **VM v33** = v32 plus the rule that a `request_magic state=|CCZ>` is checked
  against `spec factory_ccz:` when the listing declares one.
- **In GE2021.** Seven CCZ cores are fused: Cuccaro MAJ/UMA (forward and
  reverse), `powerProduct`, and the lookup's AND gates.
- **Result** (measurement mode, VM walk 867 s): `RESOURCE_VALIDATED`, runtime
  bound **1.62×10¹⁷ ns** (≈5.1 years), against 1.99×10¹⁷ before; peak
  23,090,978 qubits.
  - Runway addition 2.14× faster (1.18×10¹¹ → 5.5×10¹⁰ ns per window). The
    adders built on it and the padded setup are also 2.14× faster.
  - Lookup 1.08× (9.7×10¹⁰ → 8.9×10¹⁰ ns). Its cost is the per-leaf fan-out,
    not its AND gates.
  - Per window: lookup about 59%, addition about 37%, unlookup about 4%.
  - A Cuccaro MAJ still costs about 7 ms. ppmc has merged its CXs into generic
    π/4 rotations. Each costs about 0.5 ms: a |Y+⟩ port, a P ⊗ Z merge, and a
    second d-round merge only to read the dead port in X.

### Dead-port readout and the family cat tree (2026-09-25, scratch)

**Dead-port destructive readout** (`FORMALRV_DEAD_PORT_READ=1`, `rules1.ml`).
- R1 lowered every source measurement through the nondestructive surgery
  protocol, including the final X read of a single-use |Y+⟩ or |T⟩ port: a
  full d-round merge (about 0.26 ms) to read a qubit that is then discarded.
- In ppmc's output every port is prepared once and read once. The rule lowers
  a one-factor X or Z read of a prepared port as the destructive transversal
  readout (one layer plus a decode).
- It marks the port consumed, so any later reference is refused by R1 rather
  than misread. The outcome distribution and the effect on every other qubit
  are those of the nondestructive protocol.
- The port block also stops receiving idle maintenance: R2 retires a
  destructively read port. Before, R1 left every |Y+⟩ port live to the end of
  its gadget.
- Verified end to end through R1/R2:
  - T and T† injections, with their conditional S corrections, are exact
    (error ≤ 2×10⁻¹⁵) with no port left live;
  - unfused CNOT and CZ stay exact with 3 merges instead of 6.
- In GE2021: all 64 X-port merges become destructive reads.

**Symbolic cat tree for the fan-out family** (under `FORMALRV_CAT_CHECK`).
- The fan-out's joint check was a serial ladder over W·d sites through one
  syndrome qubit: about 2.8 ms per round, about 94 ms per lookup leaf.
- The check qubit now feeds helper h_0. A top-down doubling tree over 24
  statically unrolled layers spreads a GHZ state over one helper per family
  slot.
  - Layer ℓ copies h[jS] into h[jS + S/2] for S = 2^(24−ℓ) and every
    j < ⌈(k − S/2)/S⌉. It is charged only when present, `[S/2 < k]`: ⌈log₂ k⌉
    layers for k members, with families up to 2²⁴ members.
  - The first version doubled bottom-up (h[i] → h[i + 2^ℓ]). The VM refused
    it with `LOOP_BORROW_OVERLAP`: its overlapping-frame rule requires each
    trip's footprint to fit in one stride, and it does not prove the finer
    disjointness. The top-down layout meets the rule without an inner guard.
- Every helper applies its own member's d-site ladder, guarded by the table
  mask, all in parallel. The tree is undone, and the helpers are read in Z
  into per-round single-assignment records.
- Verified: the fan-out simulation (8 tables × 16 inputs, 4,096 branches, a
  three-member family) is exact with and without the tree, and no helper is
  left live.

**Results** (measurement mode, paper-shared machine with the CCZ factory, VM
v33):

| Configuration | VM walk | Runtime bound | Speed-up |
|---|---|---|---|
| CCZ fusion (previous) | 867 s | 1.62×10¹⁷ ns | — |
| + dead-port readout | 974 s | **1.24×10¹⁷ ns** | 1.31× |
| + family cat tree | 1,012 s | **8.53×10¹⁶ ns** (≈2.7 years) | 1.45× (1.90× cumulative) |

Both runs are `RESOURCE_VALIDATED`, with peak 23,081,003 qubits.

- **Dead-port readout.** A MAJ drops from 25 merges to 17 and a UMA from 21 to
  16, i.e. 7.0 → 5.1 ms and 5.9 → 4.7 ms. The rotation-synthesis gadgets are
  about 1.7× faster (T 2.29 → 1.34 ms, H 1.66 → 0.95 ms).
- **Family cat tree.** The lookup is 8.9× faster (8.6×10¹⁰ → 9.7×10⁹ ns per
  window).
- **Per lookup-add step now:** addition 76%, lookup 17%, unlookup 7%.
  - Both the adder and the lookup are now dominated by per-Toffoli cost.
  - Each merge still takes about 0.25 ms: a |+⟩ preparation, 27 merged rounds
    of 5.05–5.15 µs (two routed joint checks per round, 3 µs of route
    latency), maintenance and a decode.
  - Merges run strictly one after another.

### Toffolis without Hadamards (2026-09-25, scratch)

- **Why.** ppmc writes CCX(a, b, t) as H_t, the CCZ core and H_t, each H being
  three π/4 rotations on Z_t, X_t, Z_t. After the CCZ fusion these six
  rotations were six more serial merges per Toffoli.
- **Rule** (`FORMALRV_FUSE_TOFFOLI=1`, `rules1.ml`, under the CCZ-teleportation
  approval).
  - Conjugating the verified CCZ-state protocol by H_t gives CCX directly. The
    target couples through M(X_t Z_z).
  - Its frames become X_t^sz and X_t^(ma·mb), and the corrections CZ_bt^ma,
    CZ_at^mb become guarded lattice-surgery CNOT(b, t)^ma and CNOT(a, t)^mb.
    The corrections still commute.
  - No Hadamard and no new primitive is emitted.
- **What ppmc actually emits.** ppmc merges commuting same-axis rotations
  across gates, so the six rotations arrive as
  `[Q(Z_t)] Q(X_t) frame Z_t CCZ Q(X_t) [Q(Z_t)]`. A bracketed quarter can be
  absorbed by a neighbouring CX, as in the UMA and in one `geSynthCP28` site.
  - In time order, `Q(X_t) Z_t CCZ Q(X_t) = Q(Z_t)⁻¹ · CCX · Q(Z_t)⁻¹`.
  - A present outer quarter therefore cancels. An absent one leaves one
    negative quarter on Z_t, written on the consumed Q(X_t)'s own port and
    record slots.
- **Verified.** `test/fused_cx.ml` runs five gate sequences through
  `Ppmc.to_ppm`, the rule and the production R1/R2, covering every
  neighbour form: CCX, MAJ, UMA, CX·CCX and CX·CCX·CX. Each fuses exactly one
  Toffoli, emits one CCZ state and no T state, and equals the classical gate
  sequence on 200 sampled trajectories on an entangled Choi input.
- **In GE2021.** All seven CCZ sites fuse as Toffolis; the CX (77), CZ (3) and
  fan-out (3) fusions are unchanged.
- **Result** (measurement mode, VM walk 604 s): `RESOURCE_VALIDATED`, runtime
  bound **8.04×10¹⁶ ns**, against 8.53×10¹⁶; peak 23,049,643 qubits.
  - A MAJ drops from 17 to 13 merges (5.13 → 3.87 ms). A UMA drops from 16 to
    14 (4.75 → 4.11 ms): three quarters removed, one negative quarter left
    where a CX absorbed the outer one.
  - Runway addition 1.24× faster, lookup 1.15×, multiplication 1.12×.
  - The MAJ's 13 merges are now 4 for its two CXs, 3 Toffoli surgeries, and 6
    for three guarded corrections, which R2 charges unconditionally.

### Loop pitch: conditional branches charged together (2026-09-25)

- **Why the total moved less than the multiplication.** The program is
  303 trips of `for mm < numMults/2`. That loop's declared pitch is
  2.65×10¹⁴ ns, while the VM measures a real per-trip width of 1.32×10¹⁴
  ns: 303 × 2.65×10¹⁴ is exactly the 8.04×10¹⁶ total.
- **The same pattern inside:**
  - the multiply-add window loop (`k < numWinMul`): pitch 7.9×10¹⁰ against
    width 4.6×10¹⁰;
  - both Cuccaro chains (`relocMajChain`, `relocUmaChainRev`): pitch two MAJ
    (or UMA) spans against one. The chain span 1.615×10¹⁰ = n (2086) × 2 ×
    3.87 ms.
- **Cause.** R1.6 lowers `if p then x else y` as two guard loops,
  `for rv_g < [p]` and `for rv_e < [¬p]`, each charged `[p]·P` exactly. An
  enclosing loop needs a binder-free pitch, and `Gexpr.bound_over` bounds
  `[p]·P_g + [¬p]·P_e` term by term, so every trip is charged
  `P_g + P_e`. The chain bodies are `if k = 0 … else …`.
  - In the window loop the same bound turns a condition true for no trip
    into a phantom (ehL + nA − wExp) × 22 s ≈ 6.65×10¹³ ns per trip.
- **Rule** (`FORMALRV_EXCLUSIVE_BRANCHES=1`, `rules2.ml`, scratch). When the
  two brackets are provably complementary, the clock advances by
  max(P_g, P_e) instead of [p]·P_g + [¬p]·P_e.
  - The proof is syntactic: hi_g = 1 ∸ hi_e with hi_e = 1 ∸ (…) ∈ {0, 1}, so
    exactly one branch runs.
  - Placement is unchanged: the else branch starts after [p]·P_g, which is 0
    whenever it runs, so every trip still ends within max(P_g, P_e).
  - A first version started both branches at the same instant. The VM's
    compositional frame check refused it (`QUBIT_BUSY`), because it does not
    know the two guard loops are exclusive.
  - The rule is skipped inside a recursive gadget's own branches.
    `unaryQROMSegCoh`'s base case must not depend on the child's cost, and R2
    refuses otherwise.
- **Result** (measurement mode, VM walk 660 s): `RESOURCE_VALIDATED`, runtime
  bound **7.18×10¹⁶ ns** (from 8.04×10¹⁶).
  - Both Cuccaro chains, the runway addition, `cosetPrepFromZero` and
    `mulAccConst` are exactly 2.00× faster; the multiplication 1.27×.
  - The total moves less because the main window loop is dominated by a
    different bound defect. Its pitch is 2.37×10¹⁴ ns per trip:
    - 1.03×10¹⁴ for its four multiply-adds;
    - 2.2×10¹¹ for two windows' five feedback rotations;
    - 1.33×10¹⁴ for two terms 22 s × (ehL + nA − wExp) under a bracket that
      is 1 only on the last of 303 trips, where the factor is 4, not 3,024.
      `bound_over` pairs the bracket's last-trip maximum with the factor's
      first-trip maximum.
- **Concurrent idle maintenance: not usable in this form.** With the idle loop
  split between parents, a loop of merges whose parent moves with its binder
  (`cxCascade`, parent `cBase + cStride·i`) has binder-dependent idle ranges.
  The VM can then no longer summarize trips. The run reached 35 GB and was
  stopped. The flag stays off.
- **Concurrent idle maintenance** (`FORMALRV_CONCURRENT_IDLE=1`, scratch
  rework). Idle-patch maintenance runs alongside the parents' extraction
  instead of after it.
  - The earlier attempt was refused with `QUBIT_BUSY`: the idle loop's hull
    covered the parents. Idle data patches are now disjoint loop ranges between
    the excluded parents, `[0, min e)` and `[e_i + 1, next_i)`, in monus
    arithmetic.
  - The step's end is `after + (t ∸ after)`, not `max_idx`, which is a sum for
    symbolic arguments.
- **Peeling the program's last trip** (`FORMALRV_PEEL_LAST=1`, `rules2.ml`,
  scratch).
  - Rule: the program unit's outermost calling loops are lowered as trips
    [lo, lo′) and [lo′, hi), with lo′ = lo + ((hi − 1) ∸ lo), over the same
    body. Each part's pitch is then bounded over its own range.
  - Scope: only the program unit's outermost loops, so the listing grows by
    one body per such loop.
  - Main loop pitch: 2.37×10¹⁴ → 1.035×10¹⁴ ns for trips 0–301, and
    1.035×10¹⁴ for the last trip (four multiply-adds plus the real feedback
    rotations).
  - Result (measurement mode, VM walk 612 s): `RESOURCE_VALIDATED`, runtime
    bound **3.14×10¹⁶ ns** (≈1.0 year), 2.28× below the exclusive-branch run.
- **Remaining pitch defect of the same kind.** The multiply-add window loop
  (`k < numWinMul`, 418 trips) has pitch 6.18×10¹⁰ against a measured width of
  2.90×10¹⁰.
  - About 2.9×10¹⁰ of it is the window-copy bookkeeping (`copyWindowTo` across
    the two runway pieces): monus clamps of wMul·(k+1) against gSep and
    gSep + pieceLen.
  - Each trip really copies wMul = 5 bits (the copy's measured span is
    2.8 ms). The term-by-term bound again combines maxima attained at
    different k.
  - Peeling does not apply, because the clamp changes mid-range at the piece
    boundary.

### Case-split loop bound (2026-09-25, scratch)

- **Cause.** `Gexpr.extremes` is interval arithmetic. It bounds each operand of
  a monus separately, so the copy's trip count
  `min(gSep, (k+1)·wMul) ∸ k·wMul` is priced at its first term's last-trip
  maximum minus its second term's first-trip minimum: about 1,024 instead of
  5. This is the classic dependency problem of interval arithmetic.
- **Rule** (`FORMALRV_CASE_BOUND=1`, `Gexpr.case_bound`, used by R2 for loop
  periods only).
  1. Split the per-trip width into summands, distributing binder-free factors
     over sums.
  2. In each summand, find the primitive threshold atoms: monus nodes whose
     sides are polynomials and whose difference is affine in the binder, with
     a slope of one sign.
  3. For each assignment of the atoms' truth values, compute the exact binder
     range where it holds, as a ceiling-division cut per atom. With a zero
     slope the atom is a constant, and the cut is 0 or `hi`.
  4. Substitute the atoms' brackets, cancel every monus whose polynomial
     difference has one sign, and bound the rest with `extremes` over that
     range.
  5. Take the maximum over assignments, each weighted by its range being
     nonempty.
  - Every binder value lies in its own assignment's range, where the rewritten
    summand equals the original, so the result is an upper bound.
- **Keeping expressions small.** A monus maximum names one operand twice, so a
  chain of maxima is linear as a DAG but exponential as a tree. The first
  version drove one compile past 40 GB, because later passes walk expressions
  as trees (for example `collect_sum`'s structural lookup). The rule now:
  - enumerates only assignments closed under the atoms' implications (same
    slope, intercepts differing by a polynomial of one sign): 9 of 32 for the
    window copy;
  - drops implied constraints from each range;
  - combines cases with a balanced maximum;
  - caps polynomial size (48 monomials) and time (2 s);
  - keeps the plain bound for a summand whose split tree exceeds 64× its plain
    tree + 16,384, and for a whole width beyond 64× + 4,096.
- **Tests.** `test/case_bound_check.ml` draws random expressions of the
  program's shapes: window trip counts in R1's min encoding, a bracket times a
  ladder factor, decreasing atoms, nested brackets and random trees.
  - Parameters go down to 0, and ranges are symbolic.
  - 32,569 checks: the bound is never below the true maximum. It equals the
    true maximum on 79% of ranges, and averages 0.39× the interval bound on the
    window template.
  - A Python prototype on the actual window width gave 2.904×10¹⁰ against a
    true maximum of 2.903×10¹⁰.
- **In GE2021.** The window loop's pitch falls from 6.18×10¹⁰ to 2.904×10¹⁰ ns,
  its measured width.
  - With the case bound alone, both earlier phantoms remain: the ladder term in
    the main loop and the branch pair in the adder chains. All three rules stay
    on together.
- **Result** (exclusive branches + peel last + case bound, VM walk 650 s):
  `RESOURCE_VALIDATED`, runtime bound **1.485×10¹⁶ ns** (≈0.47 years), against
  3.14×10¹⁶. Contract mode with 229 tightened contracts and frozen VM v33
  admits the same bound.
  - Every loop whose measured width exceeds 10⁷ ns now has a declared pitch
    within 5% of that width. The loop-timing artifacts are closed.
  - A lookup-add step (`gLaRwAtLoaded`) is 2.9×10¹⁰ ns = 29 s: lookup 8.4 s,
    addition 17 s, unlookup 3.7 s. The program runs 303 × 4 × 418 ≈ 506,000
    such steps.
  - The paper's roughly 8 hours over the same step count is about 57 ms per
    step, so the remaining factor, about 510×, matches the whole program's.
    It is per-operation cost: serial merges of about 250 µs each and Toffoli
    corrections charged unconditionally.

### Merge model: rounds of the merged region (2026-09-26, scratch)

The owner chose the merge model as the next item. The earlier decision stands:
keep the code-agnostic product measurement (one check qubit, cat-state ladder)
and overlap it with patch maintenance.

**Where a merge's 250 µs went.** One fused CX between two d = 27 data patches
(two merges) took 561.7 µs on the paper-shared machine. For one merge:

| Part | Time |
|---|---|
| 27 joint-check rounds of 5.05 µs (each with two 1.5 µs routes) | 136 µs |
| then the parents' own 27 rounds | 41 µs |
| then the idle patches' 27 rounds and their decode | 51 µs |
| then two more decodes, one after the other | 20 µs |

The paper's merge is d rounds of one 1 µs cycle of the merged region, with
every patch maintained in the same cycles.

**Rules** (scratch `rules2.ml`, opt-in; default output is byte-identical):
- **Merged rounds** (`FORMALRV_MERGED_ROUND`).
  - R2 holds a merge back until the next statement. When that statement is
    the merge's own extraction, R2 lowers both as one loop. One trip is one
    round of the merged region: the joint checks and every parent's own round.
  - A parent's round starts once the joint check's ladder has left the
    parent's data. The surgery ancilla's own check starts once that ladder has
    released the ancilla. The readouts overlap on disjoint qubits.
  - The parents' workspace is laid out round-major, so each trip's requests
    fit in one stride; that is the VM's loop-private rule.
  - A merge followed by anything else is emitted unchanged.
- **One route per merge** (`FORMALRV_MERGE_ROUTE_ONCE`). One route licenses
  the operands, the surgery ancilla and all of the merge's check qubits for the
  whole merge. Nothing moves between rounds. Per-round cat helpers are
  requested next to the routed check qubit. Fan-out families keep their
  per-round routes.
- **Decodes together** (`FORMALRV_MERGE_DECODE`). The decodes after a merge
  start when its rounds end, concurrently with the idle maintenance, instead of
  one after another after it.
- **Standard round** (`FORMALRV_STANDARD_ROUND`, with local checks).
  - The rotated surface code's standard four-layer schedule. Data qubit q is at
    row q/d, column q mod d. X checks touch the NW, NE, SW, SE corners in
    layers 1–4; Z checks touch NW, SW, NE, SE.
  - R2 uses it only after checking that no data qubit is touched twice in a
    layer, and that every X/Z pair touches all shared qubits in the same order.
  - A round is 1025 ns instead of 1525 ns. The paper's cycle is 1000 ns; the
    25 ns difference is the X checks' H.
  - The greedy coloured schedule it replaces staggers CNOTs over about 14
    layers at d = 27 (9 at d = 3).

**Verification** (`test/fused_cx.ml`, scratch).
- *Merged rounds.* The production R1 lowers `measure Z q[0] Z q[1]` and
  `measure X q[0] X q[1]` on a three-patch repetition code (three rounds, one
  idle patch). R2 lowers the merge, its extraction and the idle maintenance.
  - The simulated circuit acts on an encoded Choi input: every patch is
    encoded and entangled with a reference.
  - Result: the Lüders instrument of the logical product, with every patch
    still encoded and nothing left live. Instrument error ≤ 8×10⁻¹⁷, with the
    rules off and on. The X case takes the cat-state path.
- *Standard round.* On the d = 3 surface code: CNOT depth 4 against 9.
  - Two rounds from |0…0⟩: every check repeats its first outcome.
  - Each of the 18 single-qubit X and Z errors inserted between the rounds
    flips exactly the checks of the other type that contain its qubit.
  - The d = 27 code passes the layer and order checks.
- The rest of the suite passes unchanged.

**One fused CX** (VM measurement mode, `RESOURCE_VALIDATED` in every row):

| Configuration | One CX | One merge |
|---|---|---|
| before | 561.7 µs | ≈250 µs |
| + merged rounds | 479.3 µs | |
| + one route per merge | 328.4 µs | |
| + decodes together | 288.4 µs | ≈113 µs |
| + standard round | 239.8 µs | |
| + overlapped checks | 220.9 µs | ≈85 µs |

A merge is now one 1.5 µs route and 27 merged rounds of 1.7 µs, followed by
27 idle rounds of 1.025 µs and a decode.

**Full program** (paper-shared CCZ machine, all earlier rules, VM walk about
11 minutes each):

| Configuration | Runtime bound | Lookup-add step | Mode |
|---|---|---|---|
| case-split loop bound (above) | 1.485×10¹⁶ ns | 29.0 s | contract, v33 |
| + merged rounds, one route, decodes together | 8.17×10¹⁵ ns | 16.0 s | contract, v33 |
| + standard round | 6.92×10¹⁵ ns | 13.5 s | contract, v33 |
| + overlapped checks | **6.54×10¹⁵ ns** (≈0.21 years) | 12.8 s | contract, v33 |

- Each contract-mode row used 229 tightened contracts on the unchanged machine
  file.
- Peak qubits are unchanged at 23,049,643.
- Peak parallel gates rise from 5.95M to 11.3M with the standard round.
  Running every patch's four layers at once is the paper's own model, so this
  is not a new artifact. `max_parallel_gates` is an extension parameter that
  needs a stated value.
- A lookup-add step is now: lookup 4.0 s, addition 7.2 s, unlookup 1.5 s.
  - Against the paper's roughly 57 ms per step, the factor is about 224×,
    down from 510×.
  - A MAJ is 1.69 ms, down from 3.87 ms.

**What remained in a merge:** idle maintenance ran after the merge, not
during it (37.7 µs of 85). It is now done; see the next section.

### Idle patches maintained during the merge (2026-09-26, scratch; VM v36)

The owner chose this as the next item.

**Why not a guarded loop beside the merge.**
- The VM summarises a loop's footprint as one affine hull. An idle-patch loop
  that skips the parents still has the parents inside its hull.
- The hull could only be refined with holes in the VM's footprint model.
- Splitting the loop around the parents was tried before and abandoned
  (`FORMALRV_CONCURRENT_IDLE`).

**Rule** (`FORMALRV_MERGE_IDLE`, with the merged-round rules).
- Inside each merged round, after the joint check has left the parents'
  data, every live block runs one round as one concurrent loop. This covers
  every data patch, every maintained logical-ancilla block and range, and the
  parents themselves.
- Within a round the ladder and that loop are sequential, so no hull ever
  meets a busy qubit. Every patch runs its round in every round of the merge,
  which is the paper's model.
- The workspace is round-major. Each block's records are contiguous, and its
  decode starts when the rounds end. These decodes replace the merge's own
  syndrome decode, since the parents' records now come from this loop.

**Verification.**
- `test/fused_cx.ml`: the merged-round Lüders test with the rule on, for Z⊗Z
  and for X⊗X through the cat-state check. The idle third patch is included.
  Instrument error ≤ 8×10⁻¹⁷, every patch still encoded, nothing left live.
- One fused CX is `RESOURCE_VALIDATED` at 165.6 µs, against 220.9. A merge is
  now about 57 µs: one 1.5 µs route, 27 merged rounds of 1.7 µs, one decode.

**Two VM changes** (scratch, frozen v36 = v33 + both).
Each change is identical to its predecessor on the corpus: 1,290 of 1,290
reports, plain and resource-validating runs of 645 programs.
- **v34: exact fallback on a register bound.**
  - A call argument that is not affine in the loop indices is abstracted by
    its interval. One such argument is `geSemiclassicalWindow`'s rotation
    address `addrZone·[k=0] + [k≥1]·(i + m·wExp + recBase − 1)`.
  - The interval sums the two exclusive branches, so it overshoots the data
    register. The callee's route was then refused as `REGISTER_BOUNDS`.
  - Before this rule, idle loops depended on that argument and forced the
    exact per-trip fallback, which hid the problem.
  - A register-bound failure under an abstracted argument now takes the same
    exact fallback as `NONUNIFORM_LOOP`. The bound is then rechecked with exact
    values.
- **v36: borrowed views may partially overlap.**
  - With every patch maintained, the whole data register becomes one borrowed
    view. A later parent access with parametric terms could not be proved
    inside it, and was refused as `SYMBOLIC_OWNERSHIP`.
  - That refusal disabled parametric summaries: after three failures the VM
    walked every argument set concretely. `unaryQROMSegCoh` was walked 29,047
    times against 231, and the walk passed 10⁹ nodes.
  - The frame checker already accepted a union of borrowed views when every
    overlapping entry was borrowed. v36 applies that rule per entry.
    Partial overlap with an owned allocation is still refused.
  - The full walk is back to about 35M nodes and 17 CPU-minutes.
- v35, a memo of exact call sites, had no measurable effect; v36 contains it.
- The canonical OCaml VM needs the v34 and v36 changes before this rule can
  be adopted canonically.

**Full program:** `RESOURCE_VALIDATED` at **5.11×10¹⁵ ns** (≈0.16 years),
against 6.54×10¹⁵.
- Peak qubits: 23,050,384 (+741).
- A lookup-add step is 10.0 s: lookup 3.2 s, addition 5.5 s, unlookup 1.2 s.
  That is about 175× the paper's 57 ms, down from 224×.
- A MAJ is 1.29 ms, against 1.69 ms.

Beyond the merge itself:
- A merged round is 1.7 µs, not 1 µs. The joint check's preparation (helper
  reset, H, cat tree) and ladder come before the rounds, and an extraction
  call holds its block's data for its whole span.
- Toffoli corrections are still charged unconditionally.
- Independent merges still run one after another.
- One factory serves every request.

### AutoCCZ Toffolis, just-in-time factory requests, grouped reads (2026-09-26, scratch; VM v37)

The owner approved AutoCCZ states and asked that they fit the VM design: a
factory is a system call.

**Why.**
- GE2021's adder is "fuelled by AutoCCZ states" (main.tex 773–775). A layout
  of "CCZ fixup" boxes turns each factory's CCZ state into an AutoCCZ state
  ahead of time (804).
- Our Toffoli used a plain CCZ state and then applied its three Clifford
  fixups — CNOT(b→t)^ma, CNOT(a→t)^mb and CZ(a,b)^mt — as full
  lattice-surgery operations on the data.
- Those fixups were about 497 µs of a 1,287 µs MAJ.

**AutoCCZ** (Gidney & Fowler 2019, arXiv:1905.08916, §3; scratch
`FORMALRV_AUTOCCZ`).
- **Production is a system call.**
  - `magic |AutoCCZ>` → `request_magic state=|AutoCCZ>` is served by the VM's
    factory service against `spec factory_autoccz`. The fixup box is not
    modelled as a circuit.
  - Nine output blocks: the CCZ state x, y, z and one delayed-choice routing
    pair per possible CZ fixup. Each pair is prepared as CZ|++⟩ and
    CNOT-linked from its two state qubits.
  - Contract (`full_paper/paper_shared_autoccz.machine`):
    - output 9 × 729;
    - workspace = the CCZ factory's × (1 + 6/16), since the paper's layout has
      6 rows of fixup boxes per 2 × 8 rows of factories;
    - latency 135 µs, since the fixup overlaps the routing of the factory's
      output (§3).
- **Consumption is ordinary program operations.**
  - M(Z_a Z_x), M(Z_b Z_y), M(X_t Z_z), then X reads of x, y, z. These are
    unchanged from the CCZ-state Toffoli.
  - For each pair, its selector m (ma for the (b,t) pair, mb for (a,t), mt for
    (a,b)) chooses the read basis: both routing blocks are read in Z if m = 1
    (apply the CZ) and in X if m = 0 (skip it).
  - The results update only Pauli frames:
    - apply: Z_u^(z₂ ⊕ p_v) · Z_v^(z₁ ⊕ p_u);
    - skip: Z_u^x₁ · Z_v^x₂.
    - The skip frames are written as an unconditional frame plus the same frame
      guarded by m. Frames add, so no negated guard is needed.
  - Nothing touches the data after the merges.
- **The delayed-choice read** is a new `.qec` statement,
  `measure choice <sel> in Z[block] -> c[..)`. R2 lowers it to existing
  SysProg operations: a transversal H layer guarded by the selector, then an
  X measurement of every physical qubit of the block. The logical values are
  record parities (Z row, X column) written with the existing parity step.
- **VM v37** = v36 plus acceptance of `state=|AutoCCZ>` against
  `spec factory_autoccz`, with no fallback to the plain factory.

**Two scheduling rules** (scratch):
- **Just-in-time requests** (`FORMALRV_MAGIC_PREFETCH`). A magic request and
  its block allocation are placed one reset plus one factory latency before
  the statements that use the state, clamped at the start of the region. The
  state arrives exactly when it is needed, overlapping the preceding
  rotations, so it never waits unmaintained.
- **Grouped reads** (`FORMALRV_READ_GROUP`). Consecutive destructive reads of
  distinct blocks, each with its decode, start together. The AutoCCZ lowering
  emits its nine reads before its classical parities and frames.

**Verification** (`test/fused_cx.ml`, with the harness serving the nine-block
AutoCCZ system call):
- the CCZ core through AutoCCZ equals CCZ on 400 sampled trajectories of the
  Choi input;
- CCX, MAJ and UMA through AutoCCZ each equal the gates on 200;
- the rest of the suite passes, also with both scheduling rules on.

**One MAJ:**

| Configuration | Time |
|---|---|
| before | 1,286.7 µs |
| AutoCCZ | 855.5 µs |
| + just-in-time request | 720.2 µs |
| + grouped reads | 635.7 µs |

Each row is `RESOURCE_VALIDATED`.

**Full program:** `RESOURCE_VALIDATED` at **3.53×10¹⁵ ns** (≈0.11 years),
against 5.11×10¹⁵.
- Peak qubits: 23,215,633.
- A lookup-add step is 6.9 s: lookup 2.7 s, addition 3.0 s, unlookup 1.1 s.
  That is about 121× the paper's 57 ms.
- A MAJ is 636 µs and a UMA 824 µs.

**What still separates us from the paper**, ordered by estimated effect:
1. **Timelike versus spacelike carry.**
   - The paper tiles every MAJ block of an addition across space. The carry
     propagates through space, and only the control system's delayed-choice
     decisions ripple, one reaction time per Toffoli (autoccz §5,
     "propagates nothing past-to-future").
   - Our program runs the MAJs one after another on the same carry qubit. Each
     MAJ therefore costs several merge times, not 10 µs.
   - Closing this needs the ripple-carry chain compiled spacelike, which is a
     structural change.
2. **Independent merges still run one after another.** This includes the
   Toffoli's three disjoint parity merges, and the four π/4 rotations of a
   MAJ's CXs (about 450 µs).
3. **A merged round is 1.7 µs**, against the paper's 1 µs cycle.
4. **Space.** The program keeps 15,792 logical data patches, against the
   paper's ≈ 6,200 logical data qubits. The excess is two padded
   4,250-qubit registers and 3,029 qubits of encoded outcome memory
   (plan item 8). Our 23.2M-qubit peak matches the paper's 22.3M only because
   factories, fixups and routing are VM services, not tiles.
5. **Extension parameters** are still loose placeholders (plan item 1).
   *Status (2026-09-26):* replaced by the paper-board system specification
   (see "The system specification, and streamed decoding").

### The system specification, and streamed decoding (2026-09-26, scratch; VM v38)

The owner: the extension values "cannot be placeholders ... they are the key
idea of our paper, and I expect to find gaps due to these system limits".

**The rule.** The system is exactly the paper's own board, 226 × 63 = 14,238
logical tiles (main.tex l.911), each running its d = 27 round every 1 µs cycle.
Each extension capacity is what that steady state needs as the VM charges it.
A faithful schedule that needs more is doing more than the paper's own board
does while idling. Such an excess is a candidate gap, reported with this rule.
File: `compiler/_scratch/ge_cp_repro/full_paper/paper_system.machine`; the
derivation of every field is in `full_paper/README.md`.

| Field | Value | Derivation |
|---|---|---|
| qubits | 22,325,184 | 14,238 tiles × 1,568 = 2(d+1)² (l.926–927) |
| max_parallel_gates | 10,365,264 | every measure qubit of the board in one gate of the densest layer (14,238 × 728) |
| ancilla_bandwidth | 41,461,056 qubits/µs | every measure qubit reset within one 250 ns reset |
| classical_data_bandwidth | 20,730,528 bits/µs | every outcome sent within its 550 ns readout (the VM's integer rate is 2 bits/µs per readout) |
| decoders | 14,238 | one streaming decoder per tile |
| qubit_routing_bandwidth | 2,834,944 qubits/µs | the 8 routing rows of the operating area (l.804), 8 × 226 tiles × 1,568, reconnected once per route |
| route_latency_ns | 1,000 | one cycle to open a corridor |
| factory contracts | 120 tiles (CCZ, T); 165 with the AutoCCZ fixup boxes | footprint 15 × 8 (l.801); 6 fixup rows per 2 × 8 factory rows (l.804); each field is the tiles' share of the budget above |

Shared values are unchanged: 25/50/550/250 ns primitives (the 1 µs cycle),
10 µs decoder latency (the reaction time), 135 µs factories (5d), 28 factories.

**Streamed decoding** (`FORMALRV_STREAM_DECODE`, VM v38 `decode_syndrome …
streamed`).
- Before it, the VM charged every syndrome bit twice: once on the measurement
  that produced it, and again on the decoder that read it. The fan-out's
  coupled decode (2,049 patches × 27 rounds) was sized against the placeholder
  bandwidth and needed 4.1×10¹⁰ bits/µs, 2,000× the board's syndrome stream.
- A streamed job's input was sent by the measurements themselves. The job
  charges no further traffic and holds one decoder for the 10 µs latency after
  its last input. That is the paper's model: decoders keep up with the stream,
  and the reaction is 10 µs after the last measurement.
- v38 = v37 plus `streamed`; 1,290 of 1,290 corpus reports identical.

**First run against the system** (`pairs_sd`, AutoCCZ configuration, streamed):

| Resource | Measured peak | Limit | Ratio |
|---|---|---|---|
| qubits | 23,207,597 | 22,325,184 | 1.04 |
| max_parallel_gates | 11,379,364 | 10,365,264 | 1.10 |
| decoders | 15,914 | 14,238 | 1.12 |
| classical_data_bandwidth | 23,169,372 | 20,730,528 | 1.12 |
| ancilla_bandwidth | 46,015,460 | 41,461,056 | 1.11 |
| qubit_routing_bandwidth | 56,351 | 2,834,944 | 0.02 |

- The VM refuses at the first limit: `CAPACITY_NOT_ADMITTED`, peak qubits
  23,207,597 > 22,325,184.
- **This is our artifact, not a gap.** Every excess equals the ratio of our
  ~15.9k live logical blocks to the paper's 14,238 tiles. The program keeps
  15,792 data patches, where the paper's registers occupy about 30 rows × 226
  = 6,780 tiles (l.805–806):
  - p and w are 4,250 patches each: each carries its own lookup-output area,
    where the paper has one;
  - acc and add (4,173 patches) are |0⟩ after `cosetPrepFromZero` (its spec's
    ensures clause) and unused afterwards, but stay allocated and maintained for
    the whole run;
  - 3,029 patches hold measured exponent bits (plan item 8).
  These are source-layout choices (the runway switch, formalrv-9b, is changing
  the layout); the compiler reports them.
- With streaming, the classical demand is 1,456 bits/µs per live block: the
  readouts alone.

### Clifford fusions and the reset primitive (2026-09-26, scratch)

ppmc renders every Clifford as π/4 rotations, each through its own |Y+⟩ port.
Each such rotation costs a |Y+⟩ preparation with d rounds, a merge and a
readout, about 112 µs. The paper uses lattice-surgery CNOTs and X-basis
readouts. Three R1 rules replace the rotation shapes that GE2021 still
contained; each is checked by simulating the emitted circuit.

| Rule (flag) | Source shape | Lowered as | Evidence |
|---|---|---|---|
| CX pair (`FORMALRV_FUSE_CX_PAIR`) | CX(c,t) CX(c,u) with ppmc's merged Z_c quarters (the MAJ's opening, 23 statements); and CX with its Z_c quarter first (the UMA after Toffoli fusion) | one fan-out CNOT (two merges and a readout); an ordinary lattice-surgery CX | MAJ/UMA pair, 200 trajectories each equal the gates, 0 Y-ports |
| Hadamard readout (`FORMALRV_RESET_READ`) | H as R(Z)R(X)R(Z), a Z readout, then a flip back to 0 | a destructive transversal X read bound to the same record, then `reset Z[q]` | unlookup and MBU shapes, 100 trajectories each equal the ideal branch |
| H·CX·H (`FORMALRV_FUSE_HCXH`) | H_t, CX(c,t), H_t | one lattice-surgery CZ | MBU CZ, 100 trajectories |

- R(Z)R(X)R(Z) conjugates Z to X for either uniform sign, so the record keeps
  its distribution. Guard bodies that follow the reset must not name the reset
  wire; 8 name a wire not proved distinct and are kept as obligations, as the
  other fusions keep theirs.
- **`reset P[block]`** is the owner-approved primitive (2026-09-26). It prepares
  the +1 eigenstate of logical P on a data block and discards the old state.
  R2 measures every physical qubit in P's basis, frames each on its own outcome,
  then re-encodes the block with d rounds (the same re-encode as the
  destructive data readout). A destructive read immediately followed by a
  reset of the same block skips the read's own re-encode.

Measured with the realistic machine's timing (capacities loosened to measure):
3.50×10¹⁵ → 3.01×10¹⁵ (CX pair) → 2.47×10¹⁵ (reset read) → 2.13×10¹⁵ ns
(H·CX·H). The lookup-add step is now 4.14 s: lookup 1.65 s, addition 2.13 s,
unlookup 0.35 s.

**The next limit is our maintenance model, not a rule.** The two runway pieces
of an addition run one after another (2.13 s = 2 × 1.07 s). The paper runs "the
left and right halves ... completely independently and in parallel" (l.820).
They cannot overlap here, because each merge maintains every block in every
round (`FORMALRV_MERGE_IDLE`): two concurrent merges would both drive the same
idle patches. The same constraint blocks concurrent independent merges, the
spacelike MAJ sweep, and the double-access lookup. Design note:
`compiler/_scratch/spacelike/DESIGN.md`.

### Background maintenance, decoder throughput and concurrent operations (2026-09-26, scratch; VM v39–v40)

Owner decisions (2026-09-26): background maintenance; add `decoder_bandwidth`;
the layout changes go to formalrv-9b (declined for their current switch because
each reopens proved rows; recorded as follow-up requests in their handoff).

**Background maintenance** (`FORMALRV_BACKGROUND`, VM v39).
- Every live logical block runs its round every cycle as a background service,
  declared once by `spec maintenance`: one block's 728 measure qubits and the
  peak demand of one standard round (728 gates, 1,456 bits/µs, 2,912
  qubits/µs, one decoder), with the round period.
- VM v39 charges the service to the whole data register for the whole run, and
  to each logical-ancilla block while it is allocated (`patch` on its request
  and release). A frame that ends with a patch still charged is refused
  (`MAINTENANCE_RETAINED`).
- The listing no longer spells idle rounds out. Idle maintenance emits nothing;
  a d-round wait (preparation, re-encode, reset) keeps its time; a merge keeps
  one parent round of time inside each merged round; the syndrome decodes of
  maintained blocks are the background decoders'. The lookup fan-out's merged
  round is its cat-tree joint check alone, since the parents' own rounds fit in
  its spread and unspread phases.
- Semantics: all logical-channel simulations pass with the flag (Toffoli
  shapes, fusions, reset reads, lattice-surgery CX/CZ). The |+⟩ code-state
  check does not apply: it inspects projection by listed rounds, which the
  service now performs.
- R2 bug found by the VM on the way: a release was placed at the end of the
  last-listed use, not the latest-ending one. Fixed for background mode.

**Decoder throughput** (machine key `decoder_bandwidth: 728 bits/us`, VM v40):
one tile's syndrome stream, the rate a real-time decoder per tile must sustain.
A streamed decode of R rounds has input window R × round; if its N bits need
longer at `decoder_bandwidth`, it finishes that much later. A plain decode that
needs a faster input is refused.

**Concurrent operations.**
- Parallel runway pieces (`FORMALRV_PARALLEL_TRIPS=gRunwayAdd`): the paper adds
  the two pieces "completely independently and in parallel" (l.820). Each trip
  has its own ancilla and record slots; the VM checks that no qubit is used by
  two trips at once.
- Merge groups (`FORMALRV_MERGE_GROUP`): consecutive merges on distinct blocks
  start together (e.g. the Toffoli's three parity merges). If two parents alias
  at run time the VM refuses the overlapping use.

**Measured** (realistic machine's timing and `decoder_bandwidth`, capacities loosened to
measure; VM v40 measuring build; every row `RESOURCE_VALIDATED`):

| Step | Runtime bound (ns) | Lookup-add step | Addition |
|---|---|---|---|
| H·CX·H as CZ (previous row, explicit maintenance) | 2.13×10¹⁵ | 4.14 s | 2.13 s |
| Background maintenance | 2.01×10¹⁵ | 3.90 s | 2.07 s |
| + parallel runway pieces | 1.49×10¹⁵ | 2.87 s | 1.03 s |
| + merge groups | 1.35×10¹⁵ | 2.60 s | 0.79 s |

- The VM's walk of the whole program fell from about 25 to about 5 minutes,
  because idle rounds are no longer spelled out.
- Against the system: still refused on peak qubits (23.56M > 22.33M), for the
  layout reason above. Two factories are now in use at once (one per piece).
- Merge groups: per gadget, MAJ 343 → 227 µs and UMA 631 → 515 µs. Inside the
  self-recursive lookup a symbolic maximum compounded the span to about 10⁷² ns,
  so groups form only on literal clocks and never in a self-recursive gadget.
  Whole program with them: `RESOURCE_VALIDATED` at 1.35×10¹⁵ ns (addition
  0.79 s, lookup-add step 2.60 s). The VM's summary reuse falls to zero and the
  walk takes 18 minutes instead of 5.
- Overlapping consecutive loop trips (e.g. starting the next UMA's factory
  request under the previous UMA) is refused by the VM whenever the trips share
  a patch at all (`LOOP_BORROW_OVERLAP`), even if the overlap touches only fresh
  ancillas. Call port timing therefore needs time-resolved borrowing in the VM.

### Time-resolved borrowing and call port timing (2026-09-26, scratch; VM v41)

**VM v41: time-resolved borrowing.**
- A frame summary's borrowed inputs now carry use windows: for each piece of
  a borrowed input, the time from its first use to the end of its last use.
  When a call, guard or loop is absorbed, a windowed piece is busy in the
  caller only inside its window. An input that no window covers stays busy for
  the whole frame, as before. Windows of one absorbed summary never conflict
  with each other, because the summary's own check already ordered them.
- Overlapping loop trips may share a piece only in source order: for every
  trip shift j that overlaps, trip k's use must end before trip k+j's use
  starts. A later trip that would touch a shared qubit first is refused
  (`LOOP_BORROW_OVERLAP`).
- Pieces of different symbolic shapes must have whole-loop hulls that are
  disjoint for every value the enclosing bounds allow.
- Unit listings: `compiler/_scratch/background/vmtests/`. They cover:
  - a shared block used by consecutive trips at disjoint times (accepted), at
    overlapping times (refused), and in reversed order (refused);
  - caller uses outside a callee's window (accepted) and inside it (refused);
  - two calls sharing a block at disjoint times (accepted);
  - block parameters from an enclosing loop with the same shape, 5 blocks apart
    (accepted) and 1 block apart (refused);
  - block parameters of different shapes (`10r` and `11r + 5`: disjoint over
    the loop's bounds, accepted; `10r` and `11r + 1`: refused).
  The six earlier unit listings give the same results.
- Differential v40 → v41 over the corpus (645 programs, plain and
  validating): 1,288 of 1,290 reports identical. The other two are the
  refused control `IdleMaintenance/controls/shared_data.sysprog`, still
  `QUBIT_BUSY`, whose message now names the narrower window (20,400 ns instead
  of 23,400 ns).
- The whole GE2021 merge-group listing gives the identical report (1.349×10¹⁵
  ns, same peak qubits, same per-gadget spans). The walk needs about 55% more
  VM CPU (963 s → 1,496 s).

**R2: call port timing** (`FORMALRV_PORT_PITCH`, with `FORMALRV_BACKGROUND`).
- Each lowered gadget exports, for every block it is passed, when it first
  uses it and when its last use ends, relative to its start. The table is
  read from its lowered listing, whose times are literal.
- Scope: a source loop whose trip is one call, or one if/else pair of calls.
- Rule: such a loop gets the smallest pitch at which a later trip uses every
  shared block only after the earlier trip's last use of it.
- A branch whose bracket selects only the first or only the last trip counts
  on that trip alone. So the MAJ chain's `k = 0` carry-in block is never
  paired as a later trip.
- Blocks of different symbolic shapes are taken as distinct. The VM checks
  that claim with the bounded-hull rule above.
- Pitches (the binding pair in parentheses):

  | Chain | Trip width | Pitch | Binding pair |
  |---|---|---|---|
  | MAJ | 227.1 µs | 141.0 µs | this MAJ's last use of the carry ends at 226.9 µs; the next MAJ first reads it at 85.9 µs |
  | UMA | 514.9 µs | 378.6 µs | the carry handed down to the next UMA |
  | uncompute MAJ | 514.9 µs | 224.6 µs | |
  | uncompute UMA | 528.8 µs | 500.2 µs | |

  All other loops keep the sequential pitch, because their trip is not a
  single call.
- VM v41 first refused the pitched MAJ chain: its a- and b-register blocks
  have different symbolic shapes, and v41 then required identical terms. With
  the bounded-hull rule the listing is admitted.

**Measured** (same machine and loosened capacities as the table above; VM v41
measuring build):

| Step | Runtime bound (ns) | Lookup-add step | Addition | Peak qubits |
|---|---|---|---|---|
| Merge groups (previous row; v41 reproduces it exactly) | 1.349×10¹⁵ | 2.60 s | 0.79 s | 23.56M |
| + call port timing | 1.227×10¹⁵ | 2.37 s | 0.55 s | 24.65M |

- The longest instance of each chain (maximum over all call sites, some with
  a longer piece than the runway addition's): MAJ chain 474 → 294 ms, UMA
  chain 1,074 → 790 ms.
- Space: overlapping MAJs and UMAs hold more patches at once, so peak qubits
  rise by 1.09M. Against the system the listing is still refused on qubits,
  now by a wider margin (24.65M > 22.33M).
- Evidence: `compiler/_scratch/ge_cp_repro/pairs_pp2/` (compile script,
  listing, `loose/` and `system/` VM reports).

**R2: call prefix** (`FORMALRV_CALL_PREFIX`, value `1` for every call or a
list of callee names).
- A call starts earlier by its callee's prefix: a lower bound on the time of
  the callee's first event a caller can see. Such events are a use of a block
  it is passed, a read of a caller's record, or anything inside a runtime
  guard. What comes before (a factory request, preparing its own ancillas)
  touches only the callee's own frame, and its first visible event stays where
  it was.
- A call never starts before its gadget, its loop trip, or the runtime guard
  it is in.
- The self-recursive lookup's prefix is the minimum over its branches: 28.5 µs,
  the leaf's. An internal node's 135.5 µs cannot be used, because the
  recurrence solver bounds depth-dependent terms from above.
- Measured with every call hoisted (`pairs_cx/`, `RESOURCE_VALIDATED`):
  - runtime bound 1.227 → 1.195×10¹⁵ ns (lookup 1.514 → 1.456 s, step
    2.37 → 2.31 s);
  - peak qubits 24.65M → 27.86M.
- Where the space went:
  - All of the time gain comes from the lookup's self-calls, which add 117
    qubits.
  - The other hoists save nothing measurable but keep a callee's frame alive
    beside its caller's. For example, the UMA chain's first frame overlaps the
    last pitched MAJs: +0.82M qubits per runway piece.
  - Space is the binding limit on the paper's board, so the configuration
    hoists only the lookup's calls.
- Measured with only the lookup's calls hoisted
  (`FORMALRV_CALL_PREFIX=unaryQROMSegCoh`, `pairs_cl/`, `RESOURCE_VALIDATED`):
  - runtime bound 1.198×10¹⁵ ns (lookup 1.456 s, step 2.31 s);
  - peak qubits unchanged at 24.65M;
  - realistic machine: still refused on qubits.

**Merge groups inside the recursive lookup** (`FORMALRV_MERGE_GROUP_RECURSIVE`).
- Groups still open only on a literal clock, so no symbolic maximum enters the
  recursion. The node's three Toffoli parity merges now run together.
- Measured with the lookup call prefix (`pairs_mr/`, `RESOURCE_VALIDATED`):
  - runtime bound 1.198 → 1.138×10¹⁵ ns;
  - lookup 1.456 → 1.337 s, step 2.31 → 2.19 s;
  - peak qubits unchanged at 24.65M.
- VM cost: the walk evaluates the lookup 299,448 times instead of 18,975 and
  needs 12,410 CPU seconds instead of about 1,540. The earlier note that
  grouped merges "defeat summary reuse" is wrong: reuse was already zero. The
  groups multiply the loop partitions the VM walks.

| Step (loosened capacities, VM v41) | Runtime bound (ns) | Lookup-add step | Peak qubits |
|---|---|---|---|
| Merge groups | 1.349×10¹⁵ | 2.60 s | 23.56M |
| + call port timing | 1.227×10¹⁵ | 2.37 s | 24.65M |
| + lookup call prefix | 1.198×10¹⁵ | 2.31 s | 24.65M |
| + merge groups in the lookup | 1.138×10¹⁵ | 2.19 s | 24.65M |

## Plan (in order of measured magnitude)

1. **Machine:**
   - Align the shared parameters with the paper: 1 µs cycle from our chosen
     primitive latencies, 10 µs reaction time, d = 27, 28 factories at 5d.
   - Give every extension parameter a reasonable, documented assumption
     consistent with the shared ones.
   - *Status (2026-09-26):* done: `full_paper/paper_system.machine`, every
     capacity from the paper's own board. First refusal: qubits, caused by our
     source layout (see "The system specification, and streamed decoding").
2. **Surgery and maintenance:** maintain every patch concurrently with each
   surgery step, and model a merge round as one cycle of the merged region.
   Compiler rule, opt-in.
   - *Status (2026-09-26):* done. Merged rounds are 1.7 µs each, and every
     patch is maintained in every round of the merge (see "Merge model" and
     "Idle patches maintained during the merge"; VM v36).
3. **Stabilizer checks:** drop the per-check route for planar
   nearest-neighbour codes. Compiler rule, opt-in.
   - *Status:* done (`--local-checks`). The standard four-layer schedule
     (`FORMALRV_STANDARD_ROUND`) also brings the round to 1025 ns, against the
     paper's 1 µs cycle.
4. **Lookup writes:** write a leaf's table bits by one fan-out step.
   Compiler or program; disclosed.
5. **Unlookup:** combine the phase corrections into one masked phase flip.
   Program; exact; disclosed.
6. **Loop pitch:** tighten the loop-pitch bound. Compiler, opt-in.
7. **Factories and pieces:** overlap magic-state requests across factories,
   and check that the two runway pieces add in parallel.
8. **Exponent feedback:** classical outcome feedback instead of encoded
   outcome memory. Compiler support for cross-window record reads.
9. **Re-measure:** remaining differences, such as the explicit rotation
   synthesis, are then candidate genuine gaps and get reported with evidence.

Opt-in flags keep default compiler output byte-identical, so other papers'
artifacts and Lean certificates are unaffected.

## Overall per-run success probability (2026-09-29, formalrv-67)

The paper's figure is a 31% retry risk, about 69% success per run. `anc/estimate_costs.py`, rerun at
the RSA-2048 row (d₁ 15, d₂ 27, dev_off 4, windows 5/5, g_sep 1024), reproduces 31.0% and 5.05 h. It
combines surface-code errors 17.7%, distillation 14.7%, deviation 0.77% (4√δ) and an assumed 1%
post-processing failure.

| Factor | Paper | Ours | Class |
|---|---|---|---|
| Post-processing | 1%, from Ekerå's simulations | ≤ 0.41%, proved (`ehTail`, enumerating about 5.4·10¹⁰ lattice candidates); at Ekerå's 1.4·10⁹ our bound gives about 2.5% | F; the 99% is a simulation result, not a theorem |
| Coset and runway approximation | 0.77% | ≤ 0.39%, proved (1/2^8 at cm = 38) | F |
| Rotation synthesis | 0 (ideal QFT, line 533) | E ≈ 1.8·10⁻⁴, proved | F; the paper omits it, and it is negligible |
| Magic states | 14.7% | the compiled program has 2.72·10⁹ Toffolis against the paper's 2.70·10⁹ | F |
| Surface-code errors | 17.7% at 5.05 h | not yet bounded; see below | open |

- **The proved noise term is vacuous. That is our methodology (A), not the paper.**
  - `LogicalNoise.lean` charges each of the program's 9.8·10¹² PPM instructions the error of the whole
    machine during that instruction, and composes the charges as (1 + pL)^N_L (1 + pT)^N_T − 1.
  - At the paper's own rates that is e^3907 − 1.
  - The model is sound, but it counts every idle qubit once per instruction instead of once per round.
  - It is being replaced by a bound over spacetime locations of the compiled schedule (design:
    `docs/design/LOGICAL_NOISE_LOCATIONS.md`).
- **Surface-code errors grow with the schedule's spacetime volume.**
  - The latest whole-program VM measurement, 1.138·10¹⁵ ns at a 24.65M peak (§ "Time-resolved
    borrowing"), is about 63× the paper's per-run time. It was taken before the A.2 and paper-point
    switches.
  - At the paper's distance 27, the paper's own formula would then give about 15 expected failures
    per run.
  - Not yet attributable: the runtime gap itself is still open in this ledger. The location-based
    bound will replace this estimate.

### Location bound status (2026-09-29, formalrv-67)

- **The method** is in `docs/design/LOGICAL_NOISE_LOCATIONS.md`, with the Lean composition
  `LocationNoise.success_close`, the VM counters in fork `vm_bigint/v44loc` (merge with d5), and the
  report script `compiler/_scratch/noise_loc/location_bound.py`.
- **The RSA-2048-width readout component** (`Audit/Resource/PaperInputs/GE2021/ResourceScale`,
  VM-validated):
  - V = 2.1·10¹² block-rounds (729 data qubits per block, the listing's 353.8 µs round) and
    M = 1.6·10⁸ merge readouts;
  - L ≤ 0.01 needs ε ≤ 4.8·10⁻¹⁵ per block-round.
- **The whole program is not yet counted.**
  - The current staged listing (`sysc/papers/GE2021.synth.loose.sysprog`) runs past 24 GiB in v44
    without finishing (formalrv-11, who will run the counting fork once it completes).
  - On `paper_system.machine` it is refused at `QUBIT_CAPACITY` (32,455,809 data qubits > 22,325,184), a
    known space finding.
