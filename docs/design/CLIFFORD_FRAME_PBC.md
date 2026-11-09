# Pauli-based computation at `.qppm`: the Clifford-frame pass and frame-parameterized gadgets

Owner decision (2026-09-29): implement both the general pass and frame-parameterized gadgets. The target
is our CainXu time factor ×3.84, from Cliffords executed rather than absorbed.

## 1. What is executed today

- `progc` emits every Clifford gate as a **quarter**: a `|Y+⟩`-teleported π/4 Pauli rotation.

  ```
  prepare |Y+> -> anc[A]; measure P Z anc[A] -> m[R0]; measure X anc[A] -> m[R1];
  when m[R0]: frame P; when m[R1]: frame P; [frame P]
  ```

  A CX is three quarters, and the S fix-up of each T injection is a quarter inside `when m[..]`.
- **Why quarters remain:**
  - `frameC` (a Clifford frame update) exists in the AST, but the ground lowering deletes it and the
    `.qppm → .qec` passes refuse it (R1.15/16).
  - The optimizer rules `MPUSH` and `RESYN` absorb only locally.
- **In the CainXu kernel** (`te/kern_g.qppm`) there are 225 quarters, statically. At the `.qec` layer a
  lookup node takes 9 surgery cycles against 2 under Pauli-based computation (`waterfall.py` W1/W2).

## 2. The frame invariant

A pass keeps a Clifford frame `F` (a stabilizer tableau over the region's qubits) with the invariant

`original operations so far = F ∘ executed operations so far` (F is applied after).

| Original statement | Executed statement | New frame |
|---|---|---|
| quarter `R_P(±π/4)` | nothing | `R_P(±π/4) ∘ F` |
| `measure P -> r` | `measure F†PF -> r` (a sign `−` complements the record) | `F` |
| π/8 injection or `ppmRot` on axis `P` | the same gadget on axis `F†PF` | `F` |
| `frame P` (a Pauli) | `frame F†PF` | `F` |
| `when m[r]:` body | the body, each statement conjugated by the same `F` (a quarter inside stays executed, with axis `F†PF`) | `F` |

Each row holds because `O_P ∘ F = F ∘ O_{F†PF}` for every Pauli-defined operation `O`: a projector, a
Pauli rotation or a Pauli. A quarter conjugated by a Clifford is again a quarter.

**Materializing (flushing) `F`** emits a Clifford circuit for `F`. It is synthesized from the tableau
(greedy symplectic elimination into π/4 rotations), so it costs at most, and usually fewer, quarters
than were absorbed; `F = I` costs nothing. It happens only at boundaries the language cannot yet carry
a frame across (§3).

## 3. Boundaries

| Boundary | Pass only (stage 1) | With frame parameters (stage 2) |
|---|---|---|
| Gadget exit | flush | the gadget declares its exit frame `G`; the caller continues with `G ∘ F` |
| Call | flush | `call g(args) under F`; the callee runs with every axis conjugated (`F† e_g F`) |
| Loop | flush at entry and exit, unless the body's net frame is `I` (the frame closes per trip) | the frame is invariant under the body, or periodic with a period the loop declares |

**Frame-parameterized gadgets (stage 2 syntax).**

- A call may carry an explicit frame on its operand qubits:

  `call g(args) under frame { X q[a] -> Z q[a]; Z q[a] -> X q[a] X q[b]; ... }`

  The images of the operands' `X` and `Z` must be Paulis on the operands.
- Semantics: `g ∘ F = (G ∘ F) ∘ (F† e_g F)`, where `e_g` is `g`'s executed body and `G` its declared
  exit frame.
- The callee never reads caller state: the frame is an explicit argument, and its effect is the uniform
  conjugation of the callee's axes ([[gadget encapsulation]]).
- Compilation specializes per distinct frame, because `.qec` needs static Paulis. The lookup's per-node
  frame has a fixed shape, so there is one specialization per call site.

## 4. Cost guard

A conjugated operation may touch more qubits: `F†PF` can have higher weight, which means a bigger
surgery. The pass absorbs a quarter only if no statement it conjugates grows in the set of code blocks
it touches. The `.qppm` layout fixes the logical-to-block map. The conservative stage-1 test is that
no conjugated Pauli's weight grows. Otherwise it flushes first.

## 5. Proof

- **Per region.** `qopt/fragcheck.py`-style numeric translation validation on small instantiations,
  plus mutants.
- **Once, in Lean.** Conjugation of the PPM primitives by a Clifford unitary `U`, as channels:
  `meas_P ∘ conj_U = conj_U ∘ meas_{U†PU}`, and the same for the Pauli rotation and the frame. The
  frame invariant then follows by `chain_close`-style induction over the region. The lemma replaces
  the per-site numeric checks as the soundness argument.
- Distinct index expressions are taken as naming distinct qubits. That is a witness obligation,
  discharged from the program's `requires` as the fold rule does.

## 6. Plan and measurement

1. Stage 1 as a `qopt` rule `pbc` (opt-in), measured on the CainXu kernel: quarters removed, then
   `.qec` surgery cycles per lookup node and seconds per lookup-addition through the existing
   `te/sweep2.sh` path.
2. The Lean conjugation lemma.
3. Stage 2 syntax: grammar, the OCaml `qppm_parse`/`qppm_print`, the Lean reader, the spec transform
   under a frame, and specialization at `.qppm → .qec`. Measure again.
4. Port the rule into the OCaml compiler pass chain once validated (general pass; default output unchanged).

## 7. Frames are classical state and are charged (owner comment, 2026-09-29)

"They are not free and should take resource (classical data bandwidth and classical memory); they
should be accurately compiled all the way to `.sysprog`." Two kinds of frame follow from that.

**Compile-time frames** come from unconditional Cliffords. The compiler folds them: every later
Pauli operation is emitted already conjugated, and nothing is tracked at run time. Their cost is
the physical change, a conjugated measurement that may touch more blocks, and it appears in the
compiled `.qec`/`.sysprog` as usual. They need no syntax.

**Run-time frames** come from Cliffords conditioned on records: the S fix-ups of T injections, and
frames that cross calls. The controller must hold them, update them when records arrive, and resolve
a later measurement's basis before it starts. Today:
- `.sysprog` has `pauli_frame_update` and `parity` (latency `pauli_frame_update_ns`, record reads
  charged to `classical_data_bandwidth`);
- no machine capacity bounds classical memory;
- nothing represents a run-time Clifford frame.

### Proposed syntax, carried through every layer

`.qppm`:

```
cframe F over q[a], q[b], ...            -- a run-time Clifford frame register (classical memory)
F *= rot(pi/2^2) P when c[r]             -- a record-conditioned Clifford absorbed into F (an S fix-up)
measure P via F -> c[s]                  -- measure F^dag P F; the basis is resolved at run time
flush F                                  -- execute F's current value (record-guarded quarters); free it
```

`.qec`: a `cframe` block with its state size in bits, and `measure ... via F`. A frame whose
conditional generators commute (the S fix-ups do) lowers to the existing record-selected factors
(`L q[e]^c[k]`, addition A). Its state is then the records themselves plus a static structure.

`.sysprog`:
- `frame_alloc F bits=B` / `frame_free F`;
- `frame_update F <- c[..]` (reads the record bits, writes the state bits);
- `frame_resolve F -> basis` before each dependent measurement (reads the state bits).

The machine gets:
- a capacity `classical_memory: … bits`;
- latencies `frame_update_ns` and `frame_resolve_ns`, which may depend on the frame's support size.

The VM charges:
- live frame bits over time against `classical_memory`;
- the bits each update and resolve moves against `classical_data_bandwidth`;
- the resolve's latency before the dependent measurement, the same readiness rule as records
  (`LOOP_RECORD_NOT_READY`).

**Frame-parameterized calls (§3)** pass a run-time frame explicitly: `call g(args) under F`. The callee
declares the frame class it accepts and its exit frame, so its cost stays in its own summary.

**Cost of a state.** A frame of the commuting record-selected class on k axes costs its k selector
bits. A general tableau on n qubits costs 2n(2n) + 2n bits, and a resolve is O(n²) bit operations.
The pass keeps frames in the cheap class where possible and flushes otherwise.

## 8. Decisions (owner, 2026-09-29) and staged implementation

- **Syntax:** the full proposal of §7. `classical_memory` charges all classical state: live record bits,
  Pauli-frame bits and Clifford-frame bits.
- **Record bits live from their write to their last read.** That is exact where the VM knows the reads.
  Otherwise the conservative rule applies: live to the end of the enclosing frame.
- **The Pauli frame** is two bits per live qubit. It is charged from the VM's live-qubit sweep.
- **A Clifford frame's state** is a record band allocated by `frame_alloc` and freed by `frame_free`, so
  one record-memory account covers every kind of classical state.

Stages:
1. Tableau library with signs (checked against exact unitaries), and the compile-time folding pass
   (`qopt` rule `pbc`: absorb unconditional quarters, conjugate later Pauli operations, rebuild frames at
   boundaries by transvection synthesis). Per-region numeric translation validation. Measure quarters,
   surgery cycles and seconds per lookup-addition on the CainXu kernel.
2. VM (fork, then hand to formalrv-d5): the `classical_memory` capacity and the three charges above;
   `.sysprog` `frame_alloc/update/resolve/free` with latencies and bandwidth; resolve-before-use through
   the existing record-readiness rule. Differential against the base; hand-computed tests.
3. `.qec` `cframe`/`via` and the R2 lowering to the `.sysprog` frame operations. Commuting frames lower
   to record-selected factors.
4. `.qppm` syntax (OCaml parser, printer, AST), the R1 lowering, and the pass emitting run-time frames
   for conditional quarters; then frame-parameterized calls and exit frames.
5. Lean:
   - AST constructors appended at the end of the inductive (other proofs untouched);
   - denotation of `cframe` state;
   - the conjugation lemma `meas_P ∘ conj_U = conj_U ∘ meas_{U†PU}`;
   - reader support.

## 9. Stage 1 measured on the CainXu kernel (2026-09-29)

The compile-time pass (`qopt` rule `pbc`) removes 51 of the 120 unconditional quarters statically:

| Gadget | Quarters before → after |
|---|---|
| `qclaInitG` / `qclaPLevel` / `qclaGLevel` / `qclaCLevel` | 14→10, 28→20, 28→20, 28→20 |
| `unaryQROMSegCoh` (the lookup, 434.5 of 462.3 s) | 23→19 |
| `powerProduct` / `cxPhaseFixup` | 71→54, 6→4 |

It does not reduce the lookup's time:
- **The removed quarters are the Hadamards around Toffolis.** The `.qec` preparation already absorbs
  them: its Toffoli fusion (`FORMALRV_FUSE_TOFFOLI`) lowers `H·CCZ·H` as a CCZ coupled through `X_t`
  with no Hadamard. Its CX/CZ fusions run the remaining Cliffords as two surgeries each.
- **The pass breaks those fusions.** After folding, a Toffoli's target axis is `±Y_t`. The CCZ matcher
  (`rules1.ml match_ccz`) accepts only `Z` singletons, so 13 fused Toffolis fell back to seven π/8
  injections each. The end-to-end compile was stopped: it would have measured that regression, not
  the pass.
- **The lookup node's cost lies elsewhere.** A node executes 8 surgery cycles (baseline `kb/cx.qec`)
  against 2 in the PBC model (`waterfall.py` W2):

| Cycles | Operation | Removable by | Crosses |
|---|---|---|---|
| 1 | CCZ coupling layer | — (essential) | |
| 1 | twisted readout batch of the CCZ blocks | transversal readout + the CZ corrections kept as a record-conditioned frame (M4) | into both calls |
| 2 | `CX(ctrl → anc)` between the two recursive calls | an unconditional frame passed into the second call (M2) | a call; the frame class grows along the path |
| 1 | `measure X anc` (uncompute) | — (essential) | |
| 1 | `measure Z anc` + `frame X anc` (reset) | re-basing the next Toffoli on `|±⟩` (M3) | sibling calls |
| 2 | `when c: CZ(addr, ctrl)` (uncompute fix-up) | an exit frame, commuting class, conjugating the parent's `X` operations on `ctrl` and reducing to a Pauli at the parent's reset (M1) | the gadget exit |

**Consequences.**
- The ×3.84 is recovered only by run-time frames that cross calls: stages 2–4 (M1, M2, M4) plus M3.
- **M2 must be run-time.** The frame in the second call is a CX from the parity of an ancestor subset,
  so compile-time specialization would need 2^depth copies. It is a classical parameter instead, and each
  `measure … via F` is resolved at run time. The VM charges the declared `over` support.
- **Frame reduction by measurement** is a pass rule. After a measurement of `M` with outcome `c`, a frame
  factor that acts on `M`'s eigenstates as a Pauli is replaced by that Pauli (conditioned on `c`):
  - `CX(c → t)` after `measure X_t` becomes `Z_c^c`, which is the program's existing `when c: frame Z ctrl`;
  - `CZ(a, C)` after `measure Z_C` becomes `Z_a^m`.
- **Before any end-to-end measurement:** the R1 CCZ matcher must accept conjugated axes, i.e. a CCZ on
  single-qubit `X/Y/Z` axes with signs normalized by a Pauli frame on both sides. The Toffoli fusion is
  then the special case `X_t`, and the pass stops regressing it.

## 10. M1: declared exit frames (2026-09-29, scratch)

**Rule** (`rules_pbcx.py`, qopt rule `pbcx`; qopt is a scratch tool, not in the repository).
- A gadget that ends (possibly inside its trailing `if`/`else`) with `when c[r]:` holding only quarters on
  Z-type data axes loses that tail. The tail is a record-conditioned diagonal Clifford D^c, such as the CZ
  fix-up of a measured AND.
- The file declares the tail:

  ```
  exit unaryQROMSegCoh:
    if d != 0:
      when c[cb+2^(d)-2]:
        <the three CZ quarters>
  ```

  Meaning: the source gadget equals the emitted body followed by the exit block.
- Each call site instantiates the exit (parameters substituted, local ancilla and record slots renamed)
  and absorbs it into later statements:
  - A measurement of `P` anticommuting with D is measured as `D†PD`: `P` plus record-selected factors
    (`X q[A] Z q[a]^c[r]`), split on the exit's static guard.
  - A `Z` measurement on a qubit of D reduces D to a Pauli on the post-measurement state (D is diagonal),
    emitted as `when c[r]: when m[k]: frame Z q[a]`, and the generator is dropped.
  - A statement that touches D in any other way, any call or loop, or the end of the list flushes D: its
    instantiated exit is emitted right after the last statement D acted on.
- `.qec` preparation skips `exit` blocks, like `spec` blocks (parser, scratch fork).

**Validation** (`qopt/pbcx_check.py`).
- Each site is checked numerically, with `fragcheck` and the sparse simulator: the child's exit plus the
  statements it was absorbed into, against the emitted statements.
  - Every exit record is a random input.
  - Kept records are compared per assignment.
  - Static guards are taken as true; the other arm is the original text.
- CainXu kernel: 3 sites, 0 failures.
- Mutants caught: selected factor dropped (1 site), reduction dropped (1 site).

**R1 extensions it needed** (scratch fork; all behind `FORMALRV_RECURSIVE_OWN_EXPORTS=1` plus
`--select-record-writers`; with the flag off the fork prepares the baseline `kb/cx.qec` byte-identically,
and it also does so with the option alone).
1. **Own final exports of a recursive gadget.** A self-call exports the callee's own final `c` writes,
   ahead of the opaque export: the exports newer than its first import. They are found by one lowering
   pre-pass and must reproduce under the extended stub (a fixed-point check).
2. **Lenient pre-passes.** The zero-width probe and the export pre-pass resolve reads they cannot bind with
   placeholders, register no unresolved producers, and keep no code. The final lowering is strict.
3. **Branch facts.** Inside an arm of a parameter `if`, the arm's Iverson guard holds, so an export guarded
   by it is selectable.
4. **Exclusive arms share the record cursor.** A source record that both arms write at the same point
   lands in one band, and the two guarded exports merge into one.
5. **Separation obligations.** Two binder-free record indices that differ syntactically, but whose order
   the monus prover cannot establish, are kept as a printed obligation. Fused CX operands already get this
   treatment. The kernel has one: `cb+2^(d-1)-1+2^(d-1)-2` against `cb+2^d-2`, which differ by 1 wherever
   the read executes (d ≥ 2).

**Effect on the lookup node.** The node's own CZ fix-up (2 cycles) is no longer executed:
- A second child's fix-up is absorbed into the parent's `X` measurement (one `merge X Z^c`, the same
  cycle count) and reduced at the reset.
- A first child's fix-up is still executed, now in the parent, because the CX that follows touches it.

So about 512 of 1,023 fix-ups disappear, about 1 cycle per node on average.

Absorbing the first child's fix-up as well needs:
- the fused CX to accept a record-selected factor on its target side;
- a call-commutation interface (the second child touches the frame's qubit only through `Z`).

## 11. Run-time frames through the layers (design for M2–M4)

The remaining node cycles need frames whose content is known only at run time, or whose static shape
grows along the recursion path:
- **M2:** the CX between the calls makes the second child's control a parity of ancestors.
- **M4:** the CCZ corrections are conditioned on the magic readouts.

One lowering covers all of them, and it reuses the record-selected merges that M1 already compiles.

| Layer | Form | Meaning / cost |
|---|---|---|
| `.qppm` | `cframe F over q[e1], …` | a frame register; its state is a classical band |
| `.qppm` | `F *= rot(pi/2^2) P when c[r]` | compose a record-conditioned quarter into F |
| `.qppm` | `measure P via F -> c[s]` | measure F†PF |
| `.qec` | `frame F bits=B` / `frame_update F <- c[..]` | allocate the state band; update it from records |
| `.qec` | `frame_resolve F P -> c[sel]` then `merge P K1^c[sel1] K2^c[sel2] …` | selector bits for every factor F can add to P; the merge carries the worst-case factor list |
| `.sysprog` | `frame_alloc/update/resolve/free` (VM fork `v45mem`) | `frame_resolve` reads the state band and writes selector records; `frame_resolve_ns` before the dependent merge; bits moved against `classical_data_bandwidth`; live bits against `classical_memory` |

- **Worst-case support.** The static factor list `K_i` is the set of Paulis that F's declared class can
  multiply into P, computed from the `over` set and the class:
  - a CX-parity frame over the path ancillas contributes `Z q[anc_k]` for each ancestor;
  - a diagonal conditional frame contributes the `Z` partners of anticommuting generators.

  Surgery is charged on that support: the selectors only switch factors off.
- **State size.**
  - A CX-parity frame on a path of depth `w` holds `w` bits per controlled qubit.
  - A general tableau holds `2n(2n)+2n` bits.
  - The commuting conditional class holds its records only (M1: no band at all).
- **Calls.** `call g(args) under F` passes the band by reference: the callee resolves and updates it, and
  its summary charges its own frame operations. The exit frame is F's content at return.

### 10a. First measurement and the recursion bound (2026-09-29)

- **The number.** With the g33_b recipe and `qecsys_cx33`, M1 gave 496.8 s per lookup-addition against
  462.3 s: lookup 468.9 against 434.5 s.
- **The listing is exact.** Evaluated per depth with `breakdown.py`'s own evaluator, the leaf span is
  unchanged: T(0) = 0.1282 s in both. The node branch's duration is exact in the listing:
  - baseline: 2T + 296.27 ms;
  - M1: 2T + 102.83·[d≥2] + 33.29·[d<2] + 193.93 ms, i.e. 296.76 ms at d ≥ 2 and 227.2 ms at d = 1.
- **R2's closed form is not.** `solve_bounded_self_spans` replaces a residual depth guard by its upper
  bound. Both `[d≥2]` and `[d<2]` become 1, so every level is charged 330.1 ms. That is a sound bound,
  but not the schedule.
- **Exact value.** From the listing's own recurrence, the lookup is 434.46 + 511·0.49 ms −
  512·69.07 ms ≈ 399.4 s, i.e. ≈ 427 s per lookup-addition (−7.6%).
- **R2 extension** (scratch fork, `FORMALRV_RECURSION_PEEL1=1`). The solver peels depth 1:
  S(0) = B, S(1) = A1 + K1·B, S(d) = A2 + K2·S(d−1) for d ≥ 2. A2 and K2 come from the body simplified
  under d ≥ 2 (`positive_depth_at 2`). Any residual depth dependence falls back to the bound.
- **Like-for-like runs.** Baseline, M1 and Stage 1 are recompiled with this one binary
  (`qecsys_pbc1.exe`: the fork at 13:39, big stack) as `te/sw/pk_{base,m1,s1}`.

## 12. Stage 2 done: VM classical memory and frame instructions (fork `vm_bigint/v45mem`, 2026-09-29)

- **Validation.**
  - Corpus differential: 645/645 reports identical to the base apart from the two new fields, refusals
    included. CPU time 117.9 → 119.5 s.
  - Hand-computed tests: 10/10 (README), covering record liveness in straight-line code, across a call
    and across a loop, Pauli-frame bits, frame operations across a call, a resolve-before-use refusal
    `RECORD_NOT_READY`, and the capacity refusal `CLASSICAL_MEMORY_NOT_ADMITTED`.
- **Machine.** Optional `classical_memory`, `frame_update_ns` and `frame_resolve_ns`. A frame instruction
  without its latency field is refused.
- **`.sysprog`** uses the band form: the frame's state is a record band. This replaces the named form
  sketched in §7.
  - `frame_update` reads its records and the band, and writes the band.
  - `frame_resolve` reads the band and writes selector records.
  - Both are rewritten into the record form, so the existing readiness and `classical_data_bandwidth`
    rules charge them.
  - `frame_alloc` and `frame_free` take no time and move no bits.
- **Report.** `classical_memory_peak_bits`, split into records, Pauli frame (2 bits per peak qubit) and
  Clifford frames.
- **Record liveness.**
  - Exact within a frame: a record lives from the end of its write to the end of its last read.
  - Conservative across calls and loops: a callee's final values live to its end; guarded or optional
    writes never end an older value.
- **Open for the owner.**
  1. **Records never read in-program are charged to program end, as outputs.** Example: `readout_rsa2048`
     reports 1.42e12 bits, its whole register, and 133/472 reports sit at the register cap. The
     alternative is that never-read records die at their write unless they are declared host outputs.
  2. Alloc and free cost nothing, and latencies do not grow with frame size.

## 13. M2: range-parity controls (owner decision "Range product", 2026-09-29)

**Syntax.** `Z q[e .. f]` is the product of `Z q[j]` for e ≤ j ≤ f.
- `.qppm` factor field `upto`, parsed from a top-level `..` inside `q[...]` / `data[...]`
  (scratch fork).
- `qppm_sim` expands it, so the numeric checks see it.

**Rule** (`qopt/rules_pbcm2.py`, rule `pbcm2`).
- **Pattern.** A self-recursive gadget calls itself twice with the same control A, separated by exactly
  CX(ctrl → A). This is checked with the tableau: all images of sign +, no Pauli remainder. After the
  calls come `measure X q[A] -> c[R]` and `when c[R]: frame Z q[ctrl]`, and the control is used only
  through Z anywhere.
- **Why it is exact.** The CX is a frame with F†Z_A F = Z_ctrl Z_A, so the second child runs on the
  parity. After the X measurement F acts as Z_ctrl^c, which cancels the existing frame.
- **The range.** The ancillas of a chain are consecutive (A = ancilla base + depth − 1), so every node's
  control is `Z q[ctrl .. ctrl+r]`. The new parameter r is 0 for the first child and r+1 for the second.
- **Root.** The root's control is arbitrary, so the root is peeled: `<G>Top` keeps the original body and
  calls G with r = 0.
- **Validation** (`te/check_m2_lookup.py`, the ideal-lookup checker: control and address in random
  superposition, random tables, random outcomes).
  - Audited gadget: 24/24. M2 (`unaryQROMSegCohTop`): 24/24.
  - Mutants caught: second child keeps r (2/12 pass), range collapsed (2/12 pass).

**R1** (`pbc/tree`, `patch_range.py` + `patch_range2.py`; the baseline stays byte-identical).
- `lower_pf` turns a range into a `Qec_ast.fan` family.
- A surgery including one is a `FanMeasure` (the fan-out's product primitive); a frame on one is a loop
  of frames.
- Wired into the fused CCZ, fused CX/CZ, the fan-out, plain measurements and frames. Matchers compare
  ranges.
- `of_factor` refuses a range anywhere else.
- **Resources.** A range family is sized as two parent blocks. It is consecutive logicals, so it spans at
  most 2 blocks when its length ≤ k. That keeps the per-level resource recurrence stationary. The length
  bound is a printed obligation per range (`r + 1 ≤ 1480`; here r ≤ 9).

**Effect** (static): the lookup node loses the CX between the calls, i.e. 2 surgeries in each of 1,022
non-root nodes. The leaf and the node's other operations run on range fan measurements. Timing:
`te/sw/pk3_m2`.

### 10b. M1 measured (2026-09-29)

- **Result.** With the peeled recursion solver (`qecsys_pbc2`, `FORMALRV_RECURSION_PEEL1=1`), M1 compiles
  to **427.2 s per lookup-addition against 462.3 s (−7.6%)**; the lookup goes from 434.5 to 399.3 s.
  This matches the 399.35 s derived from the listing's own recurrence.
- **Solver fix.** The peel needed the `affine_envelope` fallback that the unpeeled solver uses, because
  schedule endpoints are maxima.
- **Record.** `te/sw/pk3_m1`; the baseline on the same binary is `te/sw/pk4_base`.

### 13a. R2 for range families (scratch fork, 2026-09-29)

Recursion needs a stationary per-level cost, and three places made the node's cost depend on the chain
length r:
1. **The fan measurement's cat tree** (`FAN_PRODUCT`): its depth grows with the blocks the range spans,
   `(ctrl+r)/k − ctrl/k + 1`. For a range family it is timed and allocated for 2 blocks (`k_time`). The
   operations keep the actual span, and the 2-block bound is exactly R1's printed obligation r+1 ≤ k.
2. **The frame loops over a range:** r+1 Pauli-frame updates at 1 µs each. A range's frame is one
   bit-vector update, so R1 names range binders `rv_range<n>__par`, and R2's existing parallel-loop rule
   charges one update.
3. **The recursion solver's depth-1 peel** (§10a), for the `[d−1 ≠ 0]` guards.

The first two are upper bounds under the obligation, so they stay sound. The third is exact.

### 13b. First M2 measurement, and fan measurements' rounds (2026-09-29)

**Numbers.** `te/sw/pk7_m2`: 568.8 s per lookup-addition, against 462.3 s. Evaluated per depth:

| | Baseline | M2 |
|---|---|---|
| Leaf span | 128 ms | 209 ms |
| Level cost per node | 296.3 ms | 319.5 ms |

So each range product costs ~45–80 ms more than the plain 2-factor merge it replaces, although the CX
(69 ms) is gone.

**Cause: R2's `FanMeasure` lowering, shared by every fan-out.**
- It runs the surgery's rounds and then the parents' extraction rounds, one after the other.
- Ordinary merges instead run each block's own round inside every surgery round (`FORMALRV_MERGE_IDLE`,
  merged rounds). A fan measurement therefore takes about two surgeries' time.
- The baseline's leaf fan-out pays the same.

**Fix, general** (`FORMALRV_FAN_MERGED_ROUND=1`, scratch fork R2). A fan measurement uses the same
`all_block_cells` merged rounds: every block's round runs inside every joint-check round, and the
per-block decodes replace the parents' separate extraction and decode. The declared workspace is still
bound. The baseline and M2 are both recompiled with it (`te/sw/pk8_{base,m2}`), because it also shortens
the baseline's leaf.

### 13c. Measured with merged fan rounds (2026-09-29, binary `qecsys_pbc7`, `FORMALRV_FAN_MERGED_ROUND=1`)

| Kernel | Per lookup-addition | Lookup | Leaf | Node |
|---|---|---|---|---|
| Baseline, fan rounds merged (`sw/pk8_base`) | **400.5 s** (−13.4% vs 462.3) | 372.7 s | 67.9 ms | 296.4 ms |
| M2 + fan rounds merged (`sw/pk8_m2`) | 402.0 s | 374.2 s | 88.9 ms | 276.0 ms |

- **Fan rounds.** Merged rounds for fan measurements are a general R2 improvement on our side: the
  baseline's leaf fan-out goes from 128 to 68 ms.
- **M2 nets zero under the current cost model.** It removes the CX (−69 ms per node), but each range fan
  measurement costs ~22 ms more than the plain 2-factor merge it replaces.
  - `FAN_PRODUCT` charges the product as a cat over every data qubit of the spanned blocks (2 × 5,278).
  - The product's true support is at most (r+1) logical supports, r ≤ 9.
  - Leaves: +21 ms × 1,024. Nodes: −20.4 ms × 1,023.
- **Whether M2 pays off depends on a finer, still sound model** of a product of ≤ 10 logicals inside one
  LP24 block. A cat over the members' logical supports would have ~3 fewer tree layers per round: about
  +3 ms per product instead of +22 ms. It must cover each data qubit once, so it needs the union of
  supports of symbolic member logicals, bounded by (r+1)·max|logical support| with a collision-free
  layout.

### 13d. The leaf's extra maintenance loop (2026-09-29)

- **Symptom.** M2's leaf carries `rv_maint_round < 24 every 1010000` (≈24 ms) before its range fan
  measurement; the baseline's leaf has no such loop. This is the fan-out port block's |+⟩ preparation
  rounds.
- **Cause.** `FORMALRV_PLUS_FOLD_ROUNDS` folds those rounds into the next merge's merged rounds, but
  `plus_fold_applies` recognized only a `MergeOp` as the next use.
- **Fix** (general). Under `FORMALRV_FAN_MERGED_ROUND`, a `FanMeasure` naming the block among its fixed
  factors also qualifies: its merged rounds measure every live block's checks, as a merge's do.
- **Remeasure.** Binary `qecsys_pbc8`; runs `sw/pk9_{base,m2}`.

## 14. Results so far (2026-09-29 evening; per lookup-addition, compiler clock, H4 granted as in the ledger)

| Kernel | Seconds | vs 462.3 s | Run |
|---|---|---|---|
| Baseline (g33_b recipe) | 462.3 | — | `sw/pk5_base` |
| M1 exit frames | 427.2 | −7.6% | `sw/pk3_m1` |
| R2 fan merged rounds (general fix) | 400.5 | −13.4% | `sw/pk8_base`, `sw/pk9_base` |
| … + M2 range-parity controls (+ fan \|+⟩ round folding) | 376.2 | −18.6% | `sw/pk9_m2` |
| … + M1 | **365.4** | **−21.0%** | `sw/pk8_m1` |

- **Stage 1** (compile-time folding) is neutral: 462.4 s. It is kept, since it no longer breaks fusions.
- **VM check** (fork `v45mem`, count-only): runtime bounds equal the compiler clock (462.25 s and
  427.16 s). Clifford-frame state is 0 (M1 and M2 are static). The Pauli frame is 2.45e8 bits. The
  record peak is register-capped at ≈7.5e11 bits in both, so liveness falls back on this recursive
  kernel. That figure is a loose bound and is still to be tightened.
- **M1 and M2 are not yet combined.** Under M2, the first child's fix-up meets the second child's call,
  and the second child's frame on the range only partly reduces at the parent's reset. The combination
  needs a call-commutation interface: the approved `call … under frame { … }` images, plus a callee
  footprint check. Expected ≈ −35 s more, to ≈ 341 s.
- **Still open:** M3 (the reset, 1 cycle per node) and M4 (the readout batch, 1 cycle per node) need
  frames that cross calls with record parameters. The node is at ≈5–6 of the model's 2 cycles.

- Lean (§8 stage 5): `FormalRV/Descent/Passes/FrameConjugation.lean` built clean in the shared cache
  (03's combined build, 2026-09-29 17:58), 0 warnings.

## 15. M1 on top of M2: frames that cross a call (2026-09-29)

**Pass** (`qopt/rules_pbcx.py`, run on the M2 kernel).
- **Range keys.** `q[e .. f]` is the key `range(e,f)`; a length-0 range (r = 0) collapses to its qubit.
  Two point keys are distinct qubits (the §5 convention). A point and a range, or two ranges, overlap
  unless a constant difference separates them.
- **Crossing a call.** A live diagonal frame may pass over a call when every qubit the callee, or anything
  it calls, touches with X or Y is provably another qubit:
  - A self-recursive callee's depth parameter runs over d, d−1, …, so its factor is checked with depth −
    K for all K ≥ 0. Every other parameter named in the factor must be passed unchanged by its
    self-calls.
  - A difference between distinct register bases (e.g. `addrBase + d − 2` against `ancBase + …`) is kept
    as a named region obligation.
  - A crossing that needs more than 4 obligations is refused; the frame is flushed instead.
- **Exits met on the way** join the live frame. A range-valued one, i.e. the second child's fix-up on
  its parity range, is executed right after its call. It doesn't reduce at the parent's reset:
  CZ(a, Z_A ⊗ Z_rest) leaves CZ(a, Z_rest).
- **Effect in every internal node.** The first child's fix-up crosses the second child's call and is
  absorbed at the ancilla's X measurement (`X q[A] Z q[a]^c1`), then reduced after the reset. The node
  executes only the second child's fix-up. Crossings: 1. Region obligations: 3, all register
  disjointness of address bits, the ancilla chain and the target positions, which hold by the layout.

**Check** (`te/check_m12_lookup.py`, the ideal-lookup checker).
- The root's declared exit is executed after the call, as its real caller does.
- Result: 24/24.
- Mutants caught: second child keeps r (2/12), range collapsed (2/12), M1 selected factor dropped
  (8/12), M1 reduction dropped (10/12). The survivors are the small-depth trials where M1 does not apply.

**R1: recursive record floors** (`FORMALRV_RECURSIVE_OWN_EXPORTS`).
- The parent reads the first child's record after the second child's call, and a self-call's `c`
  writes were opaque.
- **Floor.** A formal p such that every `c` write of the body, and every self-call's argument for p, is
  ≥ p (a write under the positive-rank branch is checked with rank := rank + 1). By induction the whole
  call writes `c` only at indices ≥ p. For `unaryQROMSegCoh`, p = cb.
- **Floored export.** The self-call's opaque `c` export becomes one that may alias only indices ≥ the
  instantiated floor. A read below it is proved separated, or kept as a printed obligation.
- **Obligations.** `cb + 2^(d−1) − 2 < cb + 2^(d−1) − 1`, plus three record-index distinctness
  conditions. All hold wherever the read executes (d ≥ 2): numerically, no violation for d < 16,
  cb < 40.
- **Timing:** `te/sw/pk10_m12`.

### 15a. Compile time of the combined kernel (2026-09-29)

- **Step times.** R2 lowering of the top gadgets is much slower with the range and depth-guard span
  expressions:

  | Kernel | `cxLaAt` lowering (CPU) |
  |---|---|
  | Baseline | 2.6 s |
  | M1 | 8 s |
  | M2 | 236 s |
  | M1+M2 | 2,862 s |

- **First run (`pk10_m12`) timed out** at the 2-hour limit, in the program-level lowering that follows.
- **Cause (probable).** The exact clock maxima (`FORMALRV_EXACT_CLOCK_MAX`) compare large symbolic spans
  that carry Iverson guards.
- **Partial fix.** The peeled closed form is now S(d) = [d=0]·B + [d≥1]·(K^(d−1)·S(1) +
  A₂·(K^(d−1) − 1)/(K − 1)). The d ≥ 2 form already gives S(1) at d = 1, so one guard fewer; values are
  unchanged. This brings `cxLaAt` to 1,629 s (`qecsys_pbc9`).
- **Timing run:** `pk12_m12`, 6-hour limit.

### 15b. M1 + M2 measured (2026-09-29, `sw/pk12_m12`, `qecsys_pbc9`)

**325.5 s per lookup-addition** (lookup 297.6 s):

| Reference | Seconds | Change |
|---|---|---|
| Merged-fan-round baseline | 400.5 | −18.7% |
| Original baseline | 462.3 | −29.6% |
| M2 alone | 376.2 | −50.7 s |
| M1 alone | 365.4 | −39.9 s |

- **Our ×3.84.** The PBC model's lookup-addition is ≈ 120 s, so ≈ 342 s were ours to recover. ≈ 137 s
  (40%) are recovered.
- **Left in a node:** the Toffoli coupling and its readout batch, the ancilla's X measurement, the
  reset, and (every other node) the second child's fix-up.

### 12a. Classical memory on the CainXu kernel (VM fork `v45mem`, patches 4–8, 2026-09-29)

**Figures.** The record-liveness bound was register-capped (≈7.5e11 bits) because of four VM rules:
- one-trip loops held every trip's records;
- parallel trips' maintenance bands never read by other trips were still held;
- never-written cells were charged as initial values;
- reads through independent base symbols kept whole loop hulls live.

After the fixes (corpus 645/645 identical apart from memory fields; 14/14 hand tests):

| Listing | Peak | Records | Pauli frame |
|---|---|---|---|
| Baseline | **2.92e9 bits (≈365 MB)** | 2.68e9 | 2.45e8 (2 bits × 122.5 M qubits) |
| M1 | same | same | same |

- **Where the peak is.** `cxPhaseFixup` (unlookup): 2,048 parallel trips each hold a 1.19e6-bit
  maintenance band until one batch decode.
- **The frame records' cost** is invisible at this peak. Inside the lookup, M1's peak is 2,008 bits
  *below* the baseline's (1.8917e8), because the syndrome bands dominate.
- **Rule choice for the owner.** A read of a never-written `c`/syndrome cell is not charged; it is
  reported as `records_read_unwritten`.

## 16. Where a lookup node's time goes, and what M3 and M4 need (2026-09-29, late)

**Owner decisions (2026-09-29).**
- The VM rule in §12a is accepted: a read of a never-written cell is not charged.
- Both remaining mechanisms are to be done:
  - M3: the AND ancilla's reset;
  - M4: the Toffoli's twisted readout batch.

### 16a. Measured per-node costs (`sw/pk12_m12`, compiler clock)

**Spans by depth.** Taken from the `.sysprog` at the witness (W = 2048, w = 10); the span of a node at depth
d includes its subtree.

| d | 0 | 1 | 2 | 3 | 4 | 9 | Top |
|---|---|---|---|---|---|---|---|
| span | 63.6 ms | 321.9 ms | 903.6 ms | 2.067 s | 4.394 s | 148.66 s | 297.62 s |

**A node's own time.** This is S(d) − 2·S(d−1): 194.6 ms at d = 1 and 259.9 ms at every d ≥ 2.

**Shares of the lookup.**

| Part | Time | Share |
|---|---|---|
| 1,024 leaves | 65.2 s | 22 % |
| 512 depth-1 nodes | 99.6 s | 33 % |
| 511 deeper nodes and the peeled root | 132.8 s | 45 % |

**Timeline of one depth-3 node** (ms from its start):

| Interval | Step |
|---|---|
| 0 – 64.2 | Toffoli coupling group: fan to the control range ‖ address merge ‖ target merge. The fan takes 64.2 ms, the two plain merges 27.9 ms each. |
| 64.6 – 88.9 | Idle maintenance of the 13 data blocks no member touched, scheduled **after** the group. |
| 89.9 – 126.6 | Twisted readout batch: 24 bridged rounds of ≈ 1.5 ms. |
| 128.0 | First child call. |
| tail | At d ≥ 2 the second child's exit fix-up (≈ 65 ms), then the X measurement and the reset (≈ 67 ms). |

### 16b. Two scheduling defects in our R2, separate from M3/M4 (fork `pbc/tree`, binary `qecsys_pbc10`)

Neither defect is a property of the paper's algorithm or of the code.

- **F1: idle maintenance runs after a concurrent group.**
  - A group (`rv_pgroup`) collects its members' parents and maintains every other block once the group
    has ended. Every Toffoli coupling group therefore pays ≈ 24 ms more.
  - `FORMALRV_GROUP_IDLE_CONCURRENT=1` runs that maintenance from the group's origin, alongside the
    members.
  - It also charges ⌈group span / round span⌉ rounds (never fewer than the members' count), so idle
    blocks are covered for the whole group. That is more rounds than before, not fewer.
- **F2: a fan inside a group falls back to a sequential schedule.**
  - The merged-round path (`all_block_cells`) is refused inside a group, so the fan runs its 24
    cat-mediated joint checks (≈ 1.58 ms each) first and its parents' 24 rounds afterwards.
  - `FORMALRV_FAN_PARENT_CELLS=1` runs the parents' round inside every joint-check round, as
    `extraction_cells` already does for a plain merge's parents. Record and workspace layout are
    unchanged.

**Expected effect:** ≈ 24 ms (F1) + ≈ 24 ms (F2) per internal node. First measurement: `sw/pk13_m12f`.

### 16c. M4: untwisted readouts, with the corrections as data frames

Couple ctrl, addr and target to the CCZ state's A0, A1 and A2 with outcomes m0, m1 and m2, and read the
A's destructively in X (outcomes s). Expanding (c⊕m0)(a⊕m1)(t⊕m2) over GF(2) gives the data state:

CCZ · CZ(a,t)^{m0} · CZ(c,t)^{m1} · CZ(c,a)^{m2} · Z_t^{m0m1} Z_a^{m0m2} Z_c^{m1m2} · Z_c^{s0} Z_a^{s1} Z_t^{s2}

This is exactly the twisted batch's content, which applies the three CZs on the A's before reading them. The
target is coupled in X (X_anc), so on data the three corrections are CX(addr→anc)^{m0},
CX(ctrl→anc)^{m1} and CZ(ctrl,addr)^{m2}. They commute with one another.

**CZ(ctrl,addr)^{m2}.**
- The children touch ctrl only as Z and never touch addr, so it crosses them (M1).
- It joins the node's own exit fix-up as CZ(ctrl,addr)^{c ⊕ m2}, a record-parity condition (`parityC`).

**CX(ctrl→anc)^{m1}.**
- CX(ctrl→anc) · Toffoli = X_addr · Toffoli · X_addr, so on data anc = ctrl ∧ (addr ⊕ m1). The node
  realises this by **swapping which child it calls first**: `when m1:` over the two call orders, whose
  `base` arguments are exchanged.
- Record cursors, M2 ranges and exits are identical in both arms.
- After the X measurement (outcome m), the remaining frame reduces to the Pauli `when m1: when m: Z ctrl`.

**CX(addr→anc)^{m0} is the hard one.**
- On data, anc = addr ∧ (ctrl ⊕ m0), which activates in the ctrl = 0 subspace. Unlike addr, the node does
  not iterate over both values of ctrl, so reordering calls cannot fix it.
- Its frame adds a record-selected factor Z_addr^{m0} to each child's control.
- Along M2's second-child chains these factors accumulate: a control range [a_d .. a_{d+r}] carries one
  factor Z x_{d+i}^{m0 of the ancestor at level d+i} per member.
- Those records belong to different ancestors. Under the current post-order layout their indices are
  cb − (2^{d+i} − 2^d) + i, which is not affine in i.
- **Needed:**
  - a product syntax whose members are record-selected at an index expression of the member position (or
    mutable per-level frame registers);
  - a `.qppm` |CCZ⟩ primitive, so that the couplings' records exist at the `.qppm` layer, where the frame
    machinery is (today R1 forms the CCZ protocol from the 7-T pattern).
  - Both are new syntax.

### 16d. M3: the reset

- **Why the reset is expensive.** A reset of a data qubit packed into an LP24 block is a single-logical
  Z measurement, i.e. a 24-round surgery (≈ 30 ms). No rewrite that keeps the qubit packed makes it
  cheaper. The two ways out:
- **(a) Patch-hosted chain.**
  - The chain q[ancBase .. ancBase+w) lives one logical per block, as the logical-ancilla family does.
  - A Z measurement followed by a reset then lowers to a destructive transversal readout, a transversal
    |0⟩ and the Pauli X^m. That is ≈ 1.4 ms and folds into the next merge's rounds.
  - M2's ranges keep their contiguous indices, but a range product then spans r + 1 blocks, which is a
    bigger cat.
  - Space: w extra blocks, ≈ 10 × 5,278 physical qubits.
  - **Needed:** a hosting declaration in the gadget header (new syntax), checked at call sites. The node's
    `requires` already give ancBase + d ≤ ctrlIdx. Only the peeled root has a control outside the chain.
- **(b) Alternating frames, no space.**
  - First-called children use their ancilla in frame I and second-called children in frame H. The
    X-measured state left by one use is then exactly the start state of the next, and the chain ends at
    |0⟩ by itself.
  - The twisted X measurement (M1) leaves CZ(a_d, x_{d−1})^{c}, which puts a record-selected factor on
    the next user's children's controls. That is the same new syntax as M4.

### 16e. Owner decisions (2026-09-29, late)

- **M4: approved.**
  - `prepare |CCZ> -> anc[i .. i+2]`.
  - A classical frame register `f[...]`: written from records, charged as classical memory. Range factors
    select their members from it: `Z q[a .. a+r]^f[b .. b+r]`, where member k is present iff f[b+k] = 1.
- **M3: patch-hosted chain.**
  - A second qubit register `p[...]`, one logical per LP24 block. A general pass moves the AND chain into
    it.
  - Resets on `p` lower to a transversal readout plus a fresh |0⟩.
  - The extra blocks are charged.

### 16f. M4 and M3 at the `.qppm` layer (2026-09-29 late, scratch)

**Passes** (scratch qopt rules):
- `rules_pbcm4.py`, applied after M1 (`kern_m12` → `kern_m124`);
- `rules_pbcm3.py`, applied after it (→ `kern_m1234`).

M1's work is untouched: its twist, reductions, ranged exit and declared exits all refer to children by call
position, so wrapping the two calls in swap arms keeps them valid.

**M4 as emitted.**
- `prepare |CCZ> -> anc[0]` and the three couplings, `measure P Z anc[0]`, `measure Z q[x] Z anc[1]` and
  `measure X q[a] Z anc[2]`, then `measure X anc[i]` destructively.
- The Pauli corrections: s0 → Z_P, s1 → Z_x, s2 and m0·m1 → X_a, m2 → Z_a.
  - m2 needs only this Pauli: CZ(P,x)^{m2} Z_x^{m0 m2} Z_P^{m1 m2} equals Z_a^{m2} on the state the
    protocol leaves (checked in `sim_m4.py`, variant `za`).
- `f[d-1] := m[0]` and `f[fw+d-1] := m[1] ⊕ 1`.
- The two calls: in swapped order under `when m[1]:`, in the original order under `when f[fw+d-1]:`.
- After the X measurement c: `when m[1]: when c: frame P` and `when m[0]: when c: frame Z q[x]`.
- The address pairs: `for 0 <= k < r+1: f[2·fw+(d-1)·fw+d+k] := f[…] ⊕ (c ∧ f[d+k])`.
- The root applies each pair once as `when f[2·d+i·d+j]:` CZ quarters, then clears it.
- Every use of the node's control, the leaf included, is
  `Z q[ctrlIdx .. ctrlIdx+r] Z q[addrBase+d .. addrBase+d+r]^f[d .. d+r]`.

**M3 as emitted.**
- Every chain index moves to `p`: `p[d-1]` is the node's AND ancilla, `p[d .. d+r]` its control,
  `p[d-1 .. d+r]` the second child's range.
- The pass checks that every call passes ctrl = ancBase + the callee's depth.
- The root's control wire, the addresses and the targets stay in `q`.

**Check** (`te/check_m1234_lookup.py`, statevector, root plus declared exit, `p` required to end in |0⟩):
- 24/24 runs equal the ideal lookup.
- All 9 mutants fail, each matching 0–11 of 12 runs:
  - M4: address range dropped, pairs not accumulated, m2 Pauli dropped, swap guard wrong, root flush
    dropped;
  - M1: selected factor dropped, reduction dropped;
  - M3: reset dropped, coupling left in `q`.
- The simulator (`pbc/qppm_sim.py`, `te/sparse_sim.py`) now interprets `f[e] := …`, `when f[e]:`, `^f[…]`
  selectors, `|CCZ>` in sparse form and register `p`.

**Next.** Lower both to `.qec` and `.sysprog` (R1/R2 fork `pbc/tree`), then time them:
- `f` → a frame band that calls and loops do not relocate (the VM's `frame_alloc`/`frame_update` band form
  already exists in `v45mem`);
- `p` → a persistent single-logical block family.

### 16g. F1 + F2 measured (2026-09-29 late, `sw/pk13_m12f`, `qecsys_pbc10`, flags on top of the pk12 recipe)

| | lookup | unlookup | adder | kernel |
|---|---|---|---|---|
| M1+M2 (`pk12_m12`) | 297.6 s | 14.99 s | 12.52 s | 325.5 s |
| + F1 + F2 (`pk13_m12f`) | **239.1 s** | 13.75 s | 10.46 s | **263.6 s** |

- **Effect:** −19 %. The adder and unlookup also gain, because their Toffoli groups used the same
  after-the-group idle maintenance.
- **Against the original.** The original 462.3 s is now down 43 %. If the ×3.84 target is taken as
  462.3/3.84 ≈ 120 s, 58 % of that gap is recovered.
- **Soundness of the counts.** F1 charges more idle rounds than before: every untouched block is
  maintained for the whole group. F2 keeps the declared record and workspace layout.
- **VM replay.** v45mem, bounds-only, location count-only (`pbc/vm/pk13_m12f.json`):
  - runtime bound 263,618,684,608 ns, which equals the compiler's clock;
  - peak 130.1 M physical qubits, against 122.5 M before. F1 runs idle maintenance alongside the group,
    so more qubits are busy at once. That is the honest charge;
  - classical-memory peak unchanged at 2.92e9 bits.

### 16h. M4 lowered through R1 and R2 (2026-09-30, fork `pbc/tree`, patches `patch_frame1..6.py`)

- **Frame register.**
  - `.qppm` side: `f[e] := …`, `when f[e]:`, the `^f[…]` selectors, and a program header field
    `f: S`.
  - `.qec` side: register `f` (CFrame, never relocated) and `frameset f[k,k+1) <- (c[..] & f[..]) ^ … ^ 1`.
  - R1 starts the program's records at S, so the cells are c[0, S).
  - In the system layer the cells are absolute `c` cells. The program runs `frame_alloc F c[0:S-1]` at
    its start and `frame_free` at its end. A FrameSet becomes a `frame_update` (record form, timed as a
    Pauli-frame hold). Guards, selected factors, frames and fans read the cells.
  - The M4 pass derives S = 2·fw + fw² from the root depth's argument along the call chain:
    `2·(wExp+wMul) + (wExp+wMul)²`, i.e. 120 cells at w = 10.
- **Two-family fans** (`FORMALRV_FAN_TWO_FAMILIES`).
  - The node's control is the chain range times the selected address range.
  - `.qec` prints it as a second `* PROD …` clause.
  - Under FAN_PRODUCT the cat covers both families' blocks in parallel, on separate helpers.
  - The parents of a range family are its blocks (at most two, as R1 declares them). They were members
    before, which overran R1's declared layout.
- **Swap arms** (`FORMALRV_EXCLUSIVE_RECORD_ARMS`).
  - R1 lowers `f[k] := s ⊕ 1; when s: X; when f[k]: Y` as twin arms. They share the record cursor, their
    twin exports merge, and the recursion contract counts max(X, Y) children.
  - R2 recognises the pair from the preceding `frameset` and schedules both from one origin.
- **The CCZ-state protocol** (`FORMALRV_CCZ_STATE_GROUPS`): the three couplings form one concurrent
  group and the three destructive port readouts another, as in the fused Toffoli.
- **Reading outcomes after the calls.** R1 refuses to read an `m` record after recursive calls, so the
  pass reads m0 from f[d-1] and m1 from f[fw+d-1] ⊕ 1. Only nodes of the same depth rewrite those cells.
- **Check.** `kern_m124` still matches the ideal lookup 24/24, and all 7 mutants fail. R1 prepares it
  (`pbc/km124/cx.qec`).

### 16i. M4 measured, and two fork defects it exposed (2026-09-30)

**The first M4 compile read 3,758 d (`sw/pk14_m124`).** That was two defects in our fork, not M4:
- **R2 never scheduled the swap arms from one origin.** `qec_sys` reads the printed `.qec` back, and the
  reader nests sequences to the left, so the arms arrive as `Seq (Seq (prefix, Guard [s] X), Guard [f[k]] Y)`.
  The §16h case matched only the right-nested form R1 builds in memory, and every node ran its four calls in
  sequence (4^d instead of 2^d). `patch_frame7.py` takes either nesting. Exclusivity is now read from the
  prefix's own last `frameset` of the cell, not from a global table that another gadget may have filled.
  Unchecked: that no call between that write and the second guard rewrites the cell (the pass writes
  f[fw+d-1] only at depth d, and callees write lower cells).
- **The leaf's target writes were no longer one fan-out.** R1's fan-out fusion took only a one-factor
  control. After M4 the leaf's control is a product, `Z q[ctrl .. ctrl+r] Z q[addrBase+d .. addrBase+d+r]^f[d .. d+r]`,
  so each of the 2048 targets became its own fan: 309.6 s per leaf (`sw/pk15_m124`, after the first fix).
  `patch_patch3.py` fuses a product control Z_C of q or p factors. The protocol
  `|+>_x; M(Z_C Z_x); M(X_x ∏ X_t); M(Z_x); Z_C^{m2}; X_t^{m1 ⊕ m3}` needs only that Z_C is a ±1 Pauli that
  commutes with every X_t.

**M4 timed (`sw/pk16_m124`, `qecsys_pbc14`, the pk13 flags):**

| | lookup | unlookup | adder | kernel |
|---|---|---|---|---|
| F1 + F2 (`pk13_m12f`) | 239.1 s | 13.75 s | 10.46 s | 263.6 s |
| + M4 (`pk16_m124`) | **209.8 s** | 13.75 s | 10.46 s | **234.3 s** |

- **Per node** (S(d) − 2·S(d−1)): 166.9 ms at d ≥ 2 (259.9 ms in pk12) and 101.6 ms at d = 1 (194.6 ms).
  The leaf is 64.6 ms.
- **The root's own time is now 6.45 s:** the address-pair flush, 45 conditional CZs in sequence at w = 10.
  They commute and could share rounds; not done.
- 1,367 modexp days, 14.1× the claim (was 1,538 d, 15.9×).

### 16j. M3 lowered and measured (2026-09-30, fork `pbc/tree`, `patch_patch1..4.py`)

**The `.qppm` rule.**
- A one-factor measurement of `p[e]`, as written (no selector, no range), is that patch's transversal readout
  and ends the patch. After a single-qubit measurement the patch is unentangled, so discarding it is exact.
- `prepare |0> -> p[e]` is admitted only on a fresh or ended patch. Any other use of an ended patch fails.
- `qppm_sim.py` implements this (discard = collapse, then |0⟩), and `check_m1234_lookup.py` enforces it.
- The M3 pass ends each node's patch at its tail (`end_patch_life`):
  - `measure Z p[d-1]` moves into the `(d-1) != 0` branch, after the joint X readout;
  - the reset frame `when m: frame X p[d-1]` goes;
  - at d = 1 the one-factor `measure X p[d-1]` is itself the readout.
- The check: 24/24, and 10 mutants fail, one of them the dropped entry preparation.

**Lowering.**
- **Hosting.** `p[i]` is logical 0 of data block DB + i, where DB is the number of blocks the `q:` width
  needs. The program's data family grows by N = `p:` blocks: wExp + wMul = 10 LP24 blocks, 52,780 physical
  data qubits.
- **`.qec`.**
  - `measure-patch P[..] -> c[..]` is a destructive transversal readout of the logical-0 representative,
    with no re-encode.
  - `prepare-patch |0> -> P[..]` resets every physical qubit, framed on its own outcome. With
    `FORMALRV_PATCH_FOLD` its rounds are skipped when the block's next use is a merge or fan that names it,
    possibly inside a concurrent group. At a node's entry that is the CCZ coupling group.
- **R1 needed four general fixes:**
  - a phi export: two exclusive arms writing one record into different bands (surgery readout against
    transversal readout) give one export whose band endpoints select by the branch bracket;
  - complementary branch writers count as exhaustive;
  - fan-out fusion and fused CX/CZ accept `p` operands;
  - a `p`-range fan is sized by N. The exact member count depends on d under natural-number subtraction,
    which the recursive contract refuses. This over-reserves R1 workspace for those fans; R2 still builds
    the cat over the blocks actually spanned.

**Measured (`sw/pk17_m1234`, `qecsys_pbc17`, `cx_buffered_frame.machine`):**

| | lookup | unlookup | adder | kernel | modexp | × claim |
|---|---|---|---|---|---|---|
| M4 (`pk17_m124`) | 209.8 s | 13.75 s | 10.46 s | 234.3 s | 1,367 d | 14.1 |
| + M3 (`pk17_m1234`) | **168.7 s** | 13.75 s | 10.46 s | **193.2 s** | **1,127 d** | **11.6** |

- **Per node:** 135.4 ms at d ≥ 2 (M4 alone: 166.9; pk12: 259.9) and 52.8 ms at d = 1 (101.6). The root
  keeps 6.41 s of its own (the pair flush).
- **Against the original.** The original 462.3 s is down 58 %. If the ×3.84 target is 462.3/3.84 ≈ 120 s,
  78 % of that gap is recovered.
- **A first M3 compile read 290.0 s (`sw/pk16_m1234`).** M1's reduction CZ(q, `p` range) was not fused, so
  it cost three encoded |Y+⟩ quarter rotations inside a runtime guard. `patch_patch4.py` fixed it.

**VM.** v45mem needed three fork fixes to replay the M4 listing:
- `frame_update_ns` is now an authored machine field. It is 1,000 ns, the machine's Pauli-frame latency;
  R2 refuses a frame update without it.
- A frame update lists each read once.
- The VM is a big-stack copy (`vm_bigint/v45mem_big.exe`).
- Frame cells are mutable state (VM patches 9–10, `vm_bigint/v45mem/README.md`):
  - a `frame_update` may be a constant or copy update (the root clears each pair cell after its flush);
  - a read fails only while an update of that cell is in flight. Before this, every cell that is read and
    later updated was refused as a write-once record.
  - The hand tests pass 17/17, and the corpus is 645/645 unchanged.

**M4 admitted** (`pbc/vm/pk17_m124.json`, `v45mem10_big.exe`, bounds-only, location count-only):
- runtime bound 234,304,059,608 ns, which equals the compiler's clock;
- peak 130.1 M physical qubits, unchanged from pk13;
- classical-memory peak 2.93e9 bits, of which 10,270 are frame cells;
- at the depth-4 witness, bound and clock also agree: 19.74 s.
- **Open:**
  - the replay took 13,280 CPU s (pk13: 514 s), a VM scalability cost that does not show at depth 4;
  - `records_read_unwritten` rose from 1.5e11 to 3.7e12 bit-reads, reported and not charged; its source is
    not yet traced.

**M3 not yet admitted** (`pbc/vm/pk17_m1234.json`): `REGISTER_BOUNDS` on a `p`-range fan's block loop.
- Every call keeps d + r ≤ w − 1, so the listing stays inside p[0, w).
- The VM checks the recursive summary's deferred operand `DB + d + blk`, with blk < r + 1, and the refusal
  was in fact a guarded cat-chunk tail naming the next block's first qubit, fixed in `patch_patch5.py` (§16k).

### 16k. Closing the open items (2026-09-30)

**1. The root's pair flush in d − 1 product CZs** (M4 pass).
- For a fixed i, ∏_{j∈S} CZ(a_i, a_j) = (−1)^{a_i·⊕_{j∈S} a_j}, the CZ between Z a_i and the Z-product of
  the selected range `Z q[addr+i+1 .. addr+d-1]^f[2·d+i·d+i+1 .. 2·d+i·d+d-1]` (the pair cells of row i are
  consecutive).
- With S empty the three quarters cancel exactly. The row's cells are then cleared for the next lookup.
- Before: 45 conditional CZs one after another, 6.45 s at the root. After: 9 fused product CZs and 0.7 s.
- Both kernels match the ideal lookup 24/24 and every mutant fails, including the flush mutant, which is
  re-aimed at the row selector.

**2. The adder maintained every idle block once per parallel trip** (R2, `patch_patch6.py`,
`FORMALRV_PAR_IDLE_HOIST`).
- Each trip of a `__par` loop maintained every idle data block after its merges, and the trips run at once:
  the adder's `for 0 <= k__par < n` (n = 2077) maintained every block about 2,077 times over.
- The loop now owns that maintenance, as a concurrent group does (F1): once, from its origin, for its
  duration, with no exclusions. Blocks a trip merges are also maintained, a conservative charge.
- This was ours, not M3's. M3's patch blocks only made it visible: the M4 kernel paid 130.1 M peak qubits,
  and each added data block added about 6 M.
- Same kernel as pk13 (`sw/pk19_m12`), VM-admitted at 263.39 s = clock:

  | | peak qubits | classical peak | `records_read_unwritten` |
  |---|---|---|---|
  | before (pk13) | 130.08 M | 2.92e9 bits | 1.48e11 |
  | after (pk19_m12) | **72.49 M** | **0.80e9 bits** | 7.87e9 |

  Every earlier peak in this document and the ledger carries the old over-count.

**3. `records_read_unwritten` traced** (VM patch 11, `FORMALRV_VM_UNWRITTEN_TRACE`).
- On pk19_m12, all 6,175 traced root pieces are syndrome bands: 7.73e9 of the 7.87e9 cells.
- They are decode reads whose writers are extraction rounds exported from compressed loops under another
  affine shape, so the read side counts them as unwritten. The write side still charges each value up to
  those reads (patch 8's other-shape rule), so nothing goes uncounted.
- The figure tracks maintenance volume, which is why the hoist cut it 19×.

**4. Final kernels** (`qecsys_pbc19`, `cx_buffered_frame.machine`, pk13 flags + `FORMALRV_PAR_IDLE_HOIST`):

| | lookup | unlookup | adder | kernel | modexp | × claim |
|---|---|---|---|---|---|---|
| M1 + M2 + F1/F2 (`pk19_m12`) | 239.1 s | 13.38 s | 10.64 s | 263.4 s | 1,537 d | 15.8 |
| + M4 (`pk19_m124`) | 204.1 s | 13.38 s | 10.64 s | 228.4 s | 1,333 d | 13.7 |
| + M3 (`pk19_m1234`) | **162.6 s** | 13.38 s | 10.64 s | **186.9 s** | **1,091 d** | **11.2** |

- Against the original 462.3 s the kernel is down 60 %. If the ×3.84 target is 462.3/3.84 ≈ 120 s, 81 % of
  that gap is recovered.

**Status (2 November 2026).** Stage 1 is selectable as `clifford-frames` (per body, flushed at its boundaries). Run-time frames within a body are `record-frames`: a record-guarded quarter joins the frame as an element applied when its record is 1; a later measurement is measured as F†PF, as one measurement with record-selected factors when the two cases differ only by factors on qubits the other leaves alone, else as `when m[r]` / `when !m[r]` measurements of the same record, signs by guarded Paulis on both sides; at most 16 cases per operation. The export of a frame across a call is `--frame-contracts` (PSSPC generator). The Y-read disagreement found in round 4 (a Z₀X₁ quarter, then `measure Y q[0]`) was the test state vector's, not the frame's: `Qppm_statevector.reduced` fixed the global phase by the largest amplitude, and a Y eigenstate leaves two of equal magnitude, so two states equal up to phase could be normalised differently. It now takes the first amplitude of largest magnitude within rounding, and both passes rewrite bodies that read or frame a data qubit in Y (`test/frame_families.ml`, `test/record_frames.ml`).

**Frame families (round 6, 2 November 2026; `frame-families`, `prepare_beverland_psspc --frame-families`).** A frame element is now a quarter alone, one quarter of a family over a loop index, or one quarter of an arm of a selected frame (`Pbc_frame.ctx`). A loop whose trip leaves a Clifford on data wires b + v (affine in the index v, coefficient one), whose trips commute (their wires are disjoint, proved from the range, or every axis is Z, as in a CZ ladder) and whose other operations commute with the earlier trips, carries the product of its trips as one family; the loop keeps only its other operations, and disappears when nothing is left. A later product is read through the trips whose wires it touches, each at fv = g − b; when the prover cannot decide whether a wire g is one of the family's, the read becomes a three-way choice on g < b + lo, g < b + hi (`Pbc_frame.split_leaf`, monus predicates, each arm with its fact), at most 4,096 a pass. A join whose arms leave different frames carries them as a frame selected on its index predicate (`if`) or record (`when`); a later read is then the same choice, or a guarded pair of reads; a record that a selection reads and that is written again materializes the frame first, and a record-selected frame never leaves its body (a call's records are private). A family materializes as a loop of its quarters over a fresh binder (`pbcFamN`), a selection as its arms under its selector. The PSSPC generator's `--frame-unroll N` still writes out literal loops; the QPPM pass does not, since on Pinnacle at its point that multiplied the static quarters (920 to 57,115) without removing any. Non-commuting ladders over a symbolic count (a CNOT cascade) do not form a family and are executed as before. Exported frames carry their families and selections, read through the call's arguments (`Pbc_frame.map_quarter`). Tests: `compiler/test/frame_families.ml` (state vector: S and H families over a symbolic count, a three-way split, a CZ ladder at n = 2..6, a CNOT ladder written out at n = 2..6 and executed at a symbolic n, an index and a record selection). Not proved in Lean.

Measured (round 6): on Beverland2022's PSSPC source families and selections form (84 quarters absorbed against 72) but every one is still materialized at its gadget's exit, also with `--frame-contracts --frame-entries`: the callers pass the wires into arithmetic calls (`mulFromLowConst` after `hadamards`), and a family would have to enter those calls (entry copies conjugated by a family) and pass the T and CCZ helpers inside them; the 73 static data quarters stay. On CainXu2026's stage (`clifford-frames`, per gadget) 177 quarters are absorbed and 177 materialized, against 178 and 178. On Pinnacle at its assumed point (`--specialize`), writing literal loops out absorbs 57,094 quarters and materializes 57,086: the QPPM pass carries no frame across a gadget's exit or a call. What remains for Pauli-based computation on these programs is cross-gadget carriage in the QPPM pass (contracts and entry copies, today only in the PSSPC generator), entry copies for families, and transport of a frame through the T and CCZ helper calls (all three below).

**Frames across gadgets in the QPPM pass (round 6, continued).** `frame-contracts` and `frame-entries` are one implementation, `Pbc_frame.across`, which the PSSPC generator and the QPPM pass (`clifford-frames`, QPPM options `frame-contracts`, `frame-entries`) both call; the generator's own copy is gone, and its output with `--frame-contracts --frame-entries` is unchanged byte for byte. Entry copies are keyed by the frame pulled back to the callee's formals, families and index selections included (a family's base an argument or, under the identity map, a number; its range an argument or a number); record selections never cross a call, since a call's records are private. With contracts the program body keeps no final frame: it would act after the program's last operation and changes no record, and materializing it would refuse every export it holds. A copy whose exit frame its caller had to materialize is not made again, and the settle loop stops making copies and exports after 64 rounds. At an export, quarters selected on a record are materialized at the exit, each conjugated forward through the older exported quarters (O S O†), and the rest is exported, so a T helper's record-guarded S fix-up stays in the copy while the frame leaves it. A T injection or a CCZ consumption under a frame needs nothing new: its joint reads are measured conjugated (a π/8 rotation about C†ZC, three commuting products), and a helper gadget is crossed by its copy; the products stay ordinary multi-block merges, so the System compiler lowers them as today or, under `premise=bridged_measure`, as the premise operation. `frame-families` also splits a loop over a literal range whose wires are piecewise affine (an inlined `mapLocal` index) into one loop per piece, each wire rewritten to its affine form and checked at every trip (`Pbc_frame.piecewise`, at most 16 pieces). Under `frame-families` a join one of whose arms contradicts the facts (an `if k != 0` in a piece of one trip, or a selection read where its selector is decided) keeps only its live arm (`Pbc_frame.decided`): read in the dead arm, the frame paired two spellings of one wire that the contradictory facts called apart, and the lowering refused the product as an alias (Pinnacle's `pnForwardStep`). Tests: `compiler/test/frame_families.ml` (state vector: an exported S read by the caller, a frame and a family entering a gadget, a T injection inline and through a helper under H, a CCZ consumption under H, a piecewise loop, a decided join).

Measured (round 6, frames across gadgets). Options off, Beverland2022's stored stage regenerates exactly and CainXu2026's `.qec` is unchanged. Beverland2022's PSSPC source: with contracts and entries 72 quarters absorbed, 61 materialized, one entry copy (`unaryQROMSegCoh`), no export; with families 84 and 73 (2 families, 7 selections); the 73 static data quarters stay in every combination. The exports of `cuccaroMAJ`, `cuccaroUMA` and `hadamards` are withdrawn because their callers materialize them: in the ripple chains (`relocMajChain`, `relocUmaChainRev`) trip i + 1 acts on the carry wire that trip i's exported frame holds, so the trips neither commute nor are disjoint and the loop body flushes the frame at its exit. CainXu2026 (its stored recipe plus the options): `clifford-frames` alone absorbs and re-emits 185; with families the static data quarters go from 206 to 193 (1 family, 25 selections, 298 split reads), with all four options to 188, five synthesis items exporting one quarter each; `cuccaroMAJ`, `cuccaroUMA`, `decodedQROMSegCoh` and `hadamards` are withdrawn, as above. Pinnacle at its assumed point (`--specialize` from `Assumed.inputs`, whole program, prepared through lowering): with families 920 to 1,374 static data quarters (3 families, 91 selections, 1,336 split reads), with all four 920 to 1,397, `gidneyModAddBackRec` exporting 3 quarters; the count rises because a selection materializes both its arms, of which one runs. Runtime, Pinnacle's `pnForwardStep` alone (its call closure and a one-call program, specialized at the assumed point, one code without layout, the assumed machine with the maintenance input unsuffixed, round-3 System recipe plus `patch-loads`, `RESOURCE_VALIDATED --require-specs`): 2,408,481,100 ns and 86,017 qubits without; 2,347,332,040 ns with contracts and entries; 2,347,317,840 ns with families; 2,346,704,400 ns and 86,031 qubits with all four (−2.57 %). The premises could not be measured on top: under `premise=bridged_measure` the System compiler (premise fork) lists, in `jonesFourT`, a `premise` whose two data operands are one block when jA and jB share it, and the VM refuses it (`DUPLICATE_OPERAND`), with or without frames; `premise=in_block_measure` alone lowers no operation of this gadget.
