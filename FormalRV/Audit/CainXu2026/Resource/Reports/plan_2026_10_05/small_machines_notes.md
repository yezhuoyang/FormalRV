# Item 3a: compiling Cain–Xu's space-efficient and balanced RSA-2048 machines (design, read-only)

Key: `small_machines`. This is a design only: nothing was built, compiled or run. Evidence labels: PAPER,
REPO (a file or commit), MODEL (Python in this folder), PROPOSAL.

## 1. What the paper specifies (PAPER, `Library/2603.28627/source/main.tex`)

| Item | Space-efficient | Balanced | Lines |
|---|---|---|---|
| Algorithm | Gidney 2025 RSA-2048 circuit | same | 164, 218, 721-731 |
| Memory | lp24 [[5278,1480,≤24]], one block, 7,177 atoms (one-basis) | same | 57, 612 |
| Processor | bb18 [[248,10,≤18]], 367 atoms | lp(3,5)20 [[1122,148,≤20]], 1,609 atoms | 58-59, 613 |
| Resource zone | 5 bb18 factory blocks + 10 surface d=7 patches = 2,565; 10 CCZ per 120 cycles | same | 507-520, 614 |
| Operation zone | 924 (lp24) | 1,904 (lp24) | 489, 615 |
| Total | **11,033** | **13,255** | 69-70, 618 |
| Allowed PPMs | `Z_i P'` (one memory/factory Z times a processor Pauli) or `X_j` (one memory/factory X) | same | 209, 444 |
| Unit | teleport m_i qubits in (Z_I Z'_j, then X_I), PBC on the processor, teleport back | same | 199-205, 567-597 |
| tau_s | 2d_p/3 cycles of 1 ms | same | 211, 489 |
| Runtime claim | 43 (48 recomputed) tau_s per Toffoli, 4×10⁴ d | 10 tau_s per Toffoli, 1×10⁴ d | 713-731 |

The memory must hold the whole algorithm (`k_m` larger than the logical footprint, l.561). Gidney 2025's
peak is 1,409 active logicals (Library/2505.15917 l.1167), which fits lp24's 1,480.

## 2. What exists in the repo (REPO)

- Program: `FormalRV/Audit/Gidney2025/Gidney2025.qppm` (verified `.prog -> .qppm`), unchanged by this design.
  Its static width is `top = 1791` at the RSA-2048 point (`compiler/_scratch/g25-cold-20261003/spec.args`;
  ledger `Gidney2025/Resource/Reports/FAITHFULNESS_LEDGER.md:34,47`: every register is a disjoint range).
- Codes: LP24 and BB18 declarations `FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/{LP24,BB18}/extraction.qec`
  (`--codes-from`, repeatable); `lpproc` [[1122,148,20]] and `lp20` [[4350,1224,20]] are in the registry
  (`compiler/lib/inputs/code.ml:696-705`).
- Multi-family symbolic `--layout` in R1 (commit f3439200), `Clone_by_family`, `Data_footprint`, `Site_facts`
  (e976e7ad), Lean L4/L5 multi-family soundness (0e58a58a: SelectLayout soundL, compile_soundMP).
- Logical transfers from existing PPM: `Ppm_transfer.{move_and_reset, split_z_at, erase_z_branch_at}`.
- `--opt stream-z` (`compiler/lib/qppm_passes/stream_z.ml`): Z-reads of a cold wire through a scratch range,
  and a general-basis MOVE of one cold wire to one scratch wire (`move_sequence`, `rewrite_span`), with
  Lean `FormalRV/Compile/Passes/{StreamZ,MoveSound}.lean` (`move_out_sound`, `move_back_sound`,
  `move_span_consumed`, `move_span_back`; the span-is-a-rename hypothesis `hspan` is not proved).
- Staged R2: multi-code units, `spec maintenance@<Code>[.<phase>]`, heterogeneous canonical product surgery
  (one ancilla, rounds = max operand distance; `docs/design/MULTICODE_LAYOUT.md:36-39`).
- Precedent run (formalrv-0e): Gidney2025 with a three-family layout (Hot1 surface / Cold yoked / Hot2 surface)
  through `prepare_qec --layout --specialize ... --opt stream-z` and `qec_sys_staged`
  (`compiler/_scratch/g25-cold-sys-20261004/{run3,final}`; run3 refused at C6 trips in gLoop1; `final` started
  2026-10-05 00:51).
- Census (`small_machines_census.out`): every leaf PPM of Gidney2025.qppm touches at most 3 data wires;
  leaf adder gadgets (gidneyFirst/Interior/Last) touch at most 6; 14 call sites are `@ shift(...)` (the adders,
  footprint about 3·D+2 ≈ 98-105 wires).

## 3. What is missing

| # | Gap | Kind |
|---|---|---|
| M1 | Processor wires: the layout must cover exactly `[0, top)`, and the program uses all of it; no contiguous untouched range of 10 or 148 wires exists (only [64,70) and [1472,1478)). | compiler input (layout) |
| M2 | Staging: all computation on the processor, memory touched only by teleports. `stream-z`'s move is per single wire, one scratch wire, and only in spans that also touch hot wires; nothing here is hot. Shifted (placed) adder gadgets cannot host moves (a placed gadget is family-monomorphic; there is no absolute-wire syntax inside a shifted gadget). | general QPPM pass |
| M3 | A checker that the output obeys the architecture: every PPM touching a memory wire is `Z_c Z_h` (h in Proc) or `X_c`. | checker |
| M4 | Machine and sysspec files for 11,033 / 13,255 atoms, and a factory model of 10 CCZ per 120 cycles. | inputs |
| M5 | Moves cost 3 PPMs (split_z measures X_h first) vs the paper's 2 (processor prepared in |+> transversally). | optional verified pass |
| M6 | The paper's graph/bridge surgery and 2d/3 rounds: not constructed by the paper either; canonical one-ancilla parity with rounds = max d stands in (QEC_STORAGE_SURGERY_CAPABILITIES.md:102-129). | OPEN / AUTHOR |
| M7 | Memory capacity: 1,791 static wires need 2 LP24 blocks (one LP24 block holds 1,480). | OURS (layout) |

## 4. The design

### 4.1 M1: scratch families beyond the program width (PROPOSAL; owner approval: layout format)

A layout line may carry the word `scratch` and lie after the program width:

```text
Mem  LP24   d=24 wires=[0, top)         stage-to=Proc
Proc BB18   d=18 wires=[top, top + 10)  scratch          (space-efficient)
Proc LPProc d=20 wires=[top, top + 148) scratch          (balanced)
```

`prepare_qec` widens the program's `q` width to the last `HI`. Only `scratch` families may lie beyond the
width, and the source may not touch them (true by construction). Files: `compiler/lib/inputs/code_layout.ml`
(`parse`, `validate_width`), `compiler/bin/prepare_qec.ml`. Soundness: the program on width w+s with the
suffix untouched is the original channel tensored with the identity on s wires. Lean: one frame lemma over
`Instrument.eval` plus an L4 `SelectLayout` case for padded widths (`PadK.lean` and `EncodingInstancePadM.lean`
already pad blocks). This is not `.qppm`, `.qec` or `.sysprog` syntax, but it changes the layout contract
that L4 proves. **Ask the owner.**

### 4.2 M2: `--opt stage-proc`, a general QPPM pass (PROPOSAL; no language change)

Its home is a new `compiler/lib/qppm_passes/stage_proc.ml`, generalizing `stream_z.ml`'s move machinery
(`summary`, `rel_wire`, `rewrite_span`, call relocation by `MapShift`, record allocation, carried `requires`).
A layout attribute `stage-to=F` on a family M says that M is memory: no leaf may touch an M wire except
through a move into the scratch family F (capacity k_F = F's wire count). Rules, applied bottom-up per
statement sequence:

1. **Inline-to-fit.** A call `g(a) @ shift(δ)` whose footprint (`Data_footprint`) touches M and exceeds
   k_F is replaced by g's body under the shift. This is the definitional unfolding of a call; the Lean side
   reuses the inliner semantics (`QParamPPM/ScopedCalls.inlineAt`). For bb18 this unfolds the 14 adder
   call sites. For LPProc (k = 148) nothing is unfolded, because every adder (≤ 105 wires) fits.
2. **Units.** A unit is a call or a maximal window of leaves in one sequence. The window never crosses
   control flow, and its M-footprint is provably ≤ k_F minus the residents (step 4). A loop whose whole
   footprint fits is one unit, e.g. a balanced lookup (64 pp + 32 words). Otherwise its body is recursed.
3. **Staging.** The unit's distinct M wires c_1..c_r get processor wires h_i = F.lo + i. The rewrite is:
   `move_out c_i -> h_i` for each i; the unit with c_i renamed to h_i, with calls relocated by `@ shift`
   into F as stream-z does; then `move_back h_i -> c_i` unless c_i is consumed, by the same rule as
   stream-z. Each move is `split_z ; erase_z_branch`, using only existing PPM. The memory side sees only
   `Z_c Z_h` and `X_c`, which are exactly the paper's allowed forms.
4. **Residency (the paper's partial I/O, l.596).** Two rewrites follow:
   - **Cancel.** An adjacent `move_back h -> c ; move_out c -> h` is removed.
   - **Hoist.** A move pair of a wire that is invariant in a loop, and touched by every trip at the
     same h, moves out of the loop. An example is `pp[S]` inside the `jOut` loop of a lookup.
5. **Order and records.** The pass runs after `--specialize` and `clone-by-family`, and before the
   lowering, like stream-z. Each staged wire takes 3 or 6 fresh records at `base + per·trip`.

**Soundness (Lean, extending MoveSound/StreamZ/ClonePass):**

- `move_many_sound`: r disjoint pairs, by induction on `move_out_sound`. The other pairs lie in the
  commuting rest.
- `move_cancel`: `(move_back ; move_out)†` is the identity on h's operators with rest coefficients. This is
  the composition of the two renaming lemmas.
- `move_hoist`: loop induction using `move_cancel`.
- `inline_sound`: definitional unfolding of a call.
- The unproved `hspan` (the relocated unit is the rename of the original) becomes a translation
  validator. It re-derives each unit by renaming h back to c and compares the result syntactically, and it
  refuses on a mismatch.

Guarded by: the M3 checker; L4/L5 family membership re-checked by the Lean side; C2 in the staged compiler
(each merge measures what the `.qec` says); `scratch_untouched`.

### 4.3 M3: architecture checker (`compiler/bin/check_staging.ml`, PROPOSAL)

It walks the `.qec` and refuses any merge whose factors include a memory-family logical unless the
product is `Z_mem Z_proc` or a single `X_mem`. It also refuses a processor residency above k_F. It is
cheap and refuses wrong output.

### 4.4 M4: inputs (formalrv-8e lane)

The files go in `FormalRV/Audit/CainXu2026/Resource/System/SmallMachines/{SpaceEfficientLP24,BalancedLP24}/`:
`.layout`, `.machine`, `.sysspec`, a README and the generated `Gidney2025.qec/` and `Gidney2025.sysprog/` stage folders. The
placement against AGENTS.md is an owner decision; run `scripts/check_audit_layout.py` after it.

**Machine settings** (paper atoms; primitive times as in `System/Full/CainXu2026.machine` for comparability):

- **qubits:** 11033 or 13255.
- **factories:** 10, with `magic_state_latency_ns: 120000000`. This models 10 CCZ per 120 cycles of 1 ms
  (l.520).
- **decoders:** 7, one per block (1 memory, 1 processor, 5 factory). This is our assumption; the paper
  budgets none.
- **max_parallel_gates:** equal to the qubits. This is an assumption; the paper's 1 ms cycle needs about
  3,400 per layer (gap report §9).
- **Timings, bandwidths and frame updates:** 10 / 20 / 400 / 100 µs, 1 µs route, 1 ms decoder; bandwidths
  and frame updates as in Full.

**Factory specs:**

- `spec factory_ccz`: output 3 BB18 blocks (1,101 one-basis; our lowering spends three whole blocks on one
  CCZ); workspace 1,464 (2 BB18 blocks + 10 d=7 patches, so the zone totals 2,565).
- `spec factory` (|T>, |Y+>): one BB18 block, 5 ms (tau_T ≈ 5 cycles, l.520).

**sysspec contracts:** set from the compiled declared spans, so that a VM replay can admit. The CainXu
Full contracts are too loose and would refuse (gap report §2.3).

### 4.5 Commands (after M1-M3 land)

```text
prepare_qec Gidney2025.qppm --code BB18 --distance 18 \
  --codes-from .../CainXu2026Codes/LP24/extraction.qec --codes-from .../CainXu2026Codes/BB18/extraction.qec \
  --layout SpaceEfficientLP24/se.layout $(spec.args of the RSA-2048 point) --requires \
  --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair --opt fuse-cx \
  --opt fuse-cz --opt dead-port-read --opt stage-proc -o Gidney2025.qec
check_staging Gidney2025.qec --memory Mem --processor Proc
qec_sys_staged Gidney2025.qec --machine se.machine --system-spec se.sysspec --maintenance background \
  --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items
```

The LogicalAncilla type is the `--code`: BB18 is the factory code for both machines. `fuse-fanout` stays
off until S1 lands (in-block family members). Compile first on an unlimited-capacity twin of the machine
for the runtime figure, then at the paper's atom count for the capacity verdict. The twin pattern is the
one used for Gidney2025's paper board.

## 5. Expected results (MODEL, `small_machines_model.out`)

| Machine | Paper, per shot | Ours (MODEL), per shot | Factor |
|---|---:|---:|---:|
| Balanced, LPProc + LP24 | 1,090 d | 1.0×10⁴–5.0×10⁴ d | 9–46× |
| Space-efficient, bb18 + LP24 | 4,711 d (48 tau_s) | 3.9×10⁴–1.9×10⁵ d | 8–41× |

Assumptions:

- Rounds = max operand distance: 24 for memory moves, 20 or 18 on the processor.
- The serial ladder costs `r0 + w·g2` per round (S4).
- LP24 Z weight is 224 (paper basis) to 1,532 (ours).
- A move is 3 PPMs, not 2, and a CCZ teleport is 6+ PPMs, not 4.

The dominant terms are S4 (heavy LP24 ladders on every memory PPM) and the rounds policy. **This item does
not change CainXu's 6.41×10⁷-day time-efficient figure.** It adds the first compiled figures for the title-claim
machines.

**Capacity (MODEL):**

- 2 LP24 blocks (10,556) + BB18 processor (248) + one CCZ (744) + |Y+> blocks exceed 11,033 before
  extraction ancillas, so a refusal at the paper's atom count is expected. The two memory blocks are OURS
  (M7).
- With one block: 5,278 + 3,822 (our both-basis LP24 band) + processor + factory ≈ 10.3–11.5 k, which is
  borderline.

## 6. Effort, owners, risks, tests

**Effort** (≈ 11–16 days in all; first compiled listing without Lean ≈ 6–8 days):

| Item | Days |
|---|---|
| M1 OCaml | 1 |
| M1 Lean | 1 |
| M2 OCaml | 4–6 |
| M2 Lean | 4–6 |
| M3 | 0.5 |
| M4 inputs and README | 1 |
| Compiles, each sequential; the precedent cold compile spent 3.2 h in P6 alone | 2 × 3–6 h |
| Optional M5 (elide the deterministic X_h / X_c reads after an erase; 3 → 2 PPMs per move) | 1–2 |

**Owners** (from `docs/codemap/owners.json`; every commit is authored by John ye):

- **formalrv-0e:** stream_z, layout, cold storage and the Gidney2025 lane. M1, M2 and M5.
- **formalrv-45:** sysc_*. No change is needed in the core path; consult on C2 for scratch families and on
  the rounds policy.
- **formalrv-8e:** the CainXu2026 tree. M4, the README and the report.

**Risks:**

- Hspan stays a hypothesis until the validator lands.
- Per-leaf staging on bb18 inflates the listing (inlined adders; moves per lookup CX). Compile time and
  memory follow the one-heavy-run rule.
- The C6 trips refusal seen in the precedent run3 may recur.
- Canonical surgery is not the paper's bridge surgery: no distance or fault-tolerance claim.
- The heavy imported LP24 basis is our input; the paper's low-weight basis is unpublished (zheng2026).
- Gidney's power-product lookup is not the paper's unary-iteration cost model. We run Gidney's lookup
  (faithful); the difference is the paper's proxy (AUTHOR).
- The capacity refusal is expected (M7). Reaching one memory block needs a verified register-coalescing
  pass (5–10 days, not proposed now) or a `.prog` change that breaks Gidney2025's Lean proofs.
- Processor size: `k_F` bounds residency; a leaf wider than `k_F` refuses (none in Gidney2025: max 3).

**Smallest tests** (in order):

1. **Toy program.** `compiler/test/stage_proc.ml` on `compiler/examples/multicode`-style toy programs (Mem
   steane or lp2, Proc surface d=3 `scratch`):
   - the architecture checker passes;
   - an encoded-channel statevector check of the staged versus unstaged program (as `transfer_protocol.ml` /
     `surgery_semantics.ml` do) passes;
   - mutants are refused or differ: drop a move_back, swap two h, exceed k_F;
   - `qec_sys_staged` accepts the output, and C2 green.
2. **One Gidney gadget.** `gidneyAddNoCarry` at D = 4 through prepare + check + staged, with an inlined
   shift and one hoist.
3. **The full program** at the RSA-2048 point, each machine.

## 7. Out of scope here

ECC-256 on lp20 (the title point, 9,739 atoms) needs an audited ECC program (Babbush 2026), which is not in
`Library/`. It is a separate item; the same layout and pass then apply with `lp20` memory.
