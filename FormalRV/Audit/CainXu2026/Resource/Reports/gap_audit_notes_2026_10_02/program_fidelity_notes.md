# program_fidelity: what the CainXu2026 audit programs implement versus what the paper describes

Reader dimension `program_fidelity`, 2026-10-02. Read-only on the repo; nothing was built, compiled or replayed.
Paths are relative to `C:\Users\yezhu\Documents\FormalRV` unless absolute. "Paper" is
`Library/2603.28627/source/main.tex`.

Evidence labels: PROVED (Lean, as recorded in the repo's reports; I did not rebuild), COMPILED (OCaml output on
disk), VM (count-only replay, capacities NOT checked), MODEL (arithmetic I ran on spec formulas), PAPER_TEXT,
UNCONFIRMED.

## 1. Which paper architecture the program follows

The paper has three architectures. Only the third is touched by the audit programs.

| Paper architecture | RSA-2048 circuit | Paper claim | In `FormalRV/Audit/CainXu2026` |
|---|---|---|---|
| Space-efficient (BB18 processor, LP memory) | Gidney 2025 | 11,033 qubits, 4e4 days (`main.tex:69,79,618`) | not implemented |
| Balanced (lp^{3,5}_20 processor, LP memory) | Gidney 2025 | 13,255 qubits, 1e4 days (`main.tex:70,80,618`) | not implemented |
| Time-efficient (parallel CCZ, P = 1160) | Gidney-Ekera 2019 + carry-lookahead adders | 97 days, about 102,000 qubits (`main.tex:81,228,780`) | `.prog`, `.qppm`; one kernel to `.qec`/`.sysprog` |

- Paper: "the time-efficient architecture uses the circuit in Ref. [gidney2019how]" (`main.tex:218`).
- Paper: "Our goal is not to specify concrete circuits or instruction sets, but to provide an approximate
  resource estimate" (`main.tex:755`). So the `.prog` is our concretisation: GE2019's windowed modular
  exponentiation with Draper's in-place carry-lookahead adder substituted for the ripple adder.
- `docs/design/PAPER_PIPELINE_CONTINUATION.md:25-31` says the same: "the current authored Cain-Xu program uses
  the time-efficient arithmetic structure ... This all-LP24 comparison does not implement the paper's
  heterogeneous architecture, bridge, packed factory or fault-tolerance protocol."
- The title claim ("as few as 10,000 qubits"), the ECC-256 numbers (10 days / 264 days / 1 year) and the
  memory-processor teleport scheme of Appendix `app:compilation` have no program in the audit folder.

## 2. Stage inventory (sizes counted from the `sources` build lists)

| Stage folder | Files in `sources` | Joined bytes | Gadget implementations | Spec files |
|---|---:|---:|---:|---:|
| `CainXu2026.prog` | 119 | 99,932 | 58 + `main` | 59 |
| `CainXu2026.qppm` | 119 | 228,265 | 58 + `main` | 59 |
| `CainXu2026Kernel.qppm` | 58 | 245,962 | 28 + `main` | 28 |
| `CainXu2026Kernel.qec` | 30 | 12,432,882 | 28 + `main` | 0 |
| `CainXu2026Kernel.sysprog` | 33 | 210,536,303 | 31 + `main` | (in header) |

- `.prog`: 50 of the 58 gadgets are reachable from `main`. Unreached: `mulInPlaceConst`, `qclaCompute`,
  `qclaInPlaceStd`, `qclaOutOfPlace`, `qclaOutOfPlaceStd`, `qclaPieceAdd`, `qclaRunwayAdd`, `qclaSumOut`
  (my call-graph script over the member files).
- There is no program-level `CainXu2026.qec` or `CainXu2026.sysprog`. `git status` shows
  `80_CainXu2026.qec` (720,032 bytes), `80_CainXu2026.sysprog` (7,376,051 bytes), `90_CainXu2026.qec`,
  `91_CainXu2026_P1160.qec` as deleted in the working tree; `Resource/System/README.md` says they predate the
  current `.qppm` and were not regenerated.
- The kernel is one `cxLaAt` call (`CainXu2026Kernel.qppm/main.qppm`: `frame X q[ctrlWire]` then
  `cxLaAt(..., 0, 0, ctrlWire, 0, ctrlWire+1)`). Every whole-program time is that kernel multiplied by a count.
- The kernel stages come from scratch-fork compilers (`prepqec_pbc17.exe`, `qecsys_pbc20.exe`,
  `compiler/_scratch/pbc/tree`), not the canonical compiler (`Resource/System/README.md`).

## 3. Top-level structure of `CainXu2026.prog/main.prog`

```
cosetPrepFromZero(... 1, pBase ...)      coset register holding 1
cosetPrepFromZero(... 0, wBase ...)      coset register holding 0
hadamards(expWire, nA + ehL)             whole exponent register in superposition, held
X(ctrlWire)
cxModExp(...)                            numMults x 2 passes x numWinMul lookup-additions
cxIQFT(...)                              coherent inverse QFT over nA + ehL wires
cxExpMeasure(...)                        measure exponent, copy outcome to recBase wires
measure the result register
```

Lookup-addition `cxLaAt` = two `copyWindowTo` (address copy) + `cxLaRunwayAt` + two `copyWindowTo` (uncopy);
`cxLaRunwayAt` = `unaryQROMSegCoh` + `qclaRunwayAddC` + `cxUnlookup`.

## 4. Gadget-by-gadget correspondence

| Element | Paper / GE2019 | Audit program | Verdict |
|---|---|---|---|
| Modexp skeleton | GE2019 windowed, g_exp = g_mul = 5 (`1905.09749 main.tex:690`) | `cxModExp` -> `cxMultiplication` (2 `cxMultiplyAdd` passes) -> `cxLaAt`; `wExp = wMul = 5` | faithful |
| Lookup | unary iteration, 2^q_a Toffolis and 2^q_a measurements (`main.tex:676`) | `unaryQROMSegCoh`: 2^w - 1 Toffolis, 2^w - 1 measured AND uncomputes, depth-first recursion | faithful, and serial |
| Log-depth lookup | "Similar linear-to-logarithmic-depth reductions are also possible in lookup tables" (`main.tex:751`), cited, not constructed | none | not implemented; the paper gives no construction |
| Unlookup | GE2019: measurement-based, 2*sqrt(2^w) cost | `cxPhaseFixup` + two `powerProductRelease`; 2*(2^5 - 5 - 1) = 52 Toffolis | faithful in Toffolis; see 6.4 for the CZ loop |
| Adder | Draper carry-lookahead, "about 4 log(n)" Toffoli layers (`main.tex:228,760`) | `qclaInPlace`: Draper in-place mod 2^n; Toffolis = 10n - 6w(n-1) - 6 floor(log(n-1)) - 12, identical to Draper (`Library/quant-ph.0406142/source/log-adder.tex:652-654`) | count faithful; depth 86 layers, see 6.2 |
| Runways | GE2019 c_sep = 1024 (`1905.09749 main.tex:690`) | `requires gSep = bits and pieceLen = bits` (`main.spec.prog`): exactly one piece | runways disabled; the "Runway" gadget names are vestigial |
| Coset representation | GE2019; preparation "negligible" (`1905.09749 main.tex:1008`) | `cosetPrepFromZero` = Hadamards + `mulFromLowConst` (cm + bits controlled ripple additions) + `addConstInto` | implemented, far more expensive than needed, see 6.5 |
| Exponent | GE2019: semiclassical QFT, exponent qubits recycled (`1905.09749 main.tex:528,572,608`) | all nA + ehL = 3029 exponent wires held for the whole run; `cxIQFT` is a coherent controlled-rotation ladder | deviation, see 6.3 |
| Ekera-Hastad | inherited from GE2019 | `ehM = 1023, ehL = 1003, nA = 2026`, Ekera A.2 offset, `ehRecoverable` outcome row | faithful; success bound >= 0.99 PROVED at the point |
| Toffoli realisation | CCZ states from 8T-to-CCZ, 3 PPMs + CZ fix-up in 3 tau_s (`main.tex:576,766`) | program `.qppm`: 7 `prepare |T>` per Toffoli; kernel `.qppm`: `prepare |CCZ>` (pass M4), Cliffords as frames | kernel matches CCZ teleport; fix-ups are frame-tracked, an extension |
| Parallelism P | 1160 (`main.tex:228`) | `factories: 1160` in the machine; `.qec` batches adder layers by 1160 | matches |

## 5. Parameters at the RSA-2048 point: two different points are in use

| Parameter | Lean-proved paper point (`Semantic/Validation/PaperPointRequires.lean:77-88`) | Kernel witness (`Resource/System/CainXu2026.inputs`) |
|---|---:|---:|
| `cm` (coset padding) | 38 | 29 |
| `bits = gSep = pieceLen` | 2086 | 2077 |
| `numMults` | 606 | 606 |
| `numWinMul` | 418 | 416 |
| lookup-additions 2*numMults*numWinMul | 506,616 | 504,192 |
| `ehM / ehL / nA` | 1023 / 1003 / 2026 | 1010 / 1010 / 2020 |
| `ctrlWire + 1` (logical wires) | 57,865 | 18,610 |
| `g` | 5 | 3 |
| `Ninv` | certified | 1 (placeholder) |

- The compiled kernel and the 1,091-day figure use the right-hand column; the semantic proof uses the left.
  The right-hand `ehM = ehL = 1010` point is the one the ledger itself says no RSA-2048 modulus satisfies
  (`compiler/_scratch/cainxu-sys-20260926/te/GAP_LEDGER.md` section 6b).
- Effect on resources is small: +0.48 % lookup-additions, adder 2086 instead of 2077 bits (+0.4 % Toffolis).
- The right-hand wire layout (single address zone, `accBase` overlaid on `ancZone`) is the output of the
  scratch `fold` + `relayout` passes; it does not satisfy the audited `.prog`'s own `cxLayout` clause, which
  needs `addrZone + numWinMul*zoneStride <= accBase`.
- GE2019's text gives padding `2 lg n + lg n_e + 10`, about 44 (`1905.09749 main.tex:690`). The repo uses 38
  ("ceil(lg(n^2 n_e)) + 4", `Semantic/Reports/CAINXU_EKERA_A2_SWITCH_2026_09_28.md`). I did not resolve
  which GE2019 value is authoritative: UNCONFIRMED.

## 6. Deviations, extensions and inefficiencies

### 6.1 Toffoli count: 4.2 times GE2019, inherent in the carry-lookahead choice (MODEL + VM)

| Quantity | GE2019 (ripple) | Audit program at bits = 2086 |
|---|---:|---:|
| Toffolis per lookup-addition | 2n + n*pad/sep + 2^10, about 5,208 (`1905.09749 main.tex:712`) | 1023 + 20,758 + 52 = 21,833 |
| Lookup-additions | about 496,756 (`:703`) | 506,616 |
| Total Toffolis | 0.3 n^3 + 0.0005 n^3 lg n = 2.62e9 (`:78`) | 1.106e10 modexp + 1.77e7 coset = 1.108e10 |

- At the kernel witness (bits = 2077) the formula gives 21,743 per lookup-addition; the VM report counts
  exactly `"magic |CCZ>": 21743` (`Resource/System/CainXu2026.vm.json`). The spec formula and the compiled
  kernel agree.
- The whole-program Toffoli row is PROVED only as a weld at a toy point (`bits = 3`,
  `Resource/Logical/Gadgets/Program.lean:103-125`); the spec side is general. The RSA-2048 total is formula
  evaluation, not a theorem.
- The paper costs the carry-lookahead adder for depth only. It never states the 10n Toffoli count or its
  consequence for CCZ production and CCZ error. Draper's count is the authors' own cited construction.
- Under the paper's own factory (P CCZ per 8*15*n_batch = 240 cycles, `main.tex:763,780`) the program needs
  21,833 / 1160 = 18.8 batches = 4.5 s of factory time per lookup-addition, 27 % of the 16.62 s the 97-day
  claim allows. Our machine charges `magic_state_latency_ns: 1000` instead (section 7).

### 6.2 Adder depth: 86 Toffoli layers against the paper's "about 4 log n" (MODEL)

- `qclaInPlace` runs `qclaInitG`, then `qclaCarry` = P-rounds (10) + G-rounds (11) + C-rounds (11) +
  P-rounds inverse (10), then `qclaComputeInv` with the same four phases reversed, then `qclaInitG`.
  1 + 42 + 42 + 1 = 86 layers (84 non-empty). My layer-width model sums to 20,758 = `ipToff(2086)` exactly.
- Draper interleaves P-, G- and C-rounds: in-place depth 2 floor(log(n-1)) + 2 floor(log((n-1)/3)) + 14 = 54
  at n = 2086 (`log-adder.tex:652-653`, total depth including CNOT layers). The paper quotes about 44.
- Ours is 1.6 to 2.0 times deeper than the cited construction. The ledger records it as "Adder levels (86
  against Draper's 52) ... Not built". In the compiled kernel the adder is 10.6 s of 186.9 s, so this is
  under 3 % of our time, but it is half of the adder's time in a paper-rule model.

Structural sensitivity to P (layer widths from the `.prog`; 3 tau_s = 40 ms per step and 240 ms per batch are
the paper's rules; MODEL only):

| P | Adder steps (sum of ceil(width/P)) | Steps x 40 ms | CCZ batches per lookup-addition | Factory time at 240 ms/batch |
|---:|---:|---:|---:|---:|
| 100 | 268 | 10.7 s | 218 | 52.4 s |
| 290 | 130 | 5.2 s | 75 | 18.1 s |
| 580 | 98 | 3.9 s | 38 | 9.0 s |
| 1160 | 86 | 3.4 s | 18.8 | 4.5 s |
| 2320 | 84 | 3.4 s | 9.4 | 2.3 s |

The serial lookup's 1,023 Toffoli steps do not depend on P at all.

### 6.3 Exponent register and IQFT: not GE2019's (MODEL)

- `cxIQFT` calls `cxIQFTRead(1, expWire, p, nA)` for each of the 3,029 exponent wires; each runs a ladder of
  controlled `Rz` back to the start of its register half. Controlled rotations:
  2026*2025/2 + 1003*1002/2 = 2,553,828, each three `ppmrot` in the `.qppm` (7.66 M rotations).
- The witness `tSynth` is 1 at index 3, 94 at indices 4..30 and 0 beyond, so rotations finer than 2^-30 cost
  nothing; 84,000 controlled rotations remain non-trivial, about 2.28e7 T states.
- GE2019 uses a semiclassical transform with recycled exponent qubits and treats the phasing work as
  negligible (`1905.09749 main.tex:1013-1014`).
- Not compiled to `.qec`/`.sysprog`. The ledger estimates about 20 days and states "not compiled".
- Logical-qubit cost: 3,030 exponent wires held throughout, plus 3,030 `recBase` wires that `cxExpMeasure`
  writes a quantum copy of each outcome into. GE2019 holds O(lg n) exponent qubits (`:608`).

### 6.4 `cxPhaseFixup` runs `maskedPhaseFlips` once per word bit (PAPER_TEXT of our own program + COMPILED)

- `.prog` and program-level `.qppm`: `for 0 <= i < W: when c[cb + i]: maskedPhaseFlips(...)`, and
  `maskedPhaseFlips` loops over 2^5 x 2^5 table-selected CZs. Upper bound 2048 x 1024 = 2.1 M CZs per
  unlookup; about 0.52 M expected for random tables and outcomes. The resource spec charges exactly this
  (`czUnlookup = sum over i < W of czMasked`, `cliffUnlookup` has `3*czUnlookup`).
- GE2019's fix-up is one square-root-size lookup: at most 1,024 phase targets whose table is XORed
  classically over the word bits.
- The kernel fixes it: `CainXu2026Kernel.qppm/cxPhaseFixup.qppm` computes
  `parity m[...] <- XOR over i < W of (c[cb+i] and Tbar bit)` and applies each of the 1,024 CZs at most once;
  the VM report has `"parity": 1024`. The fix lives in the scratch `qopt` passes (`interchange`/`skew`), not
  in the audited `.prog` or in the canonical compiler.

### 6.5 Coset preparation is a full multiplication (MODEL; compiled only in scratch)

- `mulFromLowConst` = `mulAccConstLow` (cm controlled additions) + swap + `mulAccConst` (bits controlled
  additions to uncompute the multiplier), every addition a serial Cuccaro `relocAdder` of 2*bits Toffolis.
- Per preparation: (38 + 2086 + 1) x 2 x 2086 = 8.87 M Toffolis, all sequential. Two preparations: 1.77e7.
- At the paper's own 3 tau_s = 40 ms per Toffoli layer that is 4.1 days per preparation, 8.2 days for both,
  against GE2019's "negligible". The ledger's compiled scratch figure is 2 x 27.9 days (`sw/cp33_b`).
- The 2,086 full-width additions only uncompute a 38-bit multiplier; cm-bit arithmetic would do.

### 6.6 Logical wire count (PROVED layout at the paper point; MODEL for the comparison)

Paper budget for the time-efficient architecture: "the number of logical qubits from the original compilation
... and the number of ancilla logical qubits required for carry-lookahead addition, n - 2 log(n)"
(`main.tex:774`) = 6,189 + 2,026 = 8,215.

| Region | Wires at the Lean point (bits 2086) | Wires in the kernel witness (bits 2077) | GE2019 / paper |
|---|---:|---:|---|
| P register: value + its own lookup-output area | 2086 + 2087 | 2077 + 2078 | n + pad, one shared output |
| W register: value + its own lookup-output area | 2086 + 2087 | 2077 + 2078 | n + pad |
| Carry-lookahead ancilla (`ancZone`, 2n + 1) | 4,173 | 4,155 | paper: 2,026 |
| Address zones (84 wires each) | 418 x 84 = 35,112 | 84 | about 45 |
| Coset-prep `acc` + `add` | 2086 + 2087 | overlaid on `ancZone` | 0 |
| Exponent | 3,030 | 3,030 | O(lg n) |
| `recBase` quantum record copy | 3,030 | 3,030 | 0 |
| Control | 1 | 1 | 0 |
| **Total** | **57,865** | **18,610** | **8,215** |

- 57,865 is the `.prog` as audited and proved (7.0 times the paper). 18,610 is after the scratch `fold` and
  `relayout` passes (2.3 times).
- Author share: Draper's in-place mod-2^n adder needs 2n - 2 - w(n-1) - floor(log(n-1)) ancillae
  (`log-adder.tex:651-652`), 4,073 at n = 2048 by the table form 2n - 2k - 1 (`log-adder.tex` summary table).
  The paper's n - 2 log n = 2,026 is the out-of-place row (n - 2k). The paper's budget is short by about
  2,047 logical qubits.
- Our share at the kernel point: exponent not recycled (3,030), quantum record copy (3,030), second
  lookup-output area (2,078), `ancZone` slack over Draper (18), address copy zone (about 40).

### 6.7 Other small deviations

- `copyWindowTo` copies each exponent and multiplicand window into a separate address zone and uncopies it
  (4 x 5 CX and 10 extra wires per lookup-addition) instead of addressing the registers directly.
- The program-level `.qppm` realises each Toffoli with seven `|T>` states; the paper uses `|CCZ>` states. Only
  the kernel `.qppm` uses `prepare |CCZ>`.
- Three specs were recorded as "false as authored" in the 2026-09-24 review (`cxPhaseFixup`, `cxUnlookup`,
  `cxExpMeasure`, record-origin transcription errors; `Semantic/Reports/CAINXU_ASSERTION_REVIEW_2026_09_24.md`).
  The current `cxPhaseFixup`/`cxUnlookup` are declared `q: cb`, which is the proposed repair; I did not
  check the present proof status of these three rows.

## 7. Codes, extraction and factories in the `.qec` versus the paper

| Item | Paper | Audit |
|---|---|---|
| Time-efficient processing code | unpublished codes "in upcoming work", 20-30 % rate, at least 600 logical qubits at 30 % (`main.tex:230,758,774`) | LP24 [[5278,1480,24]] only (`CainXu2026Kernel.qec` header declares one code) |
| LP24's role in the paper | memory code of the space-efficient/balanced architectures (`main.tex:357-370`) | used as the processor |
| Logical-qubit placement | not specified | 13 data blocks of 1,480 + 10 "patch" blocks holding one logical qubit each: `LogicData: (ctrlWire + 1480)/1480 + wExp + wMul`; 23 x 5,278 = 121,394 data qubits = VM `initial_data_qubits` |
| Logical basis | Zheng et al. (unpublished): 1,476 of 1,480 logicals of weight at most 224 (`main.tex:450`) | imported basis: logical X weight 124..1486 (mean 442, 366 of 1,480 at most 224); logical Z 128..1532 (mean 710, 151 at most 224) (my count over `components/CainXu2026Codes/LP24/extraction.qec`) |
| Surgery | graph-based ancilla systems for space-eff./balanced (`tab:surgery`); high-rate parallel surgery assumed for time-efficient (`main.tex:753,766`) | generic merges, fan-outs and cat-measured products over LP24 blocks; no gauging-graph ancilla system, no bridge |
| Rounds per surgery | 2d/3 with d = 20, about 13 (`main.tex:766`) | `--distance 24`, d = 24 rounds |
| Extraction circuit | X then Z, coloration schedule, Delta_X + Delta_Z CNOT layers, one basis of ancillas: N = n + floor((n-k)/2) = 7,177 for LP24 (`main.tex:534,612,626`) | compiler's own schedule search; standalone LP24 block peaks at 8,147 qubits (`components/CainXu2026Codes/README.md`). Whether its layer structure equals the coloration circuit: UNCONFIRMED |
| Stabilisers | LP24 seed `eq:seed_lp24`, weight 10; BB18 polynomials, weight 6 | match: 3,822 weight-10 checks; 248 weight-6 checks (my count) |
| BB18 | processor/factory code of the other two architectures | extraction component only; not in any CainXu program stage |
| lp^{3,5}_20 processor | balanced architecture | a Lean basis import exists (`FormalRV/QEC/Codes/LiftedProduct/LPProcBasisImport.lean`); no `.qec` component |
| Factory | five factory blocks + cultivated d = 7 surface codes, 8 x 15 x n_batch cycles per batch of P (`main.tex:515,520,763`) | a declared service: `spec factory_ccz: output_qubits 15834, workspace_qubits 257, latency 1000 ns`; `magic_state_latency_ns: 1000` (`Resource/System/CainXu2026.machine`). No distillation or cultivation circuit |
| Surface-7 | cultivation patch | `components/CainXu2026Surface7`: one and two extraction rounds of a [[49,1,7]] patch; no injection, no cultivation, no growth |
| VM mode of the kernel replay | - | `"status":"LOCATION_COUNT_ONLY"`, `"full_resource_validation":false`; machine has 1e12 qubits, gates and decoders |

A `|CCZ>` output of 15,834 qubits is three whole LP24 blocks for one state.

## 8. What is not implemented at all

1. Space-efficient and balanced architectures (the "10,000 qubits" headline): no program, no memory-processor
   teleport, no BB18 or lp^{3,5}_20 processor program.
2. ECC-256: nothing.
3. Whole-program `.qec` and `.sysprog` for the current `.qppm`.
4. The modular-exponentiation loop as a compiled object: only one `cxLaAt` is compiled.
5. IQFT at the `.qec`/`.sysprog` level.
6. Coset preparation in the audit folder (scratch only).
7. Factories as circuits (8T-to-CCZ, cultivation, |Y> preparation for S corrections).
8. The paper's surgery gadgets (graph ancilla systems, bridges) and high-rate parallel surgery.
9. A log-depth lookup (the paper cites one and constructs none).
10. Capacity-checked VM admission of the kernel.

## 9. Attribution summary

| Gap | Owner | Size |
|---|---|---|
| Serial unary lookup while the 97-day figure assumes the adder speed-up applies to the whole circuit | AUTHOR | lookup is 162.6 s of 186.9 s compiled; 1,023 serial Toffoli steps |
| Carry-lookahead Toffoli count (10n) not costed | AUTHOR | 4.2 x GE2019's Toffolis; 4.5 s of factory time per lookup-addition under the paper's factory |
| Carry-lookahead ancilla budget n - 2 log n | AUTHOR | about 2,047 logical qubits short |
| Processing code, logical basis, parallel surgery unpublished | AUTHOR (cannot be followed) | - |
| Factory is a 1 microsecond stub | OURS | omits 4.5 s per lookup-addition (2.4 % of our 186.9 s) |
| Exponent held, coherent IQFT, quantum record copy | OURS | +6,060 logical wires; about 2.3e7 T; IQFT uncompiled |
| Second lookup-output area, per-window address zones | OURS | +2,087 and +35,028 wires in the audited `.prog` |
| Coset preparation as a full multiplication | OURS | 1.77e7 serial Toffolis; 2 x 27.9 days compiled in scratch |
| Adder 86 layers against Draper's 54 | OURS | 1.6 x adder depth |
| `maskedPhaseFlips` per word bit in the audited `.prog` | OURS | up to 2.1 M CZs per unlookup; fixed only in the kernel |
| Kernel witness differs from the proved paper point | OURS | 504,192 against 506,616; ehM 1010 against 1023 |
| Whole program, headline architectures, ECC not compiled | OURS | - |
| d = 24 rounds against 2d/3 at d = 20 | OPEN | 1.8 x rounds; paper's value benchmarked on BB18 only (`main.tex:452`) |
| Extraction schedule equals the paper's coloration circuit | OPEN | LP24 block 8,147 against 7,177 qubits |
