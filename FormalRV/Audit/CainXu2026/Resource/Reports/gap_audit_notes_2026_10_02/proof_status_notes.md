# proof_status — what is formally proved for CainXu2026, and what is hypothesis

Reader dimension: `proof_status`. Date 2026-10-02. Read-only inspection: no lake/lean/dune/VM run.
All paths are relative to `C:\Users\yezhu\Documents\FormalRV` unless absolute.
"AUDIT" = `FormalRV/Audit/CainXu2026`.

## 0. Method and its limits

- Read the Lean sources, the `.prog`/`.qppm` stage members, the READMEs, the three maintenance
  handoffs and the paper (`Library/2603.28627/source/main.tex`).
- Scanned for `sorry` / `admit` / `axiom` / `native_decide` outside comments in
  AUDIT (101 files), `Audit/GidneyEkera2021` (261), `Descent` (87), `Shor/EkeraHastad` (14),
  `Shor/Witness` (18), `QParamSpecPPM` (455), `QParamPPM` (52), `Compile/SysPasses` (6),
  `Framework` (4): **0 real uses**. (Whole tree: 6,369 `.lean` files, 83 token hits; the ones I
  inspected are `native_decide` in `FormalRV/QEC/...` surface-code files and `admit` used as an
  identifier in `Compile/QecDataCapacity.lean` — none is on the CainXu dependency path I read.)
- `#verify_clean` (`FormalRV/Verifier/ProofGate.lean:27`) is a build-time gate: it throws unless the
  named declaration depends only on `propext`, `Classical.choice`, `Quot.sound`. So a compiled
  `.olean` of a module containing `#verify_clean X` is evidence that `X` was accepted.
- Olean freshness (file mtimes only, no build): 100 of 101 AUDIT Lean files have an `.olean` newer
  than the source, and all were built after the stage folders' last change (stages 2026-10-01
  18:49; `PrintedSpec.olean` 10-02 05:13, `EndToEnd.olean` 05:12, `PaperPointRequires.olean` 05:12,
  `Top/Semantic.olean` 04:30, `ResourceProof.olean` 05:09). **One stale file**:
  `AUDIT/Semantic/Arithmetic/QCLA/QclaBands.lean` (source edited 10-02 08:41, olean 10-01 21:57) —
  its current text is not known to compile.
- I did not rebuild anything, so "PROVED" below means: source has no `sorry`, is gated by
  `#verify_clean`, and a newer olean exists. I did not open each of the 58 per-gadget row proofs;
  the per-gadget claim rests on the top theorem consuming them plus the README.

## 1. What the audited program is, relative to the paper

The paper gives three RSA-2048 architectures:

| Architecture | Circuit the paper uses | Paper quote |
|---|---|---|
| space-efficient, balanced | Gidney 2025 (residue arithmetic, 33-bit adders, ~6 address bits) | main.tex:218 "The space-efficient and balanced architectures use the \lpmemlarge\ memory and the circuit in Ref.~\cite{gidney2025how}, whereas the time-efficient architecture uses the circuit in Ref.~\cite{gidney2019how}." |
| time-efficient (97 d, 102,000 qubits, P = 1,160) | Gidney–Ekerå 2019 with ripple-carry replaced by Draper carry-lookahead | main.tex:751 "we consider replacing linear-depth ripple-carry addition ... with logarithmic-depth quantum carry-lookahead addition"; main.tex:755 "Our goal is not to specify concrete circuits or instruction sets, but to provide an approximate resource estimate" |

`AUDIT/CainXu2026.prog` (58 gadgets + main) is **our reconstruction of the time-efficient circuit**:
GE2021-style windowed coset modular exponentiation, with a Draper QCLA in-place adder
(`qclaInPlace`, `qclaRunwayAddC`) and Ekerå–Håstad readout with Ekerå's A.2 offset reduction.
The paper prints no circuit, no padding, no window sizes and no Toffoli count for this architecture,
so every logical number below is ours, not a paper number being checked. The balanced/space-efficient
headline (≈11,000–13,255 qubits, Gidney 2025 circuit, ≤ 1,480 logical qubits) is **not** what this
`.prog` models.

## 2. Top theorems (plain language, file:line, hypotheses)

### 2.1 Source semantics — `CxTop.cx_top_semantic`
`AUDIT/Semantic/FullState/Top/Semantic.lean:50`.

For every context meeting the parsed top `requires`, the parsed program elaborates (at fuel
`fuel + 6(wExp+wMul) + 48`) to a command `B` on `dim` wires with `SemanticAt sTop … B`: from
`|0⟩^dim`, the five named work regions end in `|0⟩` and
`Pr[ ehRecoverable(…) ] ≥ 1 − ehTail(ehM, ehL, ehA, ehR0) − 1/2^ehB`.

Hypotheses: `hv`, `hargs` (context and environment bind the same naturals), `hrecord` (record base
= quantum width), the two lookup tables `T`, `Tbar` bound in both environments, and `hreq` (the
parsed `requires`). No noise, no synthesis: this is the **ideal** program with exact rotations.

The `requires` (`AUDIT/CainXu2026.prog/main.spec.prog`) carries the algorithmic assumptions as
executable clauses, among them: `N*2^cm ≤ 2^bits`; padding budget
`4^(ehB+1)*(2*numMults*numWinMul) ≤ 2^cm`; table and phase-table contents for all indices;
the period guard `∀ t < 2^nA + ehD*(2^ehL − 1) . t = 0 ∨ g^t%N ≠ 1`; `N = p·q` with both factors
prime and `2(ehD + 2^ehM + 1) = p + q`; the layout predicate `cxLayout(…)`; and
**`gSep = bits ∧ pieceLen = bits`** (one full-width piece: no oblivious-runway segmentation).

### 2.2 The `requires` is satisfiable at RSA-2048 — `requires_holds`, `top_requires_holds`, `success_bound_at_point`
`AUDIT/Semantic/Validation/PaperPointRequires.lean:171,176,163`.

Point (`params`, lines 78–88): `bits = gSep = pieceLen = 2086`, `cm = 38`, `wExp = wMul = 5`,
`W = 2048`, `numMults = 606`, `numWinMul = 418`, `tSize = 1024`, `nA = 2026`, `ehM = 1023`,
`ehL = 1003`, `ehB = 8`, `ehA = 2^1030`, `ehR0 = 2^1006`, `ctrlWire = 57864`,
`dim = 57865 + recSlots`. `N` is the certified RSA-2048-**shaped** witness of
`FormalRV/Shor/Witness/RSA2048` ("it is not a particular RSA challenge modulus", line 26–27).
`success_bound_at_point`: `99/100 ≤ 1 − ehTail(1003, 1023, 2^1030, 2^1006) − 1/2^8`.
This 0.99 is the **exact part only**; it excludes `E` and `L` (§2.4).

`cm = 38` is our choice: "The paper states no padding; its RSA-2048 run reuses GE2021's circuit,
whose padding is ⌈lg(n²·n_e)⌉ + 4 = 38" (same file, lines 13–14;
`AUDIT/Semantic/Reports/CAINXU_EKERA_A2_SWITCH_2026_09_28.md`).

### 2.3 `.prog → .qppm` — `gadgets_are_the_compilation`, `program_is_the_compilation`, `artifact_meets_spec_e2e`
`AUDIT/Semantic/Compilation/ArtifactIsTheCompilation.lean:44,49` and `EndToEnd.lean:74`.

- All 58 gadget bodies and the program body of `CainXu2026.qppm` are, after printer normalisation,
  the output of the Lean pass chain (`FormalRV/Descent/Passes`) on the parsed `.prog`; checked in
  the kernel (`qppm_kernel_rfl`), so the OCaml compiler is not trusted for this artifact.
- `gadgets_no_reuse`, `program_no_reuse`: no ancilla site prepared twice, no record written twice.
- `artifact_meets_spec_e2e`: at every parameter point meeting `requires`, under the certified
  Clifford+T policy, the artifact's channel is within `ε ≤ Σ ctEps` (≤ 2·10⁻⁹ per synthesis request)
  of a state meeting the source row. No admission or synthesis hypothesis; admission is from the
  58 gadget contracts (`Admission/*.lean`).
- Remaining hypotheses: the row's own, plus the machine layout
  `ctrlWire + 1 + recSlots ≤ D ≤ ab`, `ab + Bmax ≤ mb`, `mb + Rmax ≤ ma < dim`, and the conclusion
  is conditional on the footprint fitting (`sites ≤ Bmax`, `r ≤ Rmax`). The footprint is proved to
  be computable at some fuel but **its value at RSA-2048 is not evaluated**.

### 2.4 Printed spec with errors — `artifact_meets_printed_spec`, `success_probability_value`
`AUDIT/Semantic/Compilation/PrintedSpec.lean:232, 355` (11 `#verify_clean` in the file).

For every realisation `N` of the artifact on a machine meeting the file's `noise` block
(`NoisyGround`), the row printed in `CainXu2026.qppm` holds:
`ensures … within ||Tr_anc(.)||_1 <= E + ((1+pL)^(N_L)·(1+pT)^(N_T) − 1)` and
`Pr[ ehRecoverable ] ≥ (1 − ehTail − 1/2^ehB) − E − L`.

Explicit hypotheses (these are the named gaps):

| Hypothesis | Meaning | Status |
|---|---|---|
| `hsyn : ctDepthEps k ≤ synthEps[k]` | the context's synthesis-error table dominates the certified Clifford+T error per depth | table is an input; `E` is **not evaluated at the CainXu paper point** in this audit (I found no theorem; 1.81e-4 is quoted for GE2021 only, in `docs/maintenance/PROG_TO_QPPM_HANDOFF_2026-10-02.md`) |
| `hwL`, `hwT` | `synthBits[d]`, `tSynth[d]` dominate the policy's logical steps / magic states per depth | inputs |
| `NoisyGround ns …`, `ns.Nonneg` | every `measure` / `prepare |Y+>` errs ≤ `pL` and every `prepare |T>`, `prepare |CCZ>` errs ≤ `pT` in trace norm on the whole machine | **hypothesis**: rates are free parameters; nothing ties them to LP24/BB18/cultivation data |
| `hfuel` | the program instantiates at some fuel ≤ F+6 | hypothesis (not discharged at the paper point) |
| layout `hdata hD hA hR hM`, and `sites ≤ Bmax`, `r ≤ Rmax` | machine regions | hypothesis |
| `hreq` | parsed `requires` | discharged at RSA-2048 by §2.2 |

Kernel-checked side facts: `noise_tables`, `noise_program` (`PrintedSpec.lean:174,182`): the
printed count functions `NL_g`, `NT_g` for **every one of the 58 gadgets**, and `N_L`, `N_T` for the
program, are the ones rendered from the artifact; `program_requests`
(`:104`): the instantiated artifact has exactly `windowCount (nA+ehL) 1 nA` synthesis requests.

### 2.5 Logical resource column — `cainxu2026_R_count_at`, `cainxu2026_R_count_parsed_holds`, `cainxu2026_column_is_satisfiable`
`AUDIT/Resource/Logical/Gadgets/Program.lean:1529, 1754, 2269`; ledger in `Status.lean:30–150`.

- **Spec half, general**: at any context binding the 14 names and arbitrary tables, the parsed
  `resource` block reads to the closed form `cxTopCost` (`Program.lean:1502`) on five keys
  (`toffoli`, `t`, `clifford`, `rot`, `meas`).
- **Circuit half ("weld"), toy points only**: the elaborated program is priced by `rfl` and agrees
  with the line at `bits=3, cm=2, N=3, …` (a point that *violates* the `requires`,
  `cainxu2026_point_violates_its_own_requires`, `Program.lean:1804`) and at the admissible toy point
  `bits=4, N=9, wExp=1, wMul=2, numMults=3, numWinMul=2, nA=3`. Status.lean:37–42: "It is NOT
  ∀-quantified in the program's parameters … peeling them SYMBOLICALLY is exactly §20's fourteen
  missing pricing lemmas. Those fourteen are still missing."
- `depth`, `width`, `ops`, `qubits`: **not proved**. `ResourceProof.lean:33–36`: "`specCostOK`
  constrains only the first five … this file does NOT prove the depth, width, ops or qubit columns."

## 3. Gadget spec counts (measured from the stage folder and the Lean sources)

`CainXu2026.prog/sources`: 119 entries = header + 58 gadget bodies + 58 gadget specs + main + main spec.
All 58 gadget specs are non-empty and have `requires/assumes/ensures/outcomes`.

| Obligation | Proved | Total | Basis |
|---|---:|---:|---|
| Semantic full-state rows (gadgets) | 58 | 58 | `AUDIT/Semantic/FullState/README.md` ("Every authored spec … is proved as a full-state row"); consumed by `cx_top_semantic`; not individually re-opened by me |
| Semantic row (program) | 1 | 1 | `cx_top_semantic` |
| `.prog→.qppm` body = pass-chain output | 58 + 1 | 58 + 1 | `artifact_gadget_count : … = 58`, kernel `rfl` |
| Admission contracts | 58 | 58 | `Admission/*.lean` (`libK`, `main_admitted`); uncalled gadgets have precondition `False` |
| `.qppm` noise counts `NL_g`, `NT_g` | 58 + 1 | 58 + 1 | `noise_tables`, `noise_program` |
| `.prog` resource column, ∀ in the gadget's arguments (5 of 9 keys) | 27 | 49 gadgets that declare `resource` | counted `*_R_count_parsed_holds`: 28 theorems = 27 gadgets + program |
| `.prog` resource column, program | toy points only | 1 | §2.5 |

The 22 gadget resource columns with **no** welded theorem (measured by script): `qclaPLevel`,
`qclaGLevel`, `qclaCLevel`, `qclaPRounds`, `qclaPRoundsInv`, `qclaGRounds`, `qclaGRoundsInv`,
`qclaCRounds`, `qclaCRoundsInv` (these have `*_elab_cost` pricing lemmas but no column theorem;
Status.lean §10 item 4 says they shipped with no spec by design — that text is stale, they now
declare `resource`), and the whole lookup / mod-exp / readout tier: `unaryQROMSegCoh`,
`powerProduct`, `powerProductRelease`, `maskedPhaseFlips`, `cxPhaseFixup`, `cxUnlookup`,
`cxLaRunwayAt`, `cxLaAt`, `cxMultiplyAdd`, `cxMultiplication`, `cxModExp`, `cxIQFTRead`, `cxIQFT`.
The unproved tier is exactly the path that carries >99.8 % of the Toffoli count (the
lookup-addition chain, §4). Nine further gadgets declare no `resource` clause.

Stale counts found: `Status.lean:33` says "PROVED (28 of 28)", `ResourceProof.lean:72` says
"thirty-three"; the source today has 28 `*_R_count_parsed_holds`.

## 4. Logical resource numbers at the RSA-2048 point (ours, evaluated from the proved closed form)

Evaluated by a small Python script from the `.prog` `define`s (`CainXu2026.prog/CainXu2026.prog`
lines 59–166) at the §2.2 point. **Status: MODEL-level arithmetic on a formula whose spec half is
proved in general and whose circuit half is proved only at toy points.**

| Quantity | Value | Formula |
|---|---:|---|
| `ipToff(2086, 11)` — one in-place QCLA | 20,758 | `10n − 6·wgt(n−1) − 6·ilog2(n−1) − 12` |
| `toffLookupAdd(10, …)` | 21,833 | `(2^10 − 1) + 20,758 + 2·toffPP(5)`; adder 95.1 %, QROM 4.7 % |
| lookup-additions `2·numMults·numWinMul` | 506,616 | |
| `toffLaChain` | 11,060,947,128 | |
| `2·toffCosetPrep(2086, 38)` | 17,731,000 | `2·2b(cm+b+1)` |
| **total Toffoli** | **11,078,678,128 ≈ 1.108e10** | `cxTopToffN` (`Program.lean:1491`) |
| `rot` (non-Clifford-T rotations of the bit-serial IQFT) | 5,101,602 | `Σ p<nA+ehL rotIdealRead(1,nA,p)` |
| `meas` in the chain | 1,582,161,768 | `measLaChain` |
| `recSlots` (classical records) | 1,582,168,970 | |
| quantum wires `ctrlWire + 1` | **57,865** | `PaperPointRequires.params`; "the tightest the `requires` allows with disjoint registers" |

Wire layout at the point (differences of the bases in `params`): two product registers of 4,173
(= `regWidth` = 2·2086+1) each; QCLA ancilla zone 4,173; **address zones 35,112 = 418 × 84**
(one `zoneStride(5,5) = 84`-wire zone per multiplication window); accumulator 2,086; addend 2,087;
exponent 3,030; a second 3,030 band; 1 control.

Comparison (paper side is thin, by the authors' own statement):

| | ours (proved/evaluated) | reference | note |
|---|---:|---:|---|
| Toffoli count | 1.108e10 | GE2019: `0.3n³ + 0.0005n³ lg n` ≈ 2.6e9 at n = 2048 (`Library/1905.09749/source/main.tex:78`) | ×4.2, almost all from QCLA costing ≈10n Toffoli per addition; the paper never states the QCLA Toffoli count, it uses a depth ratio as a "proxy" (main.tex:751, 780) |
| logical qubits | 57,865 | paper rule: GE2019's count + `n − 2 log n` (main.tex:774) ≈ 6,189 + 2,026 ≈ 8.2k | ×7; 35,112 of ours are per-window address zones |
| Toffoli depth / layers | **not proved** (`depth` key is `True`) | paper: "≈ 4 log(n) parallel layers" per adder (main.tex:760) | the quantity the 97-day claim rests on has no theorem on our side |

Attribution of the two ratios: the QCLA Toffoli inflation is a consequence of the authors' stated
construction that the paper does not count (AUTHOR omission, quantified by OUR program); the
57,865-wire layout is OURS (a layout choice of our `.prog`; the paper's rule gives ≈ 8.2k).

## 5. Layer coverage for this paper

| Link | Artifact | Lean status for CainXu2026 | Evidence |
|---|---|---|---|
| `.prog` semantics (ideal) | `CainXu2026.prog` | PROVED, all parameter points meeting `requires`; non-vacuous at RSA-2048 | §2.1, §2.2 |
| `.prog → .qppm` | `CainXu2026.qppm` | PROVED (kernel equality with the pass chain; e2e; printed spec) | §2.3, §2.4 |
| logical counts on `.prog` | resource columns | PARTIAL: 27/49 gadget columns; program at toy points; 5 of 9 keys | §2.5, §3 |
| logical counts on `.qppm` | `noise` block `N_L`, `N_T` | PROVED parametric upper counts, 7 `|T>` and 56 logical steps per CCX | `CainXu2026.qppm/CainXu2026.qppm:9–10`, `noise_tables` |
| PBC passes M1–M4 | `CainXu2026Kernel.qppm` | **NOT PROVED.** Scratch passes (`compiler/_scratch/qopt`); checked by a Python simulation, 24/24 random runs, 10 mutants fail | `AUDIT/Resource/System/README.md` |
| `.qppm → .qec` (R1) | `CainXu2026Kernel.qec` | **NOT PROVED** for this artifact; produced by the scratch fork `prepqec_pbc17.exe` with 15 feature flags; no Lean file references `CainXu2026Kernel` (grep: 0 hits) | same README |
| `.qec → .sysprog` (R2) | `CainXu2026Kernel.sysprog` | **NOT PROVED**; "R2 output, not the staged chain's"; six general `Compile/SysPasses` modules exist but nothing is instantiated for a paper | `docs/maintenance/QEC_TO_SYS_FORMALIZATION_HANDOFF_2026-10-02.md` |
| VM | `CainXu2026.vm.json` | count-only: "it does not check them against the machine's capacities" | System README |
| whole-program `.qec` / `.sysprog` | none | do not exist (old ones deleted, predate the current `.qppm`) | System README "Not in this folder" |
| physical qubits / runtime theorem | none | no Lean statement | — |
| noise | `noise` block | rates are hypotheses; printed `L` is vacuous at this scale | §6 |

Two consequences worth stating plainly:

1. The proved chain ends at `CainXu2026.qppm`. The 186.9 s per lookup-addition / 1,091 d figure
   comes from a **different** `.qppm` (`CainXu2026Kernel.qppm`, one `cxLaAt`, after unproved PBC
   passes) through two unproved scratch-fork compilers and a count-only VM.
2. The proved `.qppm` teleports **`|T>` states (7 per Toffoli)**; the paper's instruction set is
   `|CCZ>` states (main.tex:198 "we generate $\ccz$ resource states to directly perform Toffoli
   gates"). The CCZ protocol exists only in the unproved M4 kernel.

## 6. The printed logical-error term is sound but vacuous at RSA-2048

`N_T ≥ 7 × 1.108e10 ≈ 7.8e10` and `N_L ≥ 56 × 1.108e10 ≈ 6.2e11` from the CCX gates alone
(`NL_qclaInitG = Σ k<n . 56`, `NT_qclaInitG = Σ k<n . 7`). With the paper's own rates
(block error "≲ 10^{-11}" per cycle, main.tex:370; CCZ "≲ 10^{-10}", main.tex:198)
`pL·N_L ≳ 6` and `pT·N_T ≳ 7`, so `(1+pL)^N_L (1+pT)^N_T − 1 > 1` and the bound says nothing.
`docs/maintenance/PROG_TO_QPPM_HANDOFF_2026-10-02.md`: "The logical-error term `L` printed today is
sound but vacuous … `N_L ≈ 10¹³`." The replacement (`Descent/Passes/LocationNoise.lean`) is proved
as mathematics but is not what the artifact prints. So **no non-vacuous end-to-end success
probability is proved**: only the ideal 0.99 (§2.2) minus an unevaluated `E`.

MODEL-level remark, not a theorem: even counting one CCZ per Toffoli, 1.108e10 × 1e-10 ≈ 1.1
expected magic-state faults for our QCLA program, against the paper's 90 % success target
(main.tex:224). The paper gives no Toffoli count for the time-efficient RSA circuit, so this cannot
be laid against a paper number.

## 7. Stated status in the maintenance docs vs. source

| Doc claim | Verified? |
|---|---|
| PROG_TO_QPPM_HANDOFF: "GE2021 and CainXu2026 are end to end … rebuilt green on 2026-10-02 at 05:26" | consistent: oleans 05:09–05:13, sources older; not rebuilt by me |
| same: `L` vacuous, `E ≈ 1.81e-4` for GE2021 | `L` consistent with the noise block; no CainXu `E` value found |
| same: production `progc` still calls the fused `Ppmc.to_ppm`, not `Passes.to_ppm` | not checked in OCaml; irrelevant to the Lean result because the artifact is compared with the Lean pass chain |
| QEC_TO_SYS_HANDOFF: `CainXu2026Kernel.sysprog` is R2 output; no artifact theorem; VM checks at the witness only | consistent with System README and the absence of Lean references |
| CONSOLIDATION_2026-09-29 lines 227, 266–267: CainXu `PrintedSpec`, `PaperPointRequires` green | consistent |
| `Status.lean` "28 of 28", `ResourceProof.lean` "thirty-three" | stale; measured 27 gadgets + program |

## 8. Completion percentage and its basis

Six obligations between the paper's physical claim and a proof, weighted equally:

| # | Obligation | Score | Basis |
|---|---|---:|---|
| a | ideal source semantics, all points, non-vacuous at RSA-2048 | 100 % | 59/59 rows |
| b | `.prog → .qppm` with explicit `E` and `L` | 85 % | proved; `L` vacuous, `E` unevaluated at the point, `|T>` not `|CCZ>` |
| c | logical resource counts | 50 % | 27/49 gadget columns, program at toy points, 5/9 keys; `.qppm` `N_T`,`N_L` proved |
| d | `.qppm → .qec` for the paper artifact | 0 % | scratch fork, no theorem, kernel only |
| e | `.qec → .sysprog` for the paper artifact | 5 % | general checker-soundness lemmas only |
| f | physical qubits / runtime / success at the paper point | 0 % | no statement; VM count-only |

**Overall ≈ 40 %** (240/600). Fully proved specs: 59/59 semantic rows; 27/49 gadget resource
columns plus the program column at two toy points. The upper half of the stack (`.prog`, `.qppm`)
is essentially closed; the lower half (`.qec`, `.sysprog`, machine) has no proof for this paper, and
the logical quantity the paper's 97-day claim rests on (Toffoli depth) has no theorem.
