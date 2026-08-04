# Paper → Program map

**Status date: 2026-07-26.** Every row cites the authoritative source line. Status is one of
`OK` (implemented and guarded), `PARTIAL` (present but structurally weaker than the source),
`MISSING` (not in the program at all), `WRONG` (present but does something else).

## Why this file exists

The exponent register was never read by either modexp. It was Hadamard-prepared and then measured
by the semi-classical IQFT, with nothing in between: the lookup addresses were fresh scratch
registers loaded from nothing. Neither circuit depended on its exponent, so neither had a period
to find — while every resource guard, every weld, and every well-typedness check passed, because
which wires an address register occupies changes no gate count.

That defect existed because the programs were built by matching **costs** against the papers, and
cost matching is blind to data flow. A resource count cannot tell you that a register is wired to
nothing. This map is the systematic replacement: an item-by-item walk of each paper's own
description of its algorithm, with the data flow written down, so an omission is visible as a
blank row rather than invisible as a matching number.

**Authority.** Gidney 2025 ships its circuit as
`Library/2505.15917/source/assets/gen/detailed_example_code.py` (354 lines) — that file is the
spec, and where the paper's `tbl:subroutine-tallies` disagrees with it, the code wins (three such
disagreements are recorded below). GE2021 ships only a cost model
(`Library/1905.09749/source/anc/estimate_costs.py`), no circuit, so its structure comes from
`main.tex` §"Our construction" and §"Construction summary".

---

## A. Gidney 2025 (arXiv:2505.15917)

### A.1 Algorithm skeleton (main.tex §"Approximate Period Finding", §"Ekerå-Håstad Period Finding")

| # | Paper requires | Source | Our object | Status |
|---|---|---|---|---|
| A1 | Input register `x` of `n/2 + ⌈n/(2s)⌉` qubits in uniform superposition | tex:833 | `hadamards [expBase, m]` | **PARTIAL** — one register of `m`, see A2 |
| A2 | Input register `y` of `⌈n/(2s)⌉` qubits in uniform superposition; period finding is against `g^x h^y` | tex:834-835 | — | **MISSING** — we have one exponent register, not two, and no `h^y` factor |
| A3 | Output register initialised to a **mask**: uniform superposition over `[0, ⌈SN⌉)`, not `|0⟩` | tex:457-460; py:24-28 (`scatter=True, scatter_range=1 << mask_bits`) | — | **MISSING** — this is *superposition masking*, the trick that makes uncomputing the modexp unnecessary. Without it the algorithm is not the paper's. |
| A4 | Add `f̃(x)` into the masked output register | tex:461 | the 8 rows | OK |
| A5 | **Measure the entire output register** | tex:461-462 | — | **MISSING** — `Q_result` is never measured |
| A6 | Measure `x` and `y` in the frequency basis | tex:836 | `scIQFT [expBase, m, expBase]` | **PARTIAL** — one register |
| A7 | Repeat `s+1` shots; classical lattice post-processing | tex:837-839 | — | out of scope (classical) |

### A.2 `approx_modexp` body — the eight rows

| # | Source | Our object | Status |
|---|---|---|---|
| A8 | `loop1`: `Q_dlog += table[Q_k]`, `Q_k = Q_exponent[j*w1:][:w1]` — a **slice** of the exponent | py:122-125 | ROW1, address `expBase + (k % W1)*w1` | OK — *was the exponent-wiring defect* |
| A9 | `loop2`: binary long division, register **shrinks one bit per step** | py:144-153 | ROW2, width `ell+lenm-(k % lenm)` | OK — table said constant width |
| A10 | `loop3` startup: `Q_result ^= table[Q_l]`, `Q_l = Q_dlog[:2*w3]` | py:181-183 | ROW3, address `2*w3` | OK |
| A11 | `loop3` body: address is **merged** `(Q_l1 << w3b) | Q_l0` | py:190-193 | ROW4, address `2*w3` | OK — table said `w3` |
| A12 | `loop3`: **`Q_result, Q_helper = Q_helper, Q_result`** register swap per `j` | py:204 | — | **MISSING** — the two working registers never alternate |
| A13 | `loop4`: 2.5 additions, 1.5 lookups, 1 phaseup per window | py:233-247 | ROW5 (5 adds/3 lookups per pair) | OK — table has the two columns **swapped** |
| A14 | `unloop3` body, two inner loops per `j` | py:273-321 | ROW6 | OK |
| A15 | `unloop3`: `Q_unresult, Q_helper = Q_helper, Q_unresult` swap | py:299 | — | **MISSING** — same as A12 |
| A16 | `unloop3` cleanup: `del_measure_x` + phase lookup | py:323-329 | ROW7 | OK |
| A17 | `unloop2`: inverse long division | py:332-354 | ROW8 | OK |
| A18 | Trailing `loop1` uncompute pass (`i = len(periods)`) | py:84-90 | the `+1` in `(|P|+1)·W1` | OK |
| A19 | `Q_dlog.del_by_equal_to(0)` | py:91 | stage (3), `mz` over `ell+lenm` | OK |
| A20 | Vent clear: `for j: qpu.z(loop1_vent[j, Q_k])` — a **phase lookup on the exponent window** | py:94-96 | ROW9 phaseups | OK — *was missing entirely* |
| A21 | stage (4) `forRange j < W1: Z (yBase + j)` | — | — | **WRONG** — a plain `Z` on an unrelated register; A20 supersedes it and it should be deleted |

---

## B. GE2021 (arXiv:1905.09749)

No circuit code is shipped; structure is from `main.tex`.

| # | Paper requires | Source | Our object | Status |
|---|---|---|---|---|
| B1 | **Two** registers: `p` ← `|1⟩` (accumulator) and `w` ← `|0⟩` (workspace), both in coset representation with carry runways | tex:1008-1010 | `cosetPrepFromZero` — **one** register, to coset of `k` | **PARTIAL** — one register, and to an arbitrary `k` rather than `1`; no workspace |
| B2 | Modular multiplication = `w += p·k mod N`; `p += w·(−k⁻¹) mod N`; **swap** | tex:519-521 | `gMultiplicationRwLoaded`, two passes | **PARTIAL** — two passes present (this is the `·2` in the cost model), but both use the **same** source and target; no alternation, no swap |
| B3 | Scaled addition = per `g_mul`-window lookup-addition into the target | tex:523-525 | `gMultiplyAddRwLoaded` | OK |
| B4 | Lookup address = exponent window ‖ multiplier window, both quantum (`2^(g_exp+g_mul)` rows) | estimate_costs.py:292 | `gLaRwAtLoaded` loads both | OK — *was the exponent-wiring defect* |
| B5 | Carry-runway adder: `piece_count` pieces of `piece_len = runway_sep + deviation_padding` | estimate_costs.py:164-165, 291 | `gRunwayAdd`, welded to `RunwayLayout.runwayAddKAt` | OK |
| B6 | Exponent qubits **introduced in groups of `g_exp`**, phased by measurements on *previous* groups, used as addresses, then **measured and discarded** (recycled) | tex:1012-1016, 530-534 | `hadamards [eBase, nExp]` up front; `scIQFT` at the end | **MISSING** — we keep a full `n_e`-qubit exponent register. Recycling is the paper's *qubit-count* result; without it the qubit claim does not hold |
| B7 | **Two** exponent registers `e1` (2m), `e2` (m); `f(e1,e2) = g^{e1} y^{-e2}` | tex:479-483 | one `eBase` | **MISSING** |
| B8 | Semi-classical QFT **interleaved** with the multiplications | tex:531-534 | `scIQFT` applied once at the end | **PARTIAL** — the gadget is genuine (`scStage` = classically-controlled phase rungs, H, measure) but it is not interleaved |
| B9 | **Measure the entire accumulator** at the end; decode the coset/runway representation **classically** | tex:1019-1021 | — | **MISSING** |
| B10 | Classical post-processing (lattice) | tex:1024-1026 | — | out of scope (classical) |

---

### B.1 The phaseup construction (applies to BOTH papers)

`main.tex:1455-1462` (Gidney 2025) gives the construction and with it the register convention:
split the address into low/high halves, expand each into its **power product** with AND gates, then
apply **masked phase flips** (CZ). A `k`-qubit power product costs `2^k - k - 1` ANDs, so a phaseup
costs `2*(2^(n/2) - n/2 - 1)` — **8 at `n = 6`**, exactly the paper's quoted CCZ count, and the
constant behind its `sqrt(2^n)`.

We had built `oneHotRead`/`grayWalkOneHot` instead: 42 at `n = 6`, and its tree indices (`2i+1`,
`2i+2`, root `parent = 0`) were **absolute**, so every phaseup read and clobbered whatever sat at
wire 0. `phaseupPP` replaces it — every region a parameter, validated on small examples
(`ProgramFuzz` §4). GE2021 is wired onto it; **Gidney 2025's ROW5/6/7/9 are not yet**.

⚠ I previously recorded the 42-vs-8 gap as "the paper quoting asymptotics with the constant
dropped". That was wrong: `2*(2^(n/2) - n/2 - 1)` is an exact count. The gap was ours.

## C. Summary

**Resource-wise both programs are close** (Gidney-2025 1.154×, GE2021 1.027× against each paper's
own model, AST-derived). **Structurally both are incomplete**, and the gaps are concentrated in
exactly the places a cost model cannot see:

- **the masked output register** (A3) and **the final measurement** (A5, B9) — these are what make
  the output *usable*; a Toffoli count is identical with or without them;
- **the working-register swap** (A12, A15, B2) — alternating two registers costs the same as
  reusing one;
- **exponent recycling** (B6) and **the second exponent register** (A2, B7) — a qubit-count and
  correctness matter, not a gate-count one.

**Method note.** Every one of these is invisible to resource counting, and every one of them was
invisible to the ~250 `#guard`s in this layer before this map was written. The lesson is the one
the exponent defect taught: *match data flow against the source, not just numbers.* Guards that
assert a register is **read**, is **not written**, and **varies with the index that should drive
it** are the ones that catch this class — see `GE2021Paper` §6c and `Gidney2025Paper` §5b.
