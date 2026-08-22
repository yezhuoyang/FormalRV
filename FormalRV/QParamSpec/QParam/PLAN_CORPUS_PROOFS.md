# CORPUS PROOF PLAN — every gadget spec in `FormalRV/QParamSpec/QParam/`, bound and proved

**Scope, as set by the owner 2026-08-22:** the five exercise corpora — `01_primer`, `10_DJ`,
`20_Grover`, `30_MeasAdder`, `40_Lookup`, `50_Shor`. The two Gidney corpora (`60_GE2021`,
`70_Gidney2025`) are **out of scope for this pass**.

**The law for every row below.** A row is DONE only when the Lean obligation *is* the parse of the
block named here — a `qparmspec_def` constant read out of this file — and the theorem discharging it
is `#verify_clean` with no `sorry` and no new axiom. A theorem that proves the same mathematics
beside the block does **not** close the row.

## Starting state, measured 2026-08-22

* All six files **parse**: 75 blocks (63 unique; `10_DJ` inherits `01_primer`'s 12 through `use`).
* Every block has `assumes`, `ensures`, a `resource` line and a resolved `qWidth`.
* **Zero blocks are bound to Lean.** `grep qparmspec_def … QParam/` returns one docstring and no
  call site. The corpus has never been read by a proof.

⇒ The 63 rows below are all open. Nothing here duplicates the shipped `Exercise/programs/` work,
which is a *different* corpus with different (weaker) spec text.

## Order of work, and why

1. **`01_primer` (12)** — the shared vocabulary. `10_DJ` `use`s it, and `MAJ`/`qubitSwap`/`nparH`
   recur verbatim in `50_Shor`. Proving these first is the largest reuse in the file set.
2. **`10_DJ` (1 new)** — `dj` only; its other 12 are `01_primer`'s.
3. **`20_Grover` (8)**, **`30_MeasAdder` (13)**, **`40_Lookup` (3)**.
4. **`50_Shor` (26)** — last, and the one with a known defect (§Defects).

Within a file: leaf cells before composites, so each composite's `ensures` can be chained by
`SpecTriple.seq` / `.seqWriter` rather than re-proved.

## §Defects — found while planning, fix before proving the affected rows

**D1. `modMulMCP` / `modMulInPlace` width is 3 qubits short of the proved instance.**
`50_Shor.prog:101,120` both declare `q: 4*bits + 3`. The in-tree proof
`modMultInPlaceShor_MultiplyCircuitProperty`
(`FormalRV/Arithmetic/ModMult/ShorOracle/Correctness.lean:89`) concludes at
`multBits + adder_n_qubits (bits+1) + 1`, and `adder_n_qubits n = 3n+2`, giving
`multBits + 3*bits + 6` — at `multBits = bits` that is `4*bits + 6`. Measured deltas: bits=4 → 22 vs
19; bits=8 → 38 vs 35; bits=16 → 70 vs 67. **+3 at every width.** No admissible `multBits` closes
it: matching needs `multBits = bits − 3`, but the theorem also needs `N ≤ 2^multBits` while the
block only gives `2*N ≤ 2^bits`, i.e. `N ≤ 2^(bits−1)`. A third number exists — the SQIR-faithful
budget `sqir_modmult_rev_anc n = 3n+11`, total `4n+11`.
⇒ **Undecided:** whether `4*bits+3` is an arithmetic slip in the source, or the corpus gadget is a
genuinely tighter construction than the proved one. Decidable from `encodeAdapter`/`swapAccMult`
band arithmetic. ⚠ This number propagates into every `resource` line in the file and into the
top-level `program` width, so it is fixed **once, deliberately**, not per row.

**D2. `modMulMCP` and `modMulInPlace` describe different layouts at the same declared width.**
`modMulMCP` puts data at `q[0,bits)`; `modMulInPlace` puts it at `q[(2*bits)+3, (3*bits)+3)` with
strided zero bands. `modMulMCP`'s body invokes `modMulInPlace` under `@ shift(bits)`, which lands
its top band exactly at the declared width with no room for D1's `+3`.

## The rows

Legend — `∀…` binders the block opens with; `A`/`E` assumes/ensures; `Rn` resource keys.

### `01_primer` — 12
| # | unit | binders | cols | status |
|---|---|---|---|---|
| 1 | `probe` | u, v | A E R9 | OPEN |
| 2 | `kickbackCX` | v | A E R8 | OPEN |
| 3 | `qubitSwap` | u, v | A E R8 | OPEN |
| 4 | `nparH` | — | A E R9 | OPEN |
| 5 | `hLayerCollapsed` | v | A E R9 | OPEN |
| 6 | `rzLadder` | — | A E R9 | OPEN |
| 7 | `rungCell` | u, v | A E R8 | OPEN |
| 8 | `MAJ` | u, v, w | A E R9 | OPEN |
| 9 | `deferMz` | v | A E R8 | OPEN |
| 10 | `mz` | — | A E R9 | OPEN |
| 11 | `gadgetPaper` | α | A E R6 | OPEN |
| 12 | `djOracle` | x | A E R8 | OPEN |

### `10_DJ` — 1 new
| 13 | `dj` | — | A E R9 | OPEN |

### `20_Grover` — 8
| 14 | `groverProgram` | — | A E R10 | OPEN |
| 15 | `groverIterate` | α | A E R9 | OPEN |
| 16 | `groverDiffusion` | α | A E R10 | OPEN |
| 17 | `groverOracle` | α | A E R10 | OPEN |
| 18 | `mcz` | α | A E R10 | OPEN ⚠ `mcz` has no matrix semantics (recorded blocker) |
| 19 | `andChain` | x, y | A E R10 | OPEN |
| 20 | `andChainRev` | x, y | A E R10 | OPEN |
| 21 | `groverStep` | α | A E R9 | OPEN |

### `30_MeasAdder` — 13
| 22 | `measAdder` | a, b | A E R10 | OPEN |
| 23 | `gidneyAddMeasured` | x | A E R10 | OPEN |
| 24 | `gidneyForward` | x | A E R10 | OPEN |
| 25 | `gidneyForwardProp` | x | A E R10 | OPEN |
| 26 | `gidneyInterior` | x | A E R10 | OPEN |
| 27 | `gidneyFirst` | x | A E R10 | OPEN |
| 28 | `gidneyLast` | x | A E R10 | OPEN |
| 29 | `finalCxCascade` | x | A E R10 | OPEN |
| 30 | `gidneyMeasReverse` | x | A E R10 | OPEN |
| 31 | `gidneyMeasLastRev` | x | A E R10 | OPEN |
| 32 | `gidneyMeasInteriorRev` | x | A E R10 | OPEN |
| 33 | `gidneyMeasFirstRev` | x | A E R10 | OPEN |
| 34 | `measANDNRelease` | x | A E R10 | OPEN |

### `40_Lookup` — 3
| 35 | `lookup` | y, α | A E R8 | OPEN |
| 36 | `unaryQROMCoh` | y, α | A E R8 | OPEN |
| 37 | `unaryQROMSegCoh` | y, u, α | A E R8 | OPEN |

### `50_Shor` — 26
| 38 | `shor` | r | A E R6 | OPEN |
| 39 | `nparH` | — | A E R9 | OPEN |
| 40 | `modMulMCP` | u | A E R6 | **BLOCKED on D1/D2** |
| 41 | `modMulInPlace` | u | A E R6 | **BLOCKED on D1/D2** |
| 42 | `modMulConst` | u, v | A E R6 | OPEN |
| 43 | `cAddModN` | u, d | A E R6 | OPEN |
| 44 | `condAdd` | u, f | A E R6 | OPEN |
| 45 | `adder` | u, v | A E R10 | OPEN |
| 46 | `majChain` | u, v | A E R10 | OPEN |
| 47 | `MAJ` | u, v, w | A E R9 | OPEN |
| 48 | `umaChainRev` | u, v | A E R10 | OPEN |
| 49 | `UMA` | u, v, w | A E R9 | OPEN |
| 50 | `compareConst` | u, f | A E R6 | OPEN |
| 51 | `condSub` | u, f | A E R6 | OPEN |
| 52 | `ctrlCompare` | u, f, d | A E R6 | OPEN |
| 53 | `qftInv` | x | A E R7 | OPEN |
| 54 | `swapW` | u, v | A E R8 | OPEN |
| 55 | `measurePhase` | x | A E R9 | OPEN |
| 56 | `qubitSwap` | u, v | A E R8 | OPEN |
| 57 | `revRegSwap` | u, v | A E R8 | OPEN |
| 58 | `encodeAdapter` | u, v | A E R8 | OPEN |
| 59 | `prepMasked` | u, f | A E R8 | OPEN |
| 60 | `prepConst` | u | A E R8 | OPEN |
| 61 | `swapAccMult` | u, v | A E R8 | OPEN |
| 62 | `majChainInv` | u, v | A E R9 | OPEN |
| 63 | `MAJinv` | u, v, w | A E R9 | OPEN |

## Machinery already proved and reusable (do not re-derive)

* `SpecTriple.seq`, `SpecTriple.seqWriter` — semantic composition (ket / band postconditions)
* `frame_of_commuting_replacement` — `{P} U {P}` from an operator identity `U·P = V·P`, `V·P = P·V`
* `foldl_useq_preserves` — per-cell band claim ⟹ whole `for`-loop fold
* `satisfiesWriter_of_support` — one-sided support ⟹ `satisfiesWriter`, **every** writer arm
* `padBand_singleton`, `writer_minus_one_is_minusProj` — the `|−⟩` weld
* `SpecCost.intro/.seq/.unrollAsc/.conseq/.seqAdd/.det` — the resource calculus
