# Handoff: finishing the Gidney-2025 program

Written 2026-07-26 by the agent that just finished the GE2021 side. GE2021 is structurally
complete against its paper and all four `Shor/Program` files build green; Gidney-2025 is now the
weaker of the two. This is what I'd tell you before you start.

---

## 0. The one rule that matters

**Cost agreement is not evidence of structural correctness.**

I matched Gidney-2025's Toffoli count to ~1.15× of the paper's own model across ~250 `#guard`s —
welds, resource comparisons, well-typedness — and the program still had its **exponent register
wired to nothing**. Hadamard-prepared, never read, then measured. A period-finding circuit with no
period, and every resource check passed, because *which wires an address register occupies changes
no gate count*.

Six defects surfaced this session. **Every one was zero-cost:**

| defect | why no cost check could see it |
|---|---|
| exponent register never read | address register position is free |
| half of `e1` never consumed | ditto |
| both multiplication passes writing one register | alternating two registers costs the same as one |
| phaseup writing absolute wires 1,2,4,6… | moving a register changes no gate count |
| loop4's add/lookup ratio inverted vs the code | 2.5+1.5 and 1.5+2.5 cost nearly the same |
| loop1 vent clearing absent entirely | it is outside every row of the paper's tally table |

Several were hidden **behind passing welds**, because the repo object we welded to carried the same
defect. A weld proves two terms are equal; it says nothing about whether either is well-formed.

So: **guard data flow, not cost.** The four assertions that actually find things:

1. this register is **read** by the thing that should read it
2. it is **not written** (or *is*, if that's the invariant — state which and why)
3. it **varies with the index that should drive it** (window `k` vs window `k+1` touch different wires)
4. it **moves when its base moves** (shift every base by 200; the footprint must shift by exactly 200)

(4) is the one that catches absolute-wire bugs, and it caught the biggest one.

---

## 1. The authority is the Python, not the paper's tables

`Library/2505.15917/source/assets/gen/detailed_example_code.py` (354 lines) **is** the circuit. Where
`tbl:subroutine-tallies` disagrees with it, **the code wins**. Three confirmed divergences:

| | table says | code says | source |
|---|---|---|---|
| loop2/unloop2 register width | constant `ℓ + len m` | **shrinks one bit per long-division step** | py:144-153 |
| loop4 ops per window | 1.5 additions, 2.5 lookups | **2.5 additions, 1.5 lookups** (columns swapped) | py:233-247 |
| loop3/unloop3 body address | `w₃` | **merged `2·w₃`** — `(Q_l1 << window3b) \| Q_l0` | py:190-193 |

The loop4 swap is provable, not a judgement call: unloop3's table row (2.5/1.5) matches *its* code
exactly, which is what makes loop4's inversion visible.

**The cost model is `main.tex:993 / 996 / 998`** — add `r−1`, lookup `2^a − a − 1`, phaseup `√(2^a)`.
⚠ Do **not** use main.tex:1204/1210: those are in the *physical-timing* section, the "63" there is
**lattice-surgery layers** (a depth), and the "64" is a rounded aside. I misread that twice.

`Gidney2025PaperCost.lean` reconstructs the model on the **code's** structure and reproduces all
seven rows of `assets/gen/logical-cost-table.tex` to ~2% (slightly better than the table's own
structure does). Trust that file; don't re-derive it.

---

## 2. Reuse these — they exist, are validated, and cost you nothing

### `phaseupPP` — do this first, it's the biggest single win

`GidneyPrograms.lean` now has the phaseup **as the paper builds it** (`main.tex:1455-1462`):
split the address into halves, expand each into its **power product** with ANDs, apply **masked
phase flips** (CZ, free), release by measurement.

```
powerProduct(k, addrBase, ppBase)          -- 2^k − k − 1 Toffoli
maskedPhaseFlips(kL, kH, ppLow, ppHigh, tOff)
powerProductRelease(k, ppBase)             -- measurement based, free
phaseupPP(n, addrBase, ppLow, ppHigh, tOff)
```

Cost `2·(2^(n/2) − n/2 − 1)` = **8 at n=6**, exactly the paper's quoted CCZ count and the constant
behind its `√(2^n)`.

**ROW5/6/7/9 still call the old `phaseup`**, which costs **42** at n=6 and — worse — whose
`grayWalkOneHot` tree uses **absolute** indices (`2i+1`, `2i+2`, root `parent=0`), so it reads and
clobbers whatever sits at wire 0 regardless of its `base`. Swapping ROW5/6/7/9 onto `phaseupPP`
fixes a wiring defect and removes ~half the remaining cost gap in one move.

Convention (every region a parameter — nothing absolute):
```
address [addrBase, addrBase+n)   L = low n//2, H = high n−n//2
L*      [ppLow,  ppLow  + 2^|L|)   entry S at ppBase + S, S read as a bitmask
H*      [ppHigh, ppHigh + 2^|H|)
```
Validated on small examples in `ProgramFuzz.lean` §4 — products correct for every input at
`k ∈ {1,2,3}`, address preserved, cost exact, fully re-basable, confined to its three regions.

⚠ I originally recorded the 42-vs-8 gap as "the paper quoting asymptotics with the constant
dropped." **That was wrong** — `2·(2^(n/2) − n/2 − 1)` is an exact count. The gap was ours.

### Language + checking infrastructure

| in `GateLang.lean` | |
|---|---|
| `Circ.callsWellFormed` / `GadgetEnv.wellFormed` / `badCalls` | arity checking |
| `Circ.wellTypedWithin` / `wireBound` / `wiresOutside` / `footprint` | wire bounds, tight-bound checks |
| `Circ.peval1` / `pevalAt` | inline calls, keep loops symbolic |
| `Circ.mz` / `mzRecord` / `cphaseC` | measured uncompute, recorded measurement, classically-controlled phase |
| `unaryQROMSeg` | segment-major QROM (`unaryQROM` is its `segLen := W` special case) |

| in `GidneyWeld.lean` | |
|---|---|
| `Instr.aliasFree` / `aliasingInstrs` | no gate names the same wire twice |
| `instrWireBound` | footprint from the emitted instructions, to cross-check the AST walk |

`ProgramFuzz.lean` has a deterministic-LCG corpus pattern: structural fuzz over random parameter
tuples, semantic fuzz over random inputs, **plus non-vacuity guards on the fuzz itself**. Copy it.

---

## 3. What's still missing in Gidney-2025

From `PAPER_MAP.md` §A, with sources. All are **zero-cost**, which is exactly why they survived.

| id | missing | source |
|---|---|---|
| **A3** | Output register initialised to a **superposition mask** over `[0, ⌈SN⌉)`, not `\|0⟩` | tex:457-460; py:24-28 (`scatter=True, scatter_range=1<<mask_bits`) |
| **A5** | The entire output register is **never measured** | tex:461-462 |
| **A12/A15** | `loop3`/`unloop3` **swap their two working registers** each iteration | py:204, py:299 |
| **A2** | EH needs **two** input registers (`x`, `y`), computing `g^x h^y`; we have one | tex:833-835 |
| — | ROW5/6/7/9 still on the old `phaseup` | §2 above |

**A3 is the one to take seriously.** Superposition masking is *the* reason the paper doesn't have to
uncompute the modular exponentiation — without it the algorithm isn't the paper's algorithm. It
costs zero Toffoli, so nothing in the resource layer will ever complain about its absence.

A12/A15: `loop3` does `Q_result, Q_helper = Q_helper, Q_result` per `j`. In a static circuit a swap
is a relabelling, so it appears as the two registers **trading roles by parity**. GE2021's
`gMultiplyAddRwLoaded` does exactly this — source/target selected by `(m + pass) % 2` — copy the
pattern, and copy its guard (pass 0 writes `w` and *not* `p`; consecutive multiplications differ).

---

## 4. Traps that cost me the most time

1. **`List.zip` truncates.** `Circ.substE` zips params against args, so a call with too few arguments
   silently shifts everything after the gap and leaves the tail unbound (reading as `0`). This
   produced a wrong circuit **four separate times** — an unbound `numMults` made a fold run zero
   iterations and report `.toff = 0`; an unbound `expWire` made `mzRecord` write wire 0.
   `callsWellFormed` covers gadget *bodies*; all four of mine were at `#guard` *call sites*.
   **Fix `instG`/`instP` in `Gidney2025Paper.lean` the way `GE2021Paper.lean` does** — it now
   refuses and prints `****ARITY****` with the offending gadget. Do this before anything else.

2. **A docstring `/-- … -/` cannot precede `#guard`** — syntax error. Use `-- …`. Cost me ~5 builds.

3. **Vacuous guards.** Two of mine passed by doing nothing: one placed the control *outside* the
   simulated register so the lookup never fired; one "verified" that `mz`-released wires end at
   zero — which `mz` guarantees whatever the circuit did. **Pair every cleanliness check with a
   non-vacuity check** that the circuit did something.

4. **Don't trust file-header docstrings.** Three times I found headers describing objects that had
   no `def` anywhere. `grep` for the definition.

5. **Builds are slow (~10 min for `Gidney2025Paper`).** Batch edits, and make patch scripts report
   misses per-replacement rather than `assert`ing out — an aborted script silently applies *nothing*
   and you'll diagnose the circuit instead of the script. That happened to me twice.

6. **When a weld breaks after you fix something, check whether the repo object shares the defect.**
   Mine did, twice (`loop3StartupBody`'s `ctrl=0`; `splitPhaseLookupSkeleton`'s absolute walk). The
   right move is a *deviation check* that pins the difference precisely — equal length, plus exact
   coincidence at `base = 0` — not reverting a correct fix to preserve a weld.

---

## 5. Suggested order

1. Arity-check `instG`/`instP` (trap 1) — cheap, and it will surface latent breakage immediately.
2. Swap ROW5/6/7/9 onto `phaseupPP`; re-measure. Expect a large drop plus a wiring fix.
3. A3 + A5 (mask + final measurement) — without these the program produces no usable output.
4. A12/A15 register swaps, copying GE2021's parity pattern and its guards.
5. A2 (second input register).
6. Re-derive the total and compare against `Gidney2025PaperCost.perShot`. **Every number currently in
   `Gidney2025Paper.lean` is stale** — re-measure, don't inherit.

Add a data-flow guard with each step (§0). That is what found everything.
