# 98_AUDIT — two adversarial passes over the transcription

Two auditors re-read `QParamSpec/` against the repo, **opening cited lines** rather than accepting
claims. Lens 1: *provenance and invention* — did each spec line come from a real requirement?
Lens 2: *syntax conformance and cross-column consistency*.

**Result: 15 invented specs, 12 provenance failures, 36 syntax violations, 6 coverage gaps.**

This file records all of it. Three defects are **fixed in place** and marked `AUDIT FIX` in the
`.prog` files; the rest are recorded because fixing them requires grammar changes or new proofs.

---

## §1 HARD DEFECTS — fixed in place

### 1.1 ⚠⚠ A SPEC LINE THAT WAS SIMPLY FALSE — `60_GE2021.prog`, `unaryQROMSegCoh`

```
  clean  q[addrBase, addrBase+d) returns |0>   -- NOT clean: PRESERVED, not zeroed
```

**The line asserts the opposite of its own comment, and the assertion is false.** A *coherent*
segmented QROM read exists precisely to leave the address superposition intact —
`andUncompute_preserves_the_branches` (`QROM/ReleaseDefect.lean:113+`) has every cross-branch
off-diagonal surviving with its phase. `returns |0>` claims the address band is projector-supported
on zero. The sibling `ge2021Unlookup` **in the same file** writes the identical situation correctly,
so the column contradicted itself.

**Fixed** to `not clean q[addrBase, addrBase+d) as |0>`. ⚠ Still the wrong shape: the band is
*borrowed-and-returned*, not dirty, and `clean` has no `returns unchanged` form.

### 1.2 TWO CONTRADICTORY `requires` FOR ONE GADGET — `01_primer.prog` vs `10_DJ.prog`

The primer gave `djOracle` `requires 0 < n and a < 2^n and n + 1 <= dim`, anchored to `dj_W` — but
`dj_W` is the **program's** `W` field, not a gadget contract. `a < 2^n` is consumed *exactly once*,
at the last step of the program's `S`; `oracle_eq_zprod` (`DJ.lean:2113`) takes only `c < dim` and
`∀ k < n, k < dim ∧ k ≠ c`. **Fixed** to `requires n + 1 <= dim`, matching `10_DJ.prog`.

### 1.3 ⚠ A UNIT I DROPPED — `gidneyAND`

The primer census returned **13** units; `01_primer.prog` carries **12**. I dropped `gidneyAND`
while hand-writing the file. It is not restored here, and that is deliberate: the auditor found its
resource line carried **a hard arithmetic error** — `clifford: 5` where the body
(`FormalRV/Core/GidneyAND.lean:50-61`) is `H, CNOT, T†, CNOT, T, CNOT, T†, CNOT, T, H, S` = **7**
Cliffords (2 H + 4 CNOT + 1 S) and 4 T. Its own provenance said "4 CNOT + 1 H + 1 S" = 6. *Three
different numbers for one gadget.* `t: 4` is shipped (`tGateCount_gidneyAND`); the Clifford count is
not, and cannot be — `Circ.Rz` is negative-angle-only, so T and S have no `Circ` constructor and
`costN?` cannot reach this circuit at all. Restoring the unit requires `clifford: refused`.

---

## §2 INVENTED SPECS — recorded, not fixed

"Invented" = the line does not come from a shipped obligation. Most are **disclosed derivations**
rather than fabrications, but under the owner's rule ("the spec must come from the requirement of a
real program") a definition-unfolding is not a requirement.

| where | what | scale |
|---|---|---|
| `50_Shor.prog` | numeric cost vectors with **no theorem about that gadget** — unfolded from `costN?`'s arms | **18 of 26 units** |
| `30_MeasAdder.prog` | `distinguishes` / `must fail at` derived from side conditions; the repo ships **no gadget-level N field** | **11 of 13 units** |
| `01_primer.prog` | same class, self-named as G18; `kickbackCX` and `deferMz` additionally assert `depth:` where **no depth theorem ships**, while the same file *refuses* `depth:` for four siblings on exactly that ground | 6 units |
| `60_GE2021.prog` | `hadamards` and `holdCtrl` assert `depth: 1` / `width: n`, contradicting the column's own gaps entry *"NO DEPTH OR WIDTH EXISTS FOR GE2021, ANYWHERE"* | 2 units |
| `60_GE2021.prog` | `holdCtrl`'s `requires ∀ i < 901. ctrl != i -> ctrl = ctrl` is **content-free by construction** — the exact defect class this column censuses elsewhere | 1 unit |

★ **The Shor and MeasAdder rows are the deliverable's single most repeated weakness**, and the fix
is cheap: mark derived keys **on the line**, not only in provenance, so they are countable at a
glance.

---

## §3 PROVENANCE FAILURES

- **`60_GE2021.prog` stage 2 and stage 3 `ensures` are anchored to DOCSTRINGS, not declarations.**
  `GE2021SpecBackbone.lean:218-220` and `:238-249` are `**SPEC.**` prose paragraphs. The only Props
  those stages have are a wire-list equality and `meas = 0` — and the backbone says explicitly at
  `:653-658` that the semantic halves are *"the remaining work … deliberately NOT bundled here yet"*.
  Both should be `ensures refused`.
- **`50_Shor.prog`'s `clean` lines are a FOURTH cleanliness spelling.** `shor_A` is not projector
  support — it is a claim about **diagonal entries** under a big-endian index decoder (`wireBitAt`).
  For a genuine density the two coincide by PSD-ness, but no bridge is written and `shor_A` never
  assumes PSD-ness. `99_GAPS.md` §6 censuses two spellings and missed that Shor uses neither.
- **`01_primer.prog`'s `mz` refuses `ensures` for using the `nd_eval` rail, then backs its `clean`
  line with that same rail** (`mz_clean_nd`). Internally inconsistent.
- **`60_GE2021.prog`'s `gRunwayAdd` inlines `runwayPieceBase`**, collapsing the span clause to
  `2*pieceLen < 2*pieceLen + 1` — a tautology. The source's own docstring points at
  `SpecContentTest` "for why the stride statement alone is content-free".

---

## §4 SYNTAX VIOLATIONS — the grammar changes these force

Every one is a construct a transcriber **needed and invented**, which is the strongest possible
evidence for a grammar addition:

| invented construct | units | verdict |
|---|---|---|
| `clean … refused because …` | 6 G25 + 6 Shor | ★ **already ruled mandatory** (`99_GAPS.md` §2.1) |
| `distinguishes/must fail at … refused because …` | **~20** across 4 columns | ★ **add — the N lines have no refusal form at all** |
| `MIX <band> of {{…}}` (and `½·{{…}} + ½·{{…}}`) | 7 MeasAdder | the ket layer has no mixture constructor; `{{ }}` is `pureVec` |
| `ops:` resource key | **all 13** MeasAdder units | `measAdder_R_depth`'s third conjunct is a genuinely independent measurement |
| `q[…] returns |0> as channel`, trailing `forall i < n` in `clean` | 6 MeasAdder | A is stated twice (per-branch and per-density); the grammar has one form |
| `cite …` used as a **writer** inside a ket | 3 Lookup | `cite` is an SExpr/SProp leaf; the QROM target writer is strided and XOR-relative |
| two-band `Pr[cite Pred(c[b1], c[b2], …)]` | 2 GE2021 | `EHGoodPair` is over a *pair* of frequency bands |
| `assumes <assert> and <sprop>` | 6 MeasAdder | conjoins an assertion with a proposition |

---

## §5 COVERAGE GAPS

- **GE2021 self-declares 8 unspecified units** (`gExpWindowPrep`, the flat non-runway chain, the
  loaded flat chain, `powerProductRelease`, ~20 leaf arithmetic cells). "Covered transitively" is
  not a transcription.
- **Gidney 2025: 46 gadgets reachable, backbone specified 8, census covers 26.** Narrowed, not
  closed. `gidneyMeasInteriorRev`/`gidneyMeasFirstRev`'s carry releases are still Z-basis — a live,
  separately-recorded defect.
- **No unit anywhere emits the X5 weld or the X3 `(opSupports …).isSome` conjunct as a surface
  item.** Both are real conjuncts of shipped depth fields (`dj_R_depth`, `lookupRdepth`,
  `measAdder_R_depth`). ⇒ **The deliverable teaches neither of the two guards that keep a depth line
  from being refusal-satisfiable** — which is exactly the vacuity this design exists to block.
- **Lookup has no release-cell unit** even though the entire refutation of `lookup_S` lives there;
  MeasAdder correctly promoted its release to a full unit for the same structural reason.
- **DJ has no `mzInto` readout unit**, so the column's two most interesting resource facts (the
  `4n+2+p → 3n+2+p` migration and the `meas: n` vs `2n Com.meas` divergence) survive only as
  commentary.

---

## §6 WHAT THIS AUDIT CHANGES

1. **`99_GAPS.md` §2.1 is upgraded**: `clean refused` and *N-line refusals* are now both blocked by
   ~26 units between them, not 6.
2. **A new gap**: a **fourth** cleanliness spelling (Shor's diagonal-weight form), with no PSD
   bridge.
3. **A new discipline for the deliverable**: derived keys must be marked **on the line**. 18 Shor
   units and 11 MeasAdder units currently carry unmarked derivations, and §1.3 shows a derivation
   can be silently *wrong*.
4. **A caution about this folder's own status.** `QParamSpec/` is a requirement set, not a verified
   artifact. One line was false, one gadget was dropped, one gadget's arithmetic was wrong three
   ways, and two GE2021 stages cite docstrings as if they were theorems. Treat every unmarked
   number as unverified until it names a theorem.
