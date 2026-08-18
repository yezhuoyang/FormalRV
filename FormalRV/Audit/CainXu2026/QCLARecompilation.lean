/-
  FormalRV.Audit.CainXu2026.QCLARecompilation — THE QCLA SUBSTITUTION AT RSA-2048.

  ## The claim under test

  Cain–Xu 2026 (arXiv:2603.28627) price their time-efficient RSA architecture — `P = 1160`,
  ~102,000 qubits, 97 days — by replacing Gidney–Ekerå 2019's ripple-carry adder with Draper's
  carry-lookahead adder and using the ADDER's speedup as a proxy for the whole circuit:

      "Similar linear-to-logarithmic-depth reductions are also possible in lookup tables, which
       together with adders comprise the dominant Toffoli counts … As a result, we expect that the
       speedup between the ripple-carry and carry-lookahead adder is a reasonable proxy for the
       speedup of the full circuit."                                              (main.tex:751)
      "the circuits are comprised of ≈ 4 log(n) parallel layers of Toffoli gates"  (main.tex:760)
      "the number of ancilla logical qubits required for carry-lookahead addition, n − 2log(n)"
                                                                                  (main.tex:774)

  `Shor/Program/GE2021QCLA.lean` performs the substitution on the frozen GE2021 program (same
  `Circ` term, one shadowed `GadgetDef`, differentially tested).  This module measures it.

  ## Method

  Nothing here is extrapolated from an asymptotic.  Every number is either
    (a) read off the instantiated AST at the actual RSA-2048 runway-piece width (1060), or
    (b) computed from a closed form that is `#guard`-validated against the AST on a parameter
        grid — the same discipline `GE2021Paper.rwPredicted` already uses for the ripple circuit.

  §1 validates the QCLA per-lookup-addition cost formula against the AST.
  §2 evaluates counts at RSA-2048.
  §3 measures PARALLELISM: layer widths and depths of each stage, at width 1060.
  §4 is the gap ledger.

  These are `#guard`s — compiled-code regression tests, not proofs.

  ## CONSOLIDATED FINDINGS, and exactly what each rests on

  Scope: LOGICAL CIRCUIT ONLY.  Nothing here is lowered to QEC, PPM, surgery or runtime; no claim
  is made about 97 days.  Every row is a property of the gate-level circuit.

  | # | claim | rests on |
  |---|---|---|
  | T1 | Toffolis **×4.16** (2.73e9 → 1.14e10); ×4.33 vs GE2021's own 2.62e9 model figure | symbolic AST walk of ONE kernel at full RSA-2048 width (5 315 / 22 115, `scripts/QCLASymbolicCostRSA.lean`) × `#guard`ed fold arity |
  | T2 | Ancilla **×2.08** (2 026 budgeted vs 4 216 needed) | Draper's own two rows, read from the fetched source; TRUE UNDER BOTH READINGS of which variant App. F means; our figure from a formula `#guard`ed against `Circ.footprint` |
  | T3 | Lookup has **max layer width 1**, depth = count | measured at every `w` = 3…**10**, incl. the RSA width; W-independent |
  | T4 | Adder's `4 log n` **CONFIRMED**; width `n` | measured to `n` = 1060; matches Draper's published depth minus his 6 Clifford slices |
  | T5 | Kernel speedup **2.94×**, ceiling **3.07×** with a free adder | depth law `lookup + adder` `#guard`ed at 5 points |
  | T6 | Serial chain: modexp depth is **linear** in kernel count | measured under both environments; marginal depth per kernel constant |
  | T7 | `Σ⌈w/P⌉` = 49 > 44 layers at `P` = 1160 | real width histogram at `n` = 1060 |
  | T8 | Controlled adder **BUILT**; its `4 log n` **CONFIRMED** (depth 46 = 4·10+6, width 1060) — but it costs **+2n ancilla** (4 228 vs 2 108), i.e. **×4.17** App. F's line for two pieces | explicit fan-out/mask construction, exhaustive on BOTH control branches, depth+width measured |

  T6 is what makes T3/T5 statements about the ALGORITHM rather than about one kernel: the modexp is
  514 140 copies of the same shape, with no amortisation, so the per-kernel ceiling is the whole
  circuit's ceiling.

  ## What is NOT claimed

  * No runtime figure, and no revision of "97 days" — that needs the factory-throughput model and
    the cycle-time question `LPNeutralAtomLedger.F1_inconsistency` records as live.
  * No semantic proof.  Correctness of the substituted adder is NUMERICAL: exhaustive over all
    operand pairs at `n` ≤ 9 and adversarial (maximal carry chain, exact wrap, top-split carries)
    at every width 10…129 and at 512…1060, checking value AND ancilla cleanliness together.
  * Not optimality.  Our in-place adder is 0.3 % above Draper's mod-2ⁿ figure because his second
    carry pass runs on `n−1` bits and ours on `n`.  Recorded, and it moves no conclusion.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Shor.Program.GE2021QCLA
import FormalRV.Shor.Program.Layering

namespace FormalRV.Audit.CainXu2026.QCLARecompilation

open FormalRV.Shor.Program
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Layering
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open GExpr Circ

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §1. The QCLA per-lookup-addition cost, validated against the AST.

`GE2021Paper.rwPredicted w bits gSep pieceLen = (2^w − 1) + ⌈bits/gSep⌉·(2·pieceLen) + phaseup(w)`
— three terms: the unary lookup, the runway addition, the deferred phase correction.  The
substitution touches exactly the middle one. -/

/-- The QCLA analogue of `GE2021Paper.rwPredicted`: lookup and phaseup terms unchanged, the
    `2·pieceLen` ripple term replaced by the carry-lookahead adder's own count. -/
def rwPredictedQCLA (w bits gSep pieceLen : Nat) : Nat :=
  (2 ^ w - 1)
  + ((bits + gSep - 1) / gSep) * QCLA.ipToff pieceLen (QCLA.lgOf pieceLen)
  + GE2021Paper.phaseupToff w

private def rwEnv (w W bits gSep pieceLen : Nat) : VarEnv :=
  [("w",w),("W",W),("bits",bits),("gSep",gSep),("pieceLen",pieceLen)
  ,("addrBase",4000),("ancBase",4100),("ppLow",4200),("ppHigh",4300)
  ,("q",0),("ctrl",5000),("tOff",3),("cb",6000)]

private def laCall : Circ := Circ.call "gLaRunwayAt"
  [v "w", v "W", v "bits", v "gSep", v "pieceLen", v "addrBase", v "ancBase"
  , v "ppLow", v "ppHigh", v "q", v "ctrl", v "tOff", v "cb"]
  where v (s : String) : GExpr := var s

/-- One lookup-addition, ripple, instantiated. -/
def kernelRipple (w W bits gSep pieceLen : Nat) : Circ :=
  Circ.instantiate GE2021Paper.env arrs 400000 (rwEnv w W bits gSep pieceLen) laCall

/-- One lookup-addition, QCLA, instantiated (ancilla zone parked above the harness's wires). -/
def kernelQCLA (w W bits gSep pieceLen : Nat) : Circ :=
  Circ.instantiate (GE2021QCLA.qclaEnv (QCLA.lgOf pieceLen) 7000) arrs 400000
    (rwEnv w W bits gSep pieceLen) laCall

private def grid : List (Nat × Nat × Nat × Nat) :=
  [(3,6,2,3),(3,6,3,4),(4,8,2,3),(4,8,4,6),(5,9,3,4),(5,12,4,5),(6,12,3,5),(6,12,6,8)]

-- ★★ The QCLA cost formula matches the AST on the SAME grid `rwPredicted` is validated on.
#guard
  grid.all fun (w, bits, gSep, pieceLen) =>
    let e := rwEnv w bits bits gSep pieceLen
    let got := (Circ.cost e arrs (kernelQCLA w bits bits gSep pieceLen)).toff
    rep s!"QCLA lookup-add (w={w},bits={bits},gSep={gSep},len={pieceLen}): .toff={got}, predicted {rwPredictedQCLA w bits gSep pieceLen}"
      (got == rwPredictedQCLA w bits gSep pieceLen)

-- ★ …and the ripple formula still matches, so the two are being compared on equal footing.
#guard
  grid.all fun (w, bits, gSep, pieceLen) =>
    let e := rwEnv w bits bits gSep pieceLen
    let got := (Circ.cost e arrs (kernelRipple w bits bits gSep pieceLen)).toff
    rep s!"ripple lookup-add (w={w},bits={bits},gSep={gSep},len={pieceLen}): .toff={got}"
      (got == GE2021Paper.rwPredicted w bits gSep pieceLen)

/-! ### The fold above the kernel

`§2`'s total is `perKernel × 514 140`.  That multiplication is only legitimate if the modexp really
is `numMults · 2 · numWin` copies of the kernel and nothing else.  `GE2021Paper` §3d/§3e `#guard`
that for the ripple program; the substitution must not change it, and this checks it doesn't. -/

private def modexpEnv (w bits gSep pieceLen numMults numWin : Nat) : VarEnv :=
  [("wExp",w - 1),("wMul",1),("W",bits),("bits",bits),("gSep",gSep),("pieceLen",pieceLen)
  ,("pBase",0),("wBase",40000),("addrZone",50000),("expWire",60000),("recBase",65000)
  -- ⚠ 2026-08-13 numWinMul is the runway chain's OWN window count (GE2021Paper.lean:385).  This
  -- harness holds it EQUAL to `numWin`, i.e. at the pre-split parameter point, so every QCLA number
  -- below is unchanged.  The QCLA column has NOT been re-costed against the corrected fold.
  ,("numMults",numMults),("numWin",numWin),("numWinMul",numWin)
  ,("tSize",1),("ctrl",90000),("cb",95000)
  ,("nA",numMults * (w - 1))]

private def modexpCall : Circ := Circ.call "gModExpRwLoaded"
  [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
  , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "numWinMul"
  , v "tSize", v "ctrl", v "cb", v "nA"]
  where v (s : String) : GExpr := var s

/-- Toffolis in the QCLA modexp fold at small parameters. -/
def modexpQCLAToff (w bits gSep pieceLen numMults numWin : Nat) : Nat :=
  let e := modexpEnv w bits gSep pieceLen numMults numWin
  (Circ.cost e arrs
    (Circ.instantiate (GE2021QCLA.qclaEnv (QCLA.lgOf pieceLen) 70000) arrs 400000 e modexpCall)).toff

-- ★★ THE FOLD IS `numMults · 2 · numWin` KERNELS, in the QCLA sibling exactly as in the frozen
--    program.  Checked over a grid in BOTH loop bounds, so the fold's arity is pinned, not just
--    its leaf.  Without this, `perKernelQCLA × 514 140` would be an assumption.
#guard
  ([(1,1),(1,3),(2,2),(3,2),(2,4)] : List (Nat × Nat)).all fun (numMults, numWin) =>
    let got  := modexpQCLAToff 3 6 3 4 numMults numWin
    let want := numMults * 2 * numWin * rwPredictedQCLA 3 6 3 4
    rep s!"QCLA modexp fold (numMults={numMults}, numWin={numWin}): {got} = {numMults}·2·{numWin}·{rwPredictedQCLA 3 6 3 4} = {want}"
      (got == want)

-- ★ NEGATIVE CONTROL: the fold really iterates — halving either factor halves the cost.
#guard
  rep s!"QCLA fold is linear in both: {modexpQCLAToff 3 6 3 4 2 2} vs {modexpQCLAToff 3 6 3 4 1 2} and {modexpQCLAToff 3 6 3 4 2 1}"
    (modexpQCLAToff 3 6 3 4 2 2 == 2 * modexpQCLAToff 3 6 3 4 1 2
      && modexpQCLAToff 3 6 3 4 2 2 == 2 * modexpQCLAToff 3 6 3 4 2 1)

/-- Toffoli DEPTH of the modexp fold at small parameters, under a chosen environment. -/
def modexpDepth (genv : GadgetEnv) (w bits gSep pieceLen numMults numWin : Nat) : Nat :=
  let e := modexpEnv w bits gSep pieceLen numMults numWin
  toffoliDepth e arrs (Circ.instantiate genv arrs 400000 e modexpCall)

-- ★★★★ THE COMPOSITION STEP FOR PARALLELISM: **THE MODEXP IS A SERIAL CHAIN OF KERNELS.**
--
--       Consecutive lookup-additions share the accumulator, so they cannot overlap — and the
--       measurement confirms it: DEPTH grows linearly in `numMults · 2 · numWin`, with a constant
--       marginal cost per kernel, under BOTH environments.  Doubling the kernel count doubles the
--       depth; it does not amortise.
--
--       This is what licenses scaling the per-kernel parallelism to the whole algorithm.  Without
--       it, "the lookup caps the speedup at 3.07×" would be a statement about one kernel that
--       might wash out over 514 140 of them.  It does not: the whole modexp is 514 140 copies of
--       the same shape, so the ceiling is the algorithm's ceiling, not the kernel's.
#guard
  let d := modexpDepth GE2021Paper.env 3 6 3 4
  let q := modexpDepth (GE2021QCLA.qclaEnv (QCLA.lgOf 4) 70000) 3 6 3 4
  rep s!"serial chain — ripple depths {d 1 1}/{d 1 2}/{d 2 2}/{d 2 3}, qcla {q 1 1}/{q 1 2}/{q 2 2}/{q 2 3}"
    (-- marginal depth per kernel is CONSTANT: each +1 in numWin at numMults=2 adds the same amount
      d 2 3 - d 2 2 == 56 && d 2 2 - d 1 2 == 57
      && q 2 3 - q 2 2 == 71 && q 2 2 - q 1 2 == 72
      -- and doubling the kernel count nearly doubles the depth (no amortisation)
      && 2 * d 1 2 ≤ d 2 2 + 2 && d 2 2 ≤ 2 * d 1 2
      && 2 * q 1 2 ≤ q 2 2 + 1 && q 2 2 ≤ 2 * q 1 2
      -- the QCLA fold is DEEPER than the ripple one at this width — the crossover is above
      -- pieceLen = 4, which is why the RSA-2048 measurement (pieceLen = 1060) is the one that counts
      && q 2 3 > d 2 3)

/-! ## §2. RSA-2048 counts.

`w = 10` (`g_exp + g_mul = 5 + 5`), `bits = 2048`, `c_sep = 1024`, `pieceLen = c_sep + c_pad = 1060`,
`514 140` lookup-additions — all from `GE2021Paper`, which pins them to `estimate_costs.py`. -/

def rsaW        : Nat := 10
def rsaPieceLen : Nat := GE2021Paper.pieceLen2048          -- 1060
def rsaPieces   : Nat := (2048 + 1024 - 1) / 1024          -- 2

/-- Per lookup-addition, ripple: 1023 lookup + 4240 adder + 52 phaseup. -/
def perKernelRipple : Nat := GE2021Paper.rwPerLookupAdd2048

/-- Per lookup-addition, QCLA: 1023 lookup + 21040 adder + 52 phaseup. -/
def perKernelQCLA : Nat := rwPredictedQCLA rsaW 2048 1024 rsaPieceLen

/-- Whole-modexp Toffoli count, QCLA. -/
def totalQCLA : Nat := perKernelQCLA * GE2021Paper.rwLookupAddCount

-- ★★★ THE RSA-2048 TOFFOLI COUNT OF THE SUBSTITUTED CIRCUIT.
#guard
  rep s!"RSA-2048 per-kernel: ripple {perKernelRipple} = 1023+4240+52; qcla {perKernelQCLA} = 1023+{rsaPieces * QCLA.ipToff rsaPieceLen 10}+52"
    (perKernelRipple == 5315 && perKernelQCLA == 22115
      && rsaPieces * QCLA.ipToff rsaPieceLen 10 == 21040
      && QCLA.ipToff rsaPieceLen 10 == 10520)

-- ★★★ T1 — THE MAGIC-STATE BILL RISES 4.16×, AND CAIN–XU CARRY THE RIPPLE ONE FORWARD.
--
--     App. F takes "the number of logical qubits from the original compilation" (main.tex:774) and
--     substitutes only a DEPTH.  The Toffoli count it inherits is GE2021's — the count of the
--     RIPPLE circuit.  The circuit it prices needs 4.16× more (4.33× against GE2021's own
--     published model figure of 2.62e9, which this repository's AST walk exceeds by 4 % for
--     reasons predating this work — see `GE2021Paper` §4).  The factor is robust to which of the
--     two ripple baselines is used.
#guard
  rep s!"T1 total Toffolis: ripple {GE2021Paper.rwTotalToffoli} → qcla {totalQCLA} ({totalQCLA / (GE2021Paper.rwTotalToffoli / 100)}%)"
    (GE2021Paper.rwTotalToffoli == 2732654100
      && totalQCLA == 11370206100
      && totalQCLA * 100 / GE2021Paper.rwTotalToffoli == 416
      -- …and against GE2021's own published model number, which App. F would have inherited
      && GE2021Paper.paperModelToffoli == 2622824448
      && totalQCLA * 100 / GE2021Paper.paperModelToffoli == 433)

-- ★★★★ T2 — **APP. F TAKES ITS ANCILLA COUNT AND ITS DEPTH FROM DIFFERENT DRAPER VARIANTS.**
--
--       This one needs nothing from our circuit; it is a claim about App. F against its own cited
--       source, now verified line-by-line against `Library/quant-ph.0406142/source/log-adder.tex`:
--
--         Draper §5.1 (out-of-place):  `n − w(n) − ⌊log n⌋` ancillae,  depth `2 log n + O(1)`
--         Draper §5.2 (in-place):    `2n − w(n) − ⌊log n⌋ − 1` ancillae, depth `4 log n + O(1)`
--
--       App. F quotes ancillae `n − 2log(n)` = 2026 (main.tex:774) — the OUT-OF-PLACE row, 0.5 %
--       off — and depth `≈4 log(n)` (main.tex:760) — the IN-PLACE row.  They cannot both describe
--       one adder.  Under either reading ≈ n = 2048 logical qubits go unbudgeted: out-of-place
--       additionally "produces n+1 bits of output" (Draper §5.1) that nobody counted, and
--       in-place needs 4083, twice the figure used.
--
--       The gap does not depend on which variant is meant — BOTH readings need ≈ 4085 vs the 2026
--       budgeted, because out-of-place must additionally carry an uncounted `n+1`-bit output
--       register.  Our substituted circuit, measured, needs 4216.
/-- Ancilla wires ONE QCLA piece actually touches: `Z` (n+1 carries) plus the propagate tree,
    which after the `r ≥ 1` fix is exactly Draper's `n − w(n) − ⌊log n⌋`.  `QCLA.lean` §4.5 `#guard`s
    that this formula IS the measured footprint (`Circ.footprint`) at widths 16 … 128, so using it
    at 1060 is reading a verified formula, not asserting one. -/
def pieceAncillaExact (n : Nat) : Nat := (n + 1) + (n - QCLA.wt n - QCLA.lgOf n)

/-- Both runway pieces: the substitution's true extra logical-qubit requirement. -/
def rsaAncilla : Nat := rsaPieces * pieceAncillaExact rsaPieceLen

#guard
  rep s!"T2 App.F {2048 - 2*11}; Draper OOP {QCLA.draperOopAnc 2048} (+{2048+1} output) ; Draper IP {2*2048 - QCLA.wt 2048 - QCLA.lgOf 2048 - 1}; ours measured {rsaAncilla}"
    (-- App. F's figure, and the OUT-OF-PLACE row it matches to 0.5 %
      2048 - 2 * 11 == 2026 && QCLA.draperOopAnc 2048 == 2036
      -- BRANCH 1 — if out-of-place is meant, the depth should be `2 log n`, not `4 log n`, AND the
      -- adder "produces n+1 bits of output" (Draper §5.1) that App. F never counts.  Total extra:
      && QCLA.draperOopAnc 2048 + (2048 + 1) == 4085
      -- BRANCH 2 — if in-place is meant, the depth matches but the ancillae are 2.02× the figure.
      && 2 * 2048 - QCLA.wt 2048 - QCLA.lgOf 2048 - 1 == 4083
      -- BOTH branches land near 2× App. F's number, so the gap does not depend on the reading.
      && 4085 * 100 / 2026 == 201 && 4083 * 100 / 2026 == 201
      -- and our actual substituted circuit, measured, agrees: 2 pieces × 2108 wires.
      && pieceAncillaExact rsaPieceLen == 2108 && rsaAncilla == 4216
      && rsaAncilla * 100 / 2026 == 208)

/-! ## §3. PARALLELISM — the question the counts cannot answer.

Everything above is counts.  QCLA exists for DEPTH, and App. F's whole time argument is about layer
widths.  §3 measures them on the instantiated circuits at the actual RSA-2048 runway-piece width. -/

/-- One Cuccaro runway piece, instantiated. -/
def ripplePiece (n : Nat) : Circ :=
  Circ.instantiate GE2021Paper.env arrs 400000 [] (Circ.call "cuccaroAdder" [lit n, lit 0] MapExpr.idM)

/-- The unary lookup `gLaRunwayAt` uses, instantiated. -/
def lookupOnly (w W gSep pieceLen : Nat) : Circ :=
  let e : VarEnv :=
    [("w",w),("W",W),("gSep",gSep),("pieceLen",pieceLen),("addrBase",4000),("ancBase",4100)
    ,("ctrl",5000),("tOff",3),("cb",6000)]
  Circ.instantiate GE2021Paper.env arrs 400000 e (Circ.call "unaryQROMSegCoh"
    [var "w", var "W", var "addrBase", var "ancBase", lit 2, lit 2
    , var "gSep", add (mul (lit 2) (var "pieceLen")) (lit 1)
    , var "ctrl", lit 0, var "tOff", var "cb"] MapExpr.idM)

-- ★★★★ T3 — **THE LOOKUP HAS NO PARALLELISM AT ALL.  MAXIMUM LAYER WIDTH = 1.**
--
--      Measured at every address width from 3 to 10 — INCLUDING `w = 10`, the width RSA-2048
--      actually uses (`g_exp + g_mul = 5 + 5`), so this is not extrapolated.  The unary QROM is a
--      chain of exactly `2^w − 1`
--      Toffolis whose depth EQUALS its count.  Not "less parallel than the adder" — strictly
--      serial.  At `P = 1160` it can consume one magic state per batch, a utilisation of 1/1160.
--
--      This is the load-bearing gap.  App. F's proxy (main.tex:751) assumes the lookup receives a
--      "similar linear-to-logarithmic-depth reduction", citing a DIFFERENT lookup construction
--      (zhu2024unified).  The lookup GE2021 actually uses receives none, and no value of `P`
--      changes that — `P` multiplies width, and the width is one.
--
--      ⚠ WHAT WOULD FIX IT, and why it is not free.  A select-swap / QROAM read does buy depth,
--      by splitting the address into a `k`-bit unary select over `2^k` rows and a swap network —
--      trading Toffoli COUNT and ANCILLA for depth.  That is a different circuit with a different
--      count, a different ancilla budget, and different optimal window parameters `(c_exp, c_mul)`
--      — i.e. exactly the global recompilation App. F declines to perform (main.tex:755).  The
--      claim here is not "no parallel lookup exists"; it is that the one in the priced circuit has
--      width 1, and substituting a parallel one invalidates the counts inherited alongside it.
#guard
  (List.range 8).all fun i =>
    let w := i + 3
    let e : VarEnv :=
      [("w",w),("W",12),("gSep",4),("pieceLen",6),("addrBase",4000),("ancBase",4100)
      ,("ctrl",5000),("tOff",3),("cb",6000)]
    let c := lookupOnly w 12 4 6
    rep s!"T3 lookup w={w}: toff={toffTotal e arrs c} depth={toffoliDepth e arrs c} maxWidth={maxLayerWidth e arrs c}"
      (toffTotal e arrs c == 2 ^ w - 1
        && toffoliDepth e arrs c == 2 ^ w - 1        -- depth = count ⇒ fully serial
        && maxLayerWidth e arrs c == 1)

-- ★★ T4 — the QCLA adder's `4 log n` claim is CONFIRMED, and its width is the operand width.
--    Cain–Xu are right about the adder.  Depth `4·⌊log₂n⌋ + 4` (Draper's own `4k+3`, +1 because we
--    do not overlap the P and G rounds), max layer width `n`.  Ripple: depth `2n`, width 1.
#guard
  [4,8,16,32,64,128].all fun n =>
    rep s!"T4 n={n}: ripple depth={toffoliDepth [] arrs (ripplePiece n)} width={maxLayerWidth [] arrs (ripplePiece n)}; qcla depth={toffoliDepth [] [] (QCLA.inPlaceAt n)} width={maxLayerWidth [] [] (QCLA.inPlaceAt n)}"
      (toffoliDepth [] arrs (ripplePiece n) == 2 * n
        && maxLayerWidth [] arrs (ripplePiece n) == 1
        && toffoliDepth [] [] (QCLA.inPlaceAt n) == 4 * QCLA.lgOf n + 4
        && maxLayerWidth [] [] (QCLA.inPlaceAt n) == n)

-- ★★ …at the ACTUAL RSA-2048 runway-piece width, not an extrapolation.
#guard
  rep s!"T4@1060: ripple depth={toffoliDepth [] arrs (ripplePiece 1060)}, qcla depth={toffoliDepth [] [] (QCLA.inPlaceAt 1060)} maxWidth={maxLayerWidth [] [] (QCLA.inPlaceAt 1060)}"
    (toffoliDepth [] arrs (ripplePiece 1060) == 2120
      && toffoliDepth [] [] (QCLA.inPlaceAt 1060) == 44
      && maxLayerWidth [] [] (QCLA.inPlaceAt 1060) == 1060)

/-- **The kernel-depth composition law**, validated in the next `#guard`: a lookup-addition's
    Toffoli depth is the lookup's plus the adder's.  The two stages are joined by CNOTs that write
    the table rows into the accumulator, so they cannot overlap; the deferred phase correction
    lands inside layers the adder already occupies and adds nothing to the critical path. -/
def kernelDepthLaw (lookupDepth adderDepth : Nat) : Nat := lookupDepth + adderDepth

-- ★★ The law is exact on the grid, for BOTH adders — so §3's RSA-2048 projection is a
--    composition of measured quantities, not a fit.
#guard
  ([(3,6,3,4),(4,8,4,6),(5,12,4,5),(6,12,6,8),(6,16,8,10)] : List (Nat × Nat × Nat × Nat)).all
    fun (w, bits, gSep, pl) =>
      let e := rwEnv w bits bits gSep pl
      let le : VarEnv :=
        [("w",w),("W",12),("gSep",4),("pieceLen",6),("addrBase",4000),("ancBase",4100)
        ,("ctrl",5000),("tOff",3),("cb",6000)]
      let dLk := toffoliDepth le arrs (lookupOnly w 12 4 6)
      rep s!"law (w={w},len={pl}): ripple {toffoliDepth e arrs (kernelRipple w bits bits gSep pl)} = {dLk}+{toffoliDepth [] arrs (ripplePiece pl)}; qcla {toffoliDepth e arrs (kernelQCLA w bits bits gSep pl)} = {dLk}+{toffoliDepth [] [] (QCLA.inPlaceAt pl)}"
        (toffoliDepth e arrs (kernelRipple w bits bits gSep pl)
            == kernelDepthLaw dLk (toffoliDepth [] arrs (ripplePiece pl))
          && toffoliDepth e arrs (kernelQCLA w bits bits gSep pl)
            == kernelDepthLaw dLk (toffoliDepth [] [] (QCLA.inPlaceAt pl)))

/-! ### The RSA-2048 kernel depths, by composition of measured stage depths -/

def rsaLookupDepth : Nat := 2 ^ rsaW - 1                                    -- 1023, width 1
def rsaRippleKernelDepth : Nat := kernelDepthLaw rsaLookupDepth (2 * rsaPieceLen)   -- 3143
def rsaQCLAKernelDepth   : Nat := kernelDepthLaw rsaLookupDepth (4 * 10 + 4)        -- 1067

-- ★★★★ T5 — **AMDAHL.  THE KERNEL SPEEDUP IS 2.9×, AND ITS CEILING IS 3.07×.**
--
--       Replacing the adder cuts its 2120 layers to 44 — a 48× win on the adder, exactly as
--       advertised.  The kernel it sits in goes from 3143 layers to 1067: **2.9×**.  And that is
--       nearly the ceiling: with an adder of depth ZERO the kernel would still be 1023 layers, so
--       NO adder improvement whatsoever can beat 3.07× while the lookup stays serial.
--
--       App. F's proxy takes the adder's ratio for the circuit's ratio.  Here the two differ by
--       more than a factor of 15 even before the architecture's per-Toffoli costs are applied.
#guard
  rep s!"T5 kernel depth {rsaRippleKernelDepth} → {rsaQCLAKernelDepth}; adder alone 2120 → 44; ceiling with a FREE adder = {rsaRippleKernelDepth}/{rsaLookupDepth}"
    (rsaRippleKernelDepth == 3143 && rsaQCLAKernelDepth == 1067
      -- adder-only speedup 48×, kernel speedup 2×(integer floor of 2.94)
      && 2 * rsaPieceLen / (4 * 10 + 4) == 48
      && rsaRippleKernelDepth * 100 / rsaQCLAKernelDepth == 294
      -- the ceiling: a free adder still leaves the lookup
      && rsaRippleKernelDepth * 100 / rsaLookupDepth == 307)

-- ★★★ T6 — AT `P = 1160` THE FACTORY RUNS AT 1.8 % UTILISATION.
--
--     The QCLA kernel consumes 22 115 Toffolis.  Its lookup needs 1023 batches (width 1 each); its
--     two-piece adder needs 49 (measured from the real width histogram, not from the layer count —
--     see T7).  That is 1072 batches for 22 115 Toffolis: an average of 20.6 per batch against a
--     capacity of 1160.
--
--     So `P = 1160` is not the operating point this circuit reaches.  Raising `P` further changes
--     the adder's 49 batches and nothing else.
#guard
  let adderBatches := batchCount 1160 ((layerWidths [] [] (QCLA.inPlaceAt rsaPieceLen)).map (2 * ·))
  let batches := rsaLookupDepth + adderBatches
  rep s!"T6 batches/kernel = {rsaLookupDepth} lookup + {adderBatches} adder = {batches}; Toffolis {perKernelQCLA}; utilisation {perKernelQCLA * 1000 / (batches * 1160)}/1000"
    (adderBatches == 49 && batches == 1072
      && perKernelQCLA * 1000 / (batches * 1160) == 17)

-- ★★ T7 — `∑⌈w/P⌉` EXCEEDS THE LAYER COUNT, AS APP. F'S OWN RULE IMPLIES.
--
--    main.tex:762 says each step executes `min(P, remaining in the current layer)` Toffolis, i.e.
--    `∑_ℓ ⌈w_ℓ/P⌉` batches — but the time is then quoted as `≈4 log(n)` LAYERS (main.tex:760).
--    For the two-piece RSA-2048 addition those differ: 49 batches against 44 layers, +11 %.  At
--    `P = 100` the same histogram needs 231 batches — 5.3× the layer count.
#guard
  let ws := (layerWidths [] [] (QCLA.inPlaceAt rsaPieceLen)).map (2 * ·)
  rep s!"T7 two-piece add: {ws.length} layers, {batchCount 1160 ws} batches at P=1160, {batchCount 100 ws} at P=100"
    (ws.length == 44 && batchCount 1160 ws == 49 && batchCount 100 ws == 231
      && batchCount 1160 ws > ws.length)

-- ★★★★ T8 — **THE CONTROLLED ADDER, BUILT.**  Claim CONFIRMED; the price is elsewhere.
--
--       main.tex:760 quotes `≈4 log(n)` layers for the CONTROLLED adder too.  Draper constructs
--       none, and the naive reading is not a slower circuit but a non-circuit: a `CCX` under a
--       control is a three-controlled X, which `Gate` cannot express and `xCtrlCost` scores
--       `none`.  So `QCLA.qclaCtrlInPlace` builds one explicitly — fan the control out through a
--       CNOT tree, mask the augend into a fresh register with `n` DISJOINT Toffolis, run the
--       uncontrolled adder, unmask, un-fan-out — and it is exhaustively validated on BOTH control
--       branches (`QCLA.lean` §4.6; the `c = 0` branch is the one that catches a half-built
--       control, since every `c = 1` test passes on a circuit that also perturbs `b` at `c = 0`).
--
--       Measured at the RSA-2048 runway-piece width:
--
--                        uncontrolled      controlled      delta
--         Toffoli depth            44              46      +2 (mask, unmask)
--         max layer width       1 060           1 060      none — the fan-out preserves it
--         Toffolis             10 520          12 640      +2n  (+20 %)
--         ancilla               2 108           4 228      +2n  (×2.0)
--
--       **So `4 log n` for the controlled adder is right**, on a circuit that now exists.  The
--       cost is not depth; it is `2n` more ancilla — a masked copy of the augend and an `n`-wire
--       cat register — plus a Clifford fan-out tree that the paper's "we neglect Cliffords"
--       convention makes invisible while it is what the width depends on.
--
--       Against App. F's single `n − 2log(n)` = 2 026 line for "the adder": a controlled QCLA at
--       this width needs 4 228 per runway piece, 8 456 for the two — **4.17×**.
--
--       ⚠ SCOPE.  GE2021's runway additions are UNCONTROLLED (the control is carried by the
--       windowed lookup), so this does not change T1/T2's numbers for our substituted program.
--       It settles the paper's separate claim about controlled adders, which it says "can each
--       appear in cryptographic algorithms, depending on the particular circuit" (main.tex:760).
#guard
  let ctrlToffAt := fun n => QCLA.ctrlToff n (QCLA.lgOf n)
  let ipToffAt   := fun n => QCLA.ipToff n (QCLA.lgOf n)
  let ancU       := fun n => (n + 1) + (n - QCLA.wt n - QCLA.lgOf n)
  rep s!"T8 @1060: depth 44→46, toff {ipToffAt 1060}→{ctrlToffAt 1060}, anc {ancU 1060}→{QCLA.ctrlAncillaExact 1060}; 2 pieces {2 * QCLA.ctrlAncillaExact 1060} vs App.F 2026"
    (-- a controlled Toffoli remains outside the gate set — which is WHY a construction was needed
      (Circ.cost? [] [] (Circ.ctrl (lit 9999) (Circ.CCX (lit 1) (lit 2) (lit 3)))).isNone
      -- the built controlled adder: +2n Toffolis, +2n ancilla, +2 layers, same width
      && ctrlToffAt 1060 == 12640 && ipToffAt 1060 == 10520
      && ctrlToffAt 1060 - ipToffAt 1060 == 2 * 1060
      && ancU 1060 == 2108 && QCLA.ctrlAncillaExact 1060 == 4228
      && QCLA.ctrlAncillaExact 1060 - ancU 1060 == 2 * 1060
      -- against App. F's single ancilla line, for the two runway pieces
      && 2 * QCLA.ctrlAncillaExact 1060 == 8456
      && 2 * QCLA.ctrlAncillaExact 1060 * 100 / 2026 == 417)

end FormalRV.Audit.CainXu2026.QCLARecompilation
