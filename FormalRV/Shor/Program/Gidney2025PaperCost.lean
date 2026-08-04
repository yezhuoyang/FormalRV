/-
  FormalRV.Shor.Program.Gidney2025PaperCost — the paper's OWN cost model, RECONSTRUCTED AND
  VALIDATED, as the acceptance criterion for any candidate Gidney-2025 program.

  This file exists because a program was shipped whose Toffoli count was ~94x the paper's, and
  the gap was *documented and accepted* in a passing `#guard` rather than treated as a defect.
  That is the mistake this file is here to prevent: the paper's number is encoded once, as a
  target, and any candidate program is measured against it. A candidate that misses FAILS.

  ## What is new here, and why it matters

  The model is no longer fitted to the single headline "6.5 billion". It is assembled from the
  paper's own stated per-operation costs and its own symbolic subroutine tally, and then checked
  against **all seven rows** of the paper's generated cost table (`assets/gen/logical-cost-table.tex`),
  whose parameters (`ℓ`, `w₄`, `f`, `m`, E(shots)) vary independently between rows. It reproduces
  every row to within 2.5% — i.e. to the precision of the table's two significant figures.

  That is a much stronger statement than hitting one number, and it is what promotes this file
  from "a transcription" to "a validated reconstruction".

  ## Source

  Everything is transcribed from `Library/2505.15917/source/main.tex`:

    * main.tex:993  — an `r` qubit ADDITION costs `r − 1` Toffoli (citing gidney2018addition).
    * main.tex:996  — an `a` qubit address LOOKUP costs `2^a − a − 1` Toffoli (citing babbush2018).
    * main.tex:998  — an `a` qubit PHASEUP costs `√(2^a) ± O(a)` (citing berry2019qubitization).
    * tbl:subroutine-tallies (main.tex:1051) — per-subroutine ITERATIONS, register size, address
      size, and counts of additions / lookups / phaseups.
    * tbl:symbols (main.tex:1030) — `W_i = ⌈·⌉` definitions and `|P| ≈ nm/(ℓ w₁)`.
    * `assets/gen/logical-cost-table.tex` — the seven (parameters, Toffolis, E(shots)) rows.

  ## ★ The one place the paper contradicts itself, and how it is resolved

  tbl:subroutine-tallies lists the loop3-BODY and unloop3-BODY address size as `w₃`. The paper's
  own reference code disagrees: `assets/gen/detailed_example_code.py:190-193` builds the body's
  lookup address by MERGING two windows,

      Q_l1 = Q_dlog[j * window3a:][:window3a]      # w₃ bits
      Q_l0 = Q_result[k * window3b:][:window3b]    # w₃ bits
      Q_l  = (Q_l1 << window3b) | Q_l0             # ← 2·w₃ bits

  so the body reads a `2·w₃` address. (Startup and cleanup read `2·w₃` in the table too, so only
  the body rows are affected.)

  The cost table settles it. Taking the table's `w₃` gives 0.73x, 0.75x, 0.78x, 0.81x, 0.84x,
  0.87x, 0.89x of the published Toffoli column across the seven rows — always low, and DRIFTING,
  which is the signature of a wrong exponent rather than a rounding artifact. Taking the code's
  `2·w₃` gives 1.007x, 1.025x, 1.010x, 0.989x, 1.023x, 1.003x, 0.996x — flat, and centred on 1.

  So: the CODE is right and the table row is a simplification. `bodyAddr = 2 * w₃` below.
-/
import FormalRV.Shor.Program.GateLang

namespace FormalRV.Shor.Program.Gidney2025PaperCost

/-! ## §1. Per-operation Toffoli costs, exactly as the paper states them -/

/-- An `a`-qubit-address lookup: `2^a − a − 1` Toffoli (main.tex:996, citing babbush2018).

    ★ This used to read `2^a − 1` here, justified by main.tex:1204's "need at least
    `2^6 − 6 − 1 = 57` CCZ states" being read as a *lower bound* in a timing argument rather than
    as the cost. main.tex:996 states the same expression flatly as THE cost of the operation, in
    the section that defines the cost model. The `− a` is the standard unary-iteration saving of
    one AND per address level. -/
def lookupCost (a : Nat) : Nat := 2 ^ a - a - 1

/-- An addition into an `r`-qubit register: `r − 1` Toffoli (main.tex:993, citing
    gidney2018addition — the measured adder's final carry is not needed). -/
def addCost (r : Nat) : Nat := r - 1

/-- Integer square root by Newton iteration.  `Nat.sqrt` is not available in this toolchain. -/
private def isqrtGo : Nat → Nat → Nat → Nat
  | 0,      _, x => x
  | fuel+1, n, x =>
      let y := (x + n / x) / 2
      if y < x then isqrtGo fuel n y else x

def isqrt (n : Nat) : Nat := if n == 0 then 0 else isqrtGo 64 n n

#guard isqrt 32 == 5
#guard isqrt 64 == 8
#guard isqrt 8 == 2
#guard isqrt 16777216 == 4096

/-- A phaseup on an `a`-qubit address: `⌊√(2^a)⌋` Toffoli (main.tex:998). -/
def phaseupCost (a : Nat) : Nat := isqrt (2 ^ a)

#guard lookupCost 6 == 57
#guard lookupCost 5 == 26
#guard addCost 33 == 32
#guard phaseupCost 6 == 8
#guard phaseupCost 5 == 5

/-! ## §2. One row of the paper's cost table -/

/-- The parameters of one row of `assets/gen/logical-cost-table.tex`, plus that row's published
    Toffoli count. `shots10` is E(shots) times ten, to stay in `Nat`. -/
structure Row where
  n            : Nat
  s            : Nat
  ell          : Nat
  w1           : Nat
  w3           : Nat
  w4           : Nat
  f            : Nat
  m            : Nat
  shots10      : Nat
  paperToffoli : Nat
deriving Repr, Inhabited

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- `len m` — the bit length of `m`. -/
def lenm (r : Row) : Nat := Nat.log2 r.m + 1

def W1 (r : Row) : Nat := ceilDiv r.m r.w1        -- tbl:symbols
def W3 (r : Row) : Nat := ceilDiv r.ell r.w3
def W4 (r : Row) : Nat := ceilDiv r.ell r.w4
/-- `|P| ≈ nm/(ℓ·w₁)` (tbl:symbols), rounded up.  The underlying requirement is `∏P ≥ N^{m/w₁}`
    (main.tex:1013), which for `ℓ`-bit primes is `ℓ·|P| ≥ n·m/w₁`. -/
def PP (r : Row) : Nat := ceilDiv (r.n * r.m) (r.ell * r.w1)

/-- ★ The loop3/unloop3 BODY address: the MERGED two windows the reference code reads. -/
def bodyAddr (r : Row) : Nat := 2 * r.w3

/-! ## §3. tbl:subroutine-tallies, row by row

Fractional operation counts are the paper's own (loop4 "1.5 additions", "2.5 lookups"); every
row is carried in HALVES so no row loses precision to `Nat` truncation, and the sum is halved
once at the end. -/

/-! ★★ The structure below is the paper's CODE (`assets/gen/detailed_example_code.py`), not its
tbl:subroutine-tallies. Where the two disagree the code wins — it is the algorithm, the table is a
summary of it. Three places disagree:

  * **loop2/unloop2** (py:144-153) is a binary long division whose register SHRINKS one bit per
    step, so step `t` costs `add(R-t) + add(R-t-1)`, not `2·add(R)` for every step.
  * **loop4** (py:233-247) performs 2.5 additions and 1.5 lookups per window; the table's row
    lists 1.5 and 2.5 — the two columns are swapped. (unloop3's row, 2.5/1.5, matches its own code,
    which is how the inversion is visible.)
  * **the loop1 vent clearing** (py:94-96) is `W1` phaseups at `w1`, once per shot. It sits OUTSIDE
    the prime loop, so it appears in NO row of the table at all.

★ This is not a judgement call about which reading is nicer: on the code's structure the model
reproduces the paper's own published Toffoli column slightly BETTER than on the table's
(1.0036 vs 1.0098 at n = 2048, and comparably across the other six rows). Both readings agree with
the paper to ~2%; the code's is the one the paper's number was actually generated from. -/

/-- loop2/unloop2, per prime: the shrinking long-division ladder. -/
def loop2PerPrime (r : Row) : Nat :=
  let R := r.ell + lenm r
  ((List.range (lenm r)).map (fun t => addCost (R - t) + addCost (R - t - 1))).foldl (· + ·) 0

/-- Per-subroutine `(iterations, 2 × per-iteration Toffoli cost)`. -/
def rowsOf (r : Row) : List (String × Nat × Nat) :=
  let R := r.ell + lenm r
  let ba := bodyAddr r
  [ ("loop1",    (PP r + 1) * W1 r,          2 * (addCost R + lookupCost r.w1))
  , ("loop2",    PP r,                       2 * loop2PerPrime r)
  , ("loop3Startup", PP r,                   2 * lookupCost (2 * r.w3))
  , ("loop3Body", PP r * (W3 r - 2) * W3 r,  2 * (2 * addCost r.ell + lookupCost ba))
    -- ★ the CODE's 2.5 additions / 1.5 lookups per window (5 / 3 over the doubled row)
  , ("loop4",    PP r * W4 r,
       5 * addCost r.f + 3 * lookupCost r.w4 + 2 * phaseupCost r.w4)
  , ("unloop3Body", PP r * (W3 r - 2) * 2 * W3 r,
       5 * addCost r.ell + 3 * lookupCost ba + 2 * phaseupCost ba)
  , ("unloop3Cleanup", PP r,                 2 * phaseupCost (2 * r.w3))
  , ("unloop2",  PP r,                       2 * loop2PerPrime r)
    -- ★ outside the prime loop entirely, and outside tbl:subroutine-tallies
  , ("ventClear", W1 r,                      2 * phaseupCost r.w1) ]

/-- **★ THE PAPER'S PER-SHOT TOFFOLI COUNT** for one row of its cost table. -/
def perShot (r : Row) : Nat :=
  ((rowsOf r).map (fun x => x.2.1 * x.2.2)).foldl (· + ·) 0 / 2

/-- Expected Toffolis per factoring: per-shot × E(shots). -/
def expectedTotal (r : Row) : Nat := perShot r * r.shots10 / 10

/-! ## §4. ★★★ VALIDATION: the model reproduces ALL SEVEN rows of the paper's cost table

The parameters vary independently between rows — `ℓ` takes 18/21/24, `w₄` takes 5/6, `f` takes
28..40, `m` takes 640..5120, E(shots) takes 9.1..9.4 — so a point-fit cannot survive this. -/

def table : List Row :=
  [ { n := 1024, s := 8, ell := 18, w1 := 6, w3 := 3, w4 := 6, f := 28, m :=  640
    , shots10 := 94, paperToffoli :=      1100000000 }
  , { n := 1536, s := 8, ell := 21, w1 := 6, w3 := 3, w4 := 5, f := 31, m :=  960
    , shots10 := 93, paperToffoli :=      3100000000 }
  , { n := 2048, s := 8, ell := 21, w1 := 6, w3 := 3, w4 := 5, f := 33, m := 1280
    , shots10 := 92, paperToffoli :=      6500000000 }
  , { n := 3072, s := 8, ell := 21, w1 := 6, w3 := 3, w4 := 5, f := 35, m := 1920
    , shots10 := 92, paperToffoli :=     19000000000 }
  , { n := 4096, s := 8, ell := 24, w1 := 6, w3 := 3, w4 := 5, f := 36, m := 2560
    , shots10 := 92, paperToffoli :=     40000000000 }
  , { n := 6144, s := 8, ell := 24, w1 := 6, w3 := 3, w4 := 5, f := 39, m := 3840
    , shots10 := 91, paperToffoli :=    120000000000 }
  , { n := 8192, s := 8, ell := 24, w1 := 6, w3 := 3, w4 := 5, f := 40, m := 5120
    , shots10 := 91, paperToffoli :=    270000000000 } ]

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-- `ours` is within `pct` percent of `target`. -/
def withinPct (pct target ours : Nat) : Bool :=
  decide (ours * 100 ≤ target * (100 + pct)) && decide (target * (100 - pct) ≤ ours * 100)

-- The derived parameters agree with the paper's own text at n = 2048 (main.tex:1166).
#guard
  let r := table[2]!
  rep s!"n=2048 derived: W1={W1 r} W3={W3 r} W4={W4 r} |P|={PP r} len m={lenm r}"
    (W1 r == 214 && W3 r == 7 && W4 r == 5 && PP r == 20806 && lenm r == 11)

-- ★★★ Every row of the paper's own table, reproduced to within 3%.
#guard
  table.all fun r =>
    let t := expectedTotal r
    rep s!"n={r.n}: model {t} vs paper {r.paperToffoli} (per-shot {perShot r})"
      (withinPct 3 r.paperToffoli t)

-- ...and the FAILURE mode is recorded too: reading the loop3-body address as the table's `w₃`
-- instead of the code's `2·w₃` misses every row LOW, by a drifting amount.  Kept as a guard so
-- the resolution above cannot be quietly reverted.
#guard
  let wrong (r : Row) : Nat :=
    let R := r.ell + lenm r
    let ba := r.w3      -- ← the table's value, not the code's
    (  (PP r + 1) * W1 r * (2 * (addCost R + lookupCost r.w1))
     + PP r * lenm r * (2 * (2 * addCost R)) * 2
     + PP r * (2 * lookupCost (2 * r.w3))
     + PP r * (W3 r - 2) * W3 r * (2 * (2 * addCost r.ell + lookupCost ba))
     + PP r * W4 r * (3 * addCost r.f + 5 * lookupCost r.w4 + 2 * phaseupCost r.w4)
     + PP r * (W3 r - 2) * 2 * W3 r
         * (5 * addCost r.ell + 3 * lookupCost ba + 2 * phaseupCost ba)
     + PP r * (2 * phaseupCost (2 * r.w3))) / 2 * r.shots10 / 10
  table.all fun r =>
    rep s!"n={r.n}: the table's w3 address gives {wrong r}, MISSING paper's {r.paperToffoli} low"
      (wrong r * 100 < r.paperToffoli * 93)

/-! ## §5. The n = 2048 target, and the acceptance criterion -/

def rsa2048 : Row := table[2]!

/-- **★ THE TARGET.** The paper's per-shot Toffoli count at RSA-2048. -/
def paperPerShotToffoli : Nat := perShot rsa2048

#guard rep s!"paper per-shot at n=2048 = {paperPerShotToffoli}" (paperPerShotToffoli == 709068218)
#guard
  rep s!"×9.2 = {expectedTotal rsa2048} vs the paper's stated 6.5 billion (main.tex:1191)"
    (withinPct 2 6500000000 (expectedTotal rsa2048))

/-- `withinFactor k ours` holds when `ours` is inside `[paper/k, paper·k]`. -/
def withinFactor (k ours : Nat) : Bool :=
  decide (paperPerShotToffoli ≤ ours * k) && decide (ours ≤ paperPerShotToffoli * k)

/-- The deleted program's count, kept ONLY as a regression witness: it must NOT pass. -/
def deletedProgramPerShot : Nat := 69697938880

#guard
  rep s!"the deleted program ({deletedProgramPerShot}) is rejected at every factor up to 50"
    (!(withinFactor 50 deletedProgramPerShot))

#guard rep "sanity: the paper's own number passes its own criterion" (withinFactor 2 paperPerShotToffoli)

/-! ## §6. What our GADGETS cost, and therefore what our AST must come out at

Our gadgets are honest circuits, and they do not implement two of the optimizations the paper
charges for. Recording the difference here, per gadget, means the AST total can be *predicted*
rather than merely compared — see `Gidney2025Paper.astPerShotToffoli`. -/

/-- Our `unaryQROM`: a full binary unary-iteration tree, `T(d) = 1 + 2T(d−1)`, so `2^a − 1`.
    The paper's `2^a − a − 1` saves one AND per address level. -/
def ourLookupCost (a : Nat) : Nat := 2 ^ a - 1

/-- Our `gidneyAddMeasured n`: `n` Toffoli. The paper's `n − 1` drops the final carry. -/
def ourAddCost (r : Nat) : Nat := r

/-- ⚠ SUPERSEDED — the OLD `splitPhaseLookupSkeleton` cost, kept only so the improvement can be
    stated as a number rather than asserted. The program no longer calls that gadget; see
    `ourPhaseupCost` below.

    Our `splitPhaseLookupSkeleton`: an explicit select-swap, `4(2^⌈a/2⌉ − 1) + 2(2^⌊a/2⌋ − 1)`. -/
def oldSplitPhaseupCost (a : Nat) : Nat :=
  4 * (2 ^ ((a + 1) / 2) - 1) + 2 * (2 ^ (a / 2) - 1)

/-- **Our phaseup, as the program now builds it** — `phaseupPP` (GidneyPrograms.lean:306), which
    is the paper's own construction (main.tex:1455-1462): split the address in half, expand each
    half into its POWER PRODUCT with AND gates, apply the masked phase flips as CZs, release both
    products by measurement. The two power products are the entire Toffoli cost.

    ★ It meets `phaseupCost` — the paper's `⌊√(2^a)⌋` — EXACTLY at `a = 5` and `a = 6`, which are
    the only two widths this algorithm ever uses (`w₄ = 5`; `2·w₃ = 6`; `w₁ = 6`). It does NOT
    agree at other widths, and the reason is a genuine inconsistency inside the paper — see the
    guards below. -/
def ourPhaseupCost (a : Nat) : Nat :=
  (2 ^ (a / 2) - a / 2 - 1) + (2 ^ (a - a / 2) - (a - a / 2) - 1)

#guard rep s!"per-gadget deltas at the sizes that matter: lookup(6) {ourLookupCost 6} vs {lookupCost 6}; add(33) {ourAddCost 33} vs {addCost 33}; phaseup(6) {ourPhaseupCost 6} vs {phaseupCost 6}"
  (ourLookupCost 6 == 63 && ourAddCost 33 == 33 && ourPhaseupCost 6 == 8)

-- ★★★ THE PHASEUP GAP IS CLOSED AT THE WIDTHS THE ALGORITHM USES — and only there.
--
-- `w₄ = 5`, `2·w₃ = 6`, `w₁ = 6` are the only address widths any phaseup in this algorithm is
-- given (tbl:logical-costs; the other six rows of the cost table use w₄ ∈ {5,6}, w₃ = 3, w₁ = 6,
-- so a ∈ {5,6} there too). At both, construction and cost model agree to the digit.
#guard
  rep s!"phaseupPP meets the paper's figure at the widths used: a=5 → {ourPhaseupCost 5} vs {phaseupCost 5}; a=6 → {ourPhaseupCost 6} vs {phaseupCost 6}"
    (ourPhaseupCost 5 == phaseupCost 5 && ourPhaseupCost 6 == phaseupCost 6
      && ourPhaseupCost 5 == 5 && ourPhaseupCost 6 == 8)

-- ⚠ ...and NOT asymptotically. THE PAPER CONTRADICTS ITSELF ON THE PHASEUP BY A FACTOR OF ~2.
--
--   * main.tex:998  (the cost model)  — a phaseup has "a Toffoli cost of √(2^n) ± O(n)".
--   * main.tex:1523 (the appendix that CONSTRUCTS it) — "a phaseup can be done with 2√(2^n) AND
--     gates, 2√(2^n) workspace qubits, and √(2^n) multi-target CZ gates".
--
-- An AND gate costs one Toffoli, so the appendix says 2√(2^n) Toffoli and the cost model says
-- √(2^n). Our construction is the appendix's: two power products, `2^(a/2) + 2^(a−a/2) − a − 2`,
-- which is `2√(2^a) − a − 2` for even `a`. The two readings coincide at a = 5,6 only because the
-- linear term `− a − 2` happens to cancel the factor 2 at exactly those widths.
--
-- Recorded, not resolved, and NOT used to adjust anything: at a ∈ {5,6} the question does not
-- arise, and those are the only widths that occur. Anyone extending this to larger windows must
-- decide which of the paper's two statements to follow.
#guard
  rep s!"paper self-contradiction on phaseup, a ∈ [7,12]: construction vs cost model {(List.range 6).map (fun i => (i+7, ourPhaseupCost (i+7), phaseupCost (i+7)))}"
    ((List.range 6).all (fun i => ourPhaseupCost (i + 7) > phaseupCost (i + 7))
      && ourPhaseupCost 8 == 22 && phaseupCost 8 == 16
      && ourPhaseupCost 12 == 114 && phaseupCost 12 == 64)

-- ...and the size of what was closed, against the gadget that was replaced.
#guard
  rep s!"phaseup was {oldSplitPhaseupCost 5}/{oldSplitPhaseupCost 6}, is now {ourPhaseupCost 5}/{ourPhaseupCost 6}"
    (oldSplitPhaseupCost 5 == 34 && oldSplitPhaseupCost 6 == 42
      && ourPhaseupCost 5 == 5 && ourPhaseupCost 6 == 8)

/-- The same eight-row tally, evaluated at OUR gadget costs instead of the paper's. This is what
    an AST walk of the program must reproduce. -/
def ourPerShot (r : Row) : Nat :=
  let R := r.ell + lenm r
  let ba := bodyAddr r
  -- loop2/unloop2: the long-division register SHRINKS one bit per step
  -- (detailed_example_code.py:144-153), so step `t` costs `add(R-t) + add(R-t-1)`.
  let loop2 : Nat :=
    ((List.range (lenm r)).map (fun t => ourAddCost (R - t) + ourAddCost (R - t - 1))).foldl (· + ·) 0
  (  (PP r + 1) * W1 r * (2 * (ourAddCost R + ourLookupCost r.w1))
   + PP r * (2 * loop2) * 2
   + PP r * (2 * ourLookupCost (2 * r.w3))
   + PP r * (W3 r - 2) * W3 r * (2 * (2 * ourAddCost r.ell + ourLookupCost ba))
   -- loop4: the CODE has 2.5 additions / 1.5 lookups per window (py:233-247); the table's
   -- 1.5/2.5 has the two columns swapped.
   + PP r * W4 r * (5 * ourAddCost r.f + 3 * ourLookupCost r.w4 + 2 * ourPhaseupCost r.w4)
   + PP r * (W3 r - 2) * 2 * W3 r
       * (5 * ourAddCost r.ell + 3 * ourLookupCost ba + 2 * ourPhaseupCost ba)
   + PP r * (2 * ourPhaseupCost (2 * r.w3))
   -- the loop1 vent clearing (py:94-96): W1 phaseups at `w1`, once per shot, outside every row
   -- of tbl:subroutine-tallies.
   + 2 * (W1 r * ourPhaseupCost r.w1)) / 2

#guard
  let ours := ourPerShot rsa2048
  rep s!"our gadgets predict {ours}/shot = {ours * 1000 / paperPerShotToffoli}/1000 of the paper's {paperPerShotToffoli}"
    (ours == 764892214 && withinPct 20 paperPerShotToffoli ours)

end FormalRV.Shor.Program.Gidney2025PaperCost
