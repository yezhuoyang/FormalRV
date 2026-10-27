import FormalRV.Shor.Program.Gidney2025PaperCost

/-!
# Register map and qubit-count model of the Gidney 2025 algorithm

This module defines the five reused registers of Gidney 2025's `approx_modexp` (`Regs`: exponent,
dlog, result, residue and one `f`-wide helper), stacked from wire 0 (`expBase` … `scratchBase`,
`total`), proves they are disjoint bands (`exp_dlog_disjoint`, `dlog_residue_disjoint`,
`residue_result_disjoint`, `residue_helper_disjoint`, `persistent_below_scratch`), and derives their
widths from a cost-table row (`regsOf`). It keeps the three published qubit formulas separate:
`tableQubits` (`m + 2f + 2ℓ + len m`, the register sum), `tallyPeakLoop4` and `tallyLoop1`, and its
`#guard`s check that `tableQubits` reproduces all seven rows of the `Qubits` column of
`logical-cost-table.tex` (`publishedQubits`) while the other two miss every row. The count does not
depend on the number of primes `|P|`; `wireBudget` is the bound a register-reusing program's
footprint must meet, which `Gidney2025Paper` checks as a footprint guard at two different prime
counts. `Gidney2025PaperCost` reconstructs the paper's Toffoli column; this module supplies the
qubit column, which a gate count cannot see (moving a register changes no gate count).

## The register decomposition

The `Qubits` column is `m + 2f + 2ℓ + len m` on all seven rows with zero error, while `f` (28 to 40),
`ℓ` (18, 21 or 24), `m` (640 to 5120) and `len m` vary independently between rows, so it is a
decomposition rather than a fit:

      m              Q_exponent
    + (ℓ + len m)    Q_dlog
    + f              Q_result
    + ℓ              Q_residue
    + f              one f-wide working register

This is the reused five-register working set, independent of `|P|`: the residue system has about
21000 primes and the qubit count does not grow with it.

## Three qubit numbers at n = 2048

| value | source                                       | formula                                       |
|-------|----------------------------------------------|-----------------------------------------------|
| 1399  | `logical-cost-table.tex`, shipped config     | `m + 2f + 2ℓ + len m` (`tableQubits`)         |
| 1409  | main.tex:1167 prose                          | `m + f + 3ℓ + 3 len m` (`tallyLoop1`)         |
| 1432  | not printed                                  | `m + 3f + 2ℓ + len m` (`tallyPeakLoop4`)      |

`tallyLoop1` is the loop1 / Exit-Outer-Loop row of tbl:subroutine-qubit-tallies and `tallyPeakLoop4`
its loop4 row, the table's maximum.

Two prose sentences do not match the formulas printed beside them; both are single-sentence slips
with no downstream consequence (the cost table uses 1399, the physical estimate 131). main.tex:1167
names the loop4 row and its formula, correctly the maximum, then prints 1409, the loop1 value; its
claim holds either way since 1432 > 1409. main.tex:1169 writes "the remaining `3f+2ℓ+len m` = 131":
the formula gives 152, but `3f + ℓ + len m` is 131 exactly, so the two differ by one `ℓ`; 131 is used
consistently for every physical figure downstream (177112, 1537, 897864). `tableQubits` is the
formula a rebuilt program should reproduce: the generated table and the shipped config agree on it,
and it is a register sum, the one thing a wire-indexed DSL with no allocator can express.
-/

namespace FormalRV.Shor.Program.Gidney2025Layout

open FormalRV.Shor.Program.Gidney2025PaperCost (Row lenm table)

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §1. The five persistent registers

Widths are the SHIPPED PYTHON's, not the tables'. `detailed_example_code.py` allocates exactly
five things; everything else in the algorithm is either a VIEW of one of them or transient scratch
inside a single lookup or adder. -/

/-- The five reused registers of `approx_modexp`. -/
structure Regs where
  /-- `Q_exponent`, py:8 — READ-ONLY throughout the modexp; loop1's lookup addresses are slices. -/
  wExp     : Nat
  /-- `Q_dlog`, py:23 `alloc_quint(length = conf.len_dlog_accumulator)`. -/
  wDlog    : Nat
  /-- `Q_result`, py:24 `alloc_quint(length = conf.len_accumulator + 1, scatter = True)` —
      the masked accumulator; the `+1` is the underflow flag of loop4's subtract. -/
  wResult  : Nat
  /-- `Q_residue`, py:177 `alloc_quint(length = modulus.bit_length() + 1)`. -/
  wResidue : Nat
  /-- `Q_helper`, py:178 (loop3) and py:270 (unloop3) — two allocations that never coexist. -/
  wHelper  : Nat
deriving Repr, DecidableEq

namespace Regs

/-- Registers stacked in role order from wire 0. -/
def expBase     (_R : Regs) : Nat := 0
def dlogBase     (R : Regs) : Nat := R.wExp
def resultBase   (R : Regs) : Nat := R.wExp + R.wDlog
def residueBase  (R : Regs) : Nat := R.wExp + R.wDlog + R.wResult
def helperBase   (R : Regs) : Nat := R.wExp + R.wDlog + R.wResult + R.wResidue
/-- The first wire ABOVE the persistent set — where transient scratch begins. -/
def scratchBase  (R : Regs) : Nat := R.wExp + R.wDlog + R.wResult + R.wResidue + R.wHelper
/-- Total width of the persistent working set. -/
def total        (R : Regs) : Nat := R.scratchBase

/-! ### Disjointness — the registers really are five separate bands.

These mirror `Audit/Gidney2025/…/RealModexpReusedLayout.lean:99-141`, which proves the same
statements for the audit-side `ReusedLayout`. They are restated here because this file must not
import the Audit tree (layering), and because the DSL program is built on THESE bases. -/

theorem expEnd_eq_dlogBase (R : Regs) : R.expBase + R.wExp = R.dlogBase := by
  simp [expBase, dlogBase]
theorem dlogEnd_eq_resultBase (R : Regs) : R.dlogBase + R.wDlog = R.resultBase := by
  simp [dlogBase, resultBase]
theorem resultEnd_eq_residueBase (R : Regs) : R.resultBase + R.wResult = R.residueBase := by
  simp [resultBase, residueBase]
theorem residueEnd_eq_helperBase (R : Regs) : R.residueBase + R.wResidue = R.helperBase := by
  simp [residueBase, helperBase]
theorem helperEnd_eq_scratchBase (R : Regs) : R.helperBase + R.wHelper = R.scratchBase := by
  simp [helperBase, scratchBase]

/-- loop1 reads `Q_exponent` and writes `Q_dlog`: the two must not alias. -/
theorem exp_dlog_disjoint (R : Regs) (i j : Nat) (hi : i < R.wExp) (hj : j < R.wDlog) :
    R.expBase + i ≠ R.dlogBase + j := by
  simp only [expBase, dlogBase]; omega

/-- loop3 reads `Q_dlog` and writes `Q_residue`. -/
theorem dlog_residue_disjoint (R : Regs) (i j : Nat) (hi : i < R.wDlog) (hj : j < R.wResidue) :
    R.dlogBase + i ≠ R.residueBase + j := by
  simp only [dlogBase, residueBase]; omega

/-- loop4 reads `Q_residue` and accumulates into `Q_result`. -/
theorem residue_result_disjoint (R : Regs) (i j : Nat) (hi : i < R.wResidue) (hj : j < R.wResult) :
    R.residueBase + i ≠ R.resultBase + j := by
  simp only [residueBase, resultBase]; omega

/-- loop3 swaps `Q_residue` and `Q_helper`, so those two must be distinct bands. -/
theorem residue_helper_disjoint (R : Regs) (i j : Nat) (hi : i < R.wResidue) (hj : j < R.wHelper) :
    R.residueBase + i ≠ R.helperBase + j := by
  simp only [residueBase, helperBase]; omega

/-- Nothing persistent reaches into the scratch band. -/
theorem persistent_below_scratch (R : Regs) (i : Nat) (hi : i < R.wHelper) :
    R.helperBase + i < R.scratchBase := by
  simp only [helperBase, scratchBase]; omega

end Regs

/-- The register widths implied by one row of the paper's cost table, per the shipped python. -/
def regsOf (r : Row) : Regs :=
  { wExp     := r.m                -- py:8
  , wDlog    := r.ell + lenm r     -- py:23,  main.tex:1087 "Enter Outer Loop: ℓ + len m"
  , wResult  := r.f + 1            -- py:24,  len_accumulator + 1
  , wResidue := r.ell + 1          -- py:177, modulus.bit_length() + 1
  , wHelper  := r.ell + 1 }        -- py:178

/-! ## §2. The three published qubit formulas, kept separate

Each is named for the number it actually produces. See the module docstring for why they disagree. -/

/-- **`logical-cost-table.tex`'s `Qubits` column** — the generated table, and the number the
    shipped `ExecutionConfig` calls `estimated_logical_qubits`. Exact on all seven rows. -/
def tableQubits (r : Row) : Nat := r.m + 2 * r.f + 2 * r.ell + lenm r

/-- **The loop4 row of tbl:subroutine-qubit-tallies** (main.tex:1095), `m + 3f + 2ℓ + len m` —
    the true MAXIMUM of that table. main.tex:1167 names this row and this formula, then prints
    1409, which is not its value. -/
def tallyPeakLoop4 (r : Row) : Nat := r.m + 3 * r.f + 2 * r.ell + lenm r

/-- **The loop1 / Exit-Outer-Loop row** (main.tex:1089, :1101), `m + f + 3ℓ + 3 len m` — the row
    whose VALUE (1409 at n = 2048) main.tex:1167 prints against the loop4 formula. -/
def tallyLoop1 (r : Row) : Nat := r.m + r.f + 3 * r.ell + 3 * lenm r

/-- The `Qubits` column of `assets/gen/logical-cost-table.tex`, transcribed. -/
def publishedQubits : List Nat := [742, 1074, 1399, 2043, 2692, 3978, 5261]

/-! ## §3. Validation -/

-- The published Qubits column IS `m + 2f + 2ℓ + len m`, exactly, on every row.
#guard
  rep s!"tableQubits reproduces all 7 published Qubits values: {table.map tableQubits} vs {publishedQubits}"
    (table.map tableQubits == publishedQubits)

-- NEGATIVE CONTROL: the other two formulas miss EVERY row, so the hit above is not an accident
-- of a formula family that all happen to be close.
#guard
  rep s!"NEGATIVE CONTROL: tallyPeakLoop4 = {table.map tallyPeakLoop4} matches no published row"
    ((table.map tallyPeakLoop4).zip publishedQubits |>.all (fun p => p.1 != p.2))
#guard
  rep s!"NEGATIVE CONTROL: tallyLoop1 = {table.map tallyLoop1} matches no published row"
    ((table.map tallyLoop1).zip publishedQubits |>.all (fun p => p.1 != p.2))

-- HOW THE PUBLISHED COLUMN RELATES TO THE PYTHON'S REGISTERS — stated exactly, not rounded.
--
-- The python allocates `Q_helper` at `ℓ+1` (py:178).  The published column's fifth term is `f`.
-- They are not the same register: `m + 2f + 2ℓ + len m` decomposes as
--     m  +  (ℓ + len m)  +  f  +  ℓ  +  f
--     exp     dlog        result residue  ONE f-WIDE SCRATCH
-- i.e. the table charges loop4's f-wide temporary (main.tex:1095, "loop4 … Temporary Qubits 2f")
-- as the fifth band and lets `Q_helper` live inside it, which is sound exactly when `f ≥ ℓ+1`.
-- It also omits both `+1` wraparound qubits that the python allocates.
--
-- So the difference is `f − ℓ − 3`, and it is NOT a constant across rows.  Recorded as an
-- identity rather than absorbed into either side.
#guard
  rep s!"tableQubits − fiveRegisterTotal = f − ℓ − 3 on every row: {table.map (fun r => (tableQubits r, (regsOf r).total, r.f - r.ell - 3))}"
    (table.all (fun r => tableQubits r + (r.ell + 3) == (regsOf r).total + r.f))

-- ...and `f ≥ ℓ+1` on every row, which is the side condition that makes `Q_helper` fit inside
-- the f-wide scratch band.  Without it the table's decomposition would be unsound.
#guard
  rep s!"f ≥ ℓ+1 on every row: {table.map (fun r => (r.f, r.ell))}"
    (table.all (fun r => r.ell + 1 ≤ r.f))

-- WHICH ROW EACH PUBLISHED NUMBER IS. main.tex:1167 names the loop4 row (correctly — it is the
-- maximum) and prints 1409, which is the loop1 row's value; the loop4 formula gives 1432. The
-- sentence's claim survives either reading, since 1432 > 1409. Pinned so a later reader does not
-- conclude the reconciliation failed.
#guard
  let r := table[2]!    -- n = 2048
  rep s!"row identification at n=2048: loop4 = {tallyPeakLoop4 r}, loop1 = {tallyLoop1 r} (the 1409 in main.tex:1167), table column = {tableQubits r}; loop4 IS the max"
    (tallyPeakLoop4 r == 1432 && tallyLoop1 r == 1409 && tableQubits r == 1399
      && tallyLoop1 r < tallyPeakLoop4 r)

-- main.tex:1169's "the remaining `3f+2ℓ+len m` = 131": the formula gives 152, but
-- `3f + ℓ + len m` gives 131 EXACTLY — so the number is a real evaluation and the two differ by a
-- single `ℓ`. Recorded with both readings rather than declared an error.
#guard
  let r := table[2]!
  rep s!"main.tex:1169: 3f+2ℓ+len m = {3*r.f + 2*r.ell + lenm r}, 3f+ℓ+len m = {3*r.f + r.ell + lenm r} (= the 131 printed); they differ by ℓ = {r.ell}"
    (3 * r.f + 2 * r.ell + lenm r == 152 && 3 * r.f + r.ell + lenm r == 131
      && tallyPeakLoop4 r - r.m == 152)

/-! ## §4. The RSA-2048 instance -/

/-- `n = 2048` — the row the paper's headline is quoted from. -/
def rsa2048 : Row := table[2]!

/-- The RSA-2048 register map. -/
def rsa2048Regs : Regs := regsOf rsa2048

#guard
  rep s!"RSA-2048 registers: exp {rsa2048Regs.wExp} dlog {rsa2048Regs.wDlog} result {rsa2048Regs.wResult} residue {rsa2048Regs.wResidue} helper {rsa2048Regs.wHelper}; total {rsa2048Regs.total}"
    (rsa2048Regs.wExp == 1280 && rsa2048Regs.wDlog == 32 && rsa2048Regs.wResult == 34
      && rsa2048Regs.wResidue == 22 && rsa2048Regs.wHelper == 22)

#guard
  rep s!"RSA-2048 bases: dlog {rsa2048Regs.dlogBase} result {rsa2048Regs.resultBase} residue {rsa2048Regs.residueBase} helper {rsa2048Regs.helperBase} scratch {rsa2048Regs.scratchBase}"
    (rsa2048Regs.dlogBase == 1280 && rsa2048Regs.resultBase == 1312
      && rsa2048Regs.residueBase == 1346 && rsa2048Regs.helperBase == 1368
      && rsa2048Regs.scratchBase == 1390)

/-! ## §5. The invariant a rebuilt program must satisfy

The paper's claim is not "1399 qubits at `|P| = 20806`"; it is that the qubit count **does not
depend on `|P|` at all**. That is the checkable form, it is what the current program violates by
814,799x, and it is what `Gidney2025Paper`'s footprint guards are stated against. -/

-- There is deliberately NO theorem here of the form "the total does not depend on |P|".
-- `regsOf` takes a `Row`, and `Row` has no `|P|` field, so any such statement would be a
-- tautology that proves nothing about the program — the repo has been burned by exactly that
-- kind of vacuous certificate. The real content is a property of the CIRCUIT, not of this map:
-- `Gidney2025Paper` states it as a footprint guard that instantiates the program at two
-- DIFFERENT prime counts and requires the wire footprint to be unchanged.

/-- The scratch band a subroutine may use, given the persistent set: everything at or above
    `scratchBase`. A program is REGISTER-REUSING exactly when its footprint is bounded by
    `scratchBase + s` for an `s` that does not grow with `|P|`. -/
def wireBudget (R : Regs) (scratchWidth : Nat) : Nat := R.scratchBase + scratchWidth

end FormalRV.Shor.Program.Gidney2025Layout
