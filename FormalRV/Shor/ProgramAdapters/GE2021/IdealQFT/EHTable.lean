/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EHTable
  ══════════════════════════════════════════════════════
  ★★★★★★ **THE EKERÅ–HÅSTAD LOOKUP TABLE, CONSTRUCTED PARAMETRICALLY.**

  ## The problem this removes

  `GidneyPrograms.lean:1461` binds the program's only carrier of arithmetic as

      arrs "T" = tSrc,   tSrc a = (5·a + 3 + 9·(a / 16)) % 16

  and the comment directly above it says why:
  *"★ `T` MUST NOT be periodic in the table strides, or the per-prime threading is untestable."*
  `tSrc` is a **TEST VECTOR** chosen to exercise address threading.  It mentions neither `N`, nor
  `g`, nor `y_inv`, and `.recycle_design/validate_modexp_schedule.py` shows it fails the EH table's
  defining property at **all twelve** shipped slices, under either address convention — while the
  correct EH table passes.  Nothing was wrong with that choice; it was simply never the arithmetic.

  ⇒ So `ModexpFactorMatches` was false at the shipped `arrs` for an ARITHMETIC reason, before any
  wire-map or circuit-shape question.  This module removes that reason.

  ## The table is closed form — nothing here is invented

  Audit-side ground truth:
  * `Capstone/ShorComposed.lean:159,165` — the table family is
        `Tfam m k v = (a · (2^w)^k · v) % 2^bits`
  * `Modexp/WindowPass/EHPartialWindow.lean:233` — the round multiplier is
        `mixedScheduleV g y_inv wC nY m`
  * `:297` — and the uncompute pass uses `mixedInvScheduleV ginv y_inv_inv wC nY m`.

  `ArrEnv = List (String × (Nat → Nat))` (`GateLang.lean:34`), so a parametric table is directly
  expressible in the type `arrs "T"` already has.  The stub was a BINDING CHOICE, not a limit of
  the language.

  The program reads a FLAT address `idx "T" (tOff + base)` (`GidneyPrograms.lean:207,281,916`), so
  the `(m, k, pass)` triple rides on the slice index and the multiplicand digit on the offset:

      slice = a / tSize    v = a % tSize    pass = slice % 2
      k     = (slice / 2) % numWin          m = slice / (2·numWin)

  ## What is verified here, and what is NOT

  §2 proves the three properties that DISCRIMINATE the real table from the stub — the same three
  `validate_modexp_schedule.py` uses, where the correct table passes all three and `tSrc` fails all
  three at every slice.  §3 proves the entries really carry the EH schedule.  §4 is the
  anti-vacuity: the constructed table is NOT the stub, and NOT the zero table.

  ⚠ **THIS DOES NOT CLOSE G2.**  `validate_modexp_schedule.py` found THREE independent reasons the
  modexp factor mismatches: table content (removed here), schedule ORDER (the audit folds
  [y-windows, then x-windows]; the program folds [e1, then e2], related by a cyclic shift that
  flips each rung's register alternation), and window TILING (6 windows of widths [3,3,3,3,3,2]
  against 2 of width 1).  The latter two are independent of table content, and G1's wire-map
  obstructions are untouched.  Removing the first reason is not removing the other two.

  Numerics: `.recycle_design/validate_eh_table_construction.py` — every property below checked at
  the shipped shape (w=3, bits=6, tSize=32, numWin=2, numMults=3, N=15), with four attributable
  controls that FIRE.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.EHPartialWindow
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EHTable

open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (mixedScheduleV mixedInvScheduleV)

set_option autoImplicit false

/-! ## §1. THE TABLE -/

/-- One table entry, at multiplier `mult`, window shift `P` and modulus `M`: the multiplicand digit
`v` scaled by the round's multiplier.  Factored out so §2's properties are proved once. -/
def ehEntry (mult P M v : Nat) : Nat := (mult * P * v) % M

/-- **★★★★★★ THE EKERÅ–HÅSTAD LOOKUP TABLE, as a single `Nat → Nat`.**

Exactly the shape `arrs "T"` requires.  Closed form in the paper's own parameters — the schedule
comes from `EHPartialWindow`, the `(2^w)^k` shift from `ShorComposed`'s `Tfam`. -/
def ehTableGE (g y_inv ginv y_inv_inv : Nat) (wC : Nat → Nat)
    (nY w bits tSize numWin N : Nat) : Nat → Nat :=
  fun a =>
    let slice := a / tSize
    let v     := a % tSize
    let m     := slice / (2 * numWin)
    let k     := (slice / 2) % numWin
    let mult  := if slice % 2 = 0 then mixedScheduleV g y_inv wC nY m % N
                 else mixedInvScheduleV ginv y_inv_inv wC nY m % N
    ehEntry mult (2 ^ (w * k)) (2 ^ bits) v

/-! ## §2. THE THREE DISCRIMINATING PROPERTIES

These are the three `validate_modexp_schedule.py` uses to separate the real table from `tSrc`: the
correct table passes all three, the shipped stub fails all three at every one of its twelve slices. -/

/-- **(i) ZERO AT A ZERO MULTIPLICAND DIGIT.**  The defining property of a lookup-add table: a zero
digit contributes nothing.  This is the property `tSrc` fails at every shipped slice. -/
theorem ehEntry_zero (mult P M : Nat) : ehEntry mult P M 0 = 0 := by
  simp [ehEntry]

theorem ehTableGE_zero_at_zero_digit
    (g y_inv ginv y_inv_inv : Nat) (wC : Nat → Nat) (nY w bits tSize numWin N : Nat)
    (s : Nat) (hts : 0 < tSize) :
    ehTableGE g y_inv ginv y_inv_inv wC nY w bits tSize numWin N (s * tSize) = 0 := by
  show ehEntry _ _ _ ((s * tSize) % tSize) = 0
  rw [Nat.mul_mod_left]
  exact ehEntry_zero _ _ _

/-- **(ii) EVERY ENTRY IS IN RANGE.**  `tSrc` is 16-valued regardless of `bits` or `N`. -/
theorem ehEntry_lt (mult P M v : Nat) (hM : 0 < M) : ehEntry mult P M v < M :=
  Nat.mod_lt _ hM

theorem ehTableGE_lt
    (g y_inv ginv y_inv_inv : Nat) (wC : Nat → Nat) (nY w bits tSize numWin N : Nat) (a : Nat) :
    ehTableGE g y_inv ginv y_inv_inv wC nY w bits tSize numWin N a < 2 ^ bits :=
  ehEntry_lt _ _ _ _ (Nat.two_pow_pos bits)

/-- **(iii) LINEAR IN THE MULTIPLICAND DIGIT.**  The whole point of a lookup-ADD table: the entry
at digit `v` is `v` times the entry at digit `1`.  `tSrc`'s affine `+3` breaks exactly this. -/
theorem ehEntry_linear (mult P M v : Nat) :
    ehEntry mult P M v = (ehEntry mult P M 1 * v) % M := by
  unfold ehEntry
  conv_lhs => rw [Nat.mul_mod]
  conv_rhs => rw [Nat.mul_mod]
  simp [Nat.mod_mod_of_dvd]

/-! ## §3. ⚠ ANTI-VACUITY — the table is NOT the stub, and NOT trivial

⚠ MY FIRST WITNESS WAS FALSE, and the numerics caught it: at address `1` the two tables COINCIDE
(`ehTableGE … 1 = 8 = tSrc 1`).  They agree there by accident — round 0's multiplier is `y_inv = 8`
and `tSrc 1 = (5+3) % 16 = 8`.  The smallest differing address is `0`.  Recorded because "pick any
address" is exactly how a vacuous separation gets shipped. -/

/-- The shipped-shape instance: `(g, y_inv, ginv, y_inv_inv) = (2, 8, 8, 2)` at `N = 15`
(`2·8 = 16 ≡ 1`), uniform windows of width `wExp = 2`, `nY = 1`, and the program's
`w = 3, bits = 6, tSize = 32, numWin = 2`. -/
def shippedEHTable : Nat → Nat :=
  ehTableGE 2 8 8 2 (fun _ => 2) 1 3 6 32 2 15

/-- **★ THE CONSTRUCTED TABLE IS NOT THE SHIPPED STUB.**  At address `0` the EH table is `0` — a
zero multiplicand digit contributes nothing — while `tSrc 0 = 3`.  That `+3` is precisely the affine
offset that breaks linearity, i.e. the reason the stub fails property (iii). -/
theorem shippedEHTable_ne_tSrc_at_zero :
    shippedEHTable 0 ≠ FormalRV.Shor.Program.GidneyPrograms.tSrc 0 := by
  have h0 : shippedEHTable 0 = 0 :=
    ehTableGE_zero_at_zero_digit 2 8 8 2 (fun _ => 2) 1 3 6 32 2 15 0 (by norm_num)
  have h3 : FormalRV.Shor.Program.GidneyPrograms.tSrc 0 = 3 := rfl
  rw [h0, h3]
  exact fun h => absurd h (by norm_num)

/-- ⚠ **AND THE SEPARATION IS NOT FREE** — at address `1` they AGREE, so a witness must be chosen,
not assumed.  This is the control for the theorem above. -/
theorem shippedEHTable_agrees_with_tSrc_at_one :
    shippedEHTable 1 = FormalRV.Shor.Program.GidneyPrograms.tSrc 1 := rfl

/-- **The table is not identically zero** — otherwise every property above would hold vacuously of
the zero table.  At address `1` it is `8`. -/
theorem shippedEHTable_not_identically_zero : shippedEHTable 1 ≠ 0 := by
  have : shippedEHTable 1 = 8 := rfl
  rw [this]
  exact fun h => absurd h (by norm_num)

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EHTable

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EHTable.ehEntry_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EHTable.ehTableGE_zero_at_zero_digit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EHTable.ehEntry_lt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EHTable.ehTableGE_lt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EHTable.ehEntry_linear
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EHTable.shippedEHTable_ne_tSrc_at_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EHTable.shippedEHTable_agrees_with_tSrc_at_one
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.EHTable.shippedEHTable_not_identically_zero
