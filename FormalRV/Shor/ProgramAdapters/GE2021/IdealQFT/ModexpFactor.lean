/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **GAP G2 — THE MODEXP FACTOR.  THE DECIDING QUESTION IS ANSWERED, AND THE ANSWER IS
  "GENUINELY DIFFERENT".**

  `ChannelIdentification` §6 named `ModexpFactorMatches` and listed five structural mismatches
  without deciding whether they were presentation or object.  The question this module answers is
  the one that decides that:

      Is the program's `numMults`-fold the SAME SCHEDULE as the Audit column's `(nY + nX)`-rung
      `mixedScheduleV` fold, at matched parameters?

  It was attacked numerically first (`.recycle_design/validate_modexp_schedule.py`, 34 checks / 15
  firing negative controls), then the parts that survive as theorems were transcribed here.

  ## THE ANSWER, IN FOUR LINES

  | column | matchedS verdict |
  |---|---|
  | exponent rungs — COUNT and WIDTHS | ★ AGREE: `numWindows 2 2 + numWindows 4 2 = 3 = numMults`, all windows width `2 = wExp` |
  | exponent rungs — ORDER | ⚠ DIFFER, by the CYCLIC SHIFT `t = (m + nY) % (nY+nX)`; §2 gives it, and §2 also shows it flips the `(m+pass)%2` register alternation of every rung |
  | multiplicand windows | ⚠ DIFFER: `mulNumWin 17 3 = 6` windows of widths `[3,3,3,3,3,2]` against the runway chain's `numWinMul = 8` of width `wMul = 1` (the FLAT chain's `numWin = 2` no longer drives this loop — 2026-08-13 split) |
  | lookup ADDRESS layout | ⚠ TRANSPOSED: the audit loads the multiplicand digit LOW, the shipped `gLaRwAtLoaded` loads the exponent digit LOW |
  | lookup TABLE CONTENT | ⚠⚠ **DECISIVE** — §5 |

  At `witnessS` the exponent column does not even survive at the level of counts: the audit's window
  widths are `[3, 5, 4]` (a partial last window in each register) while the program tiles uniformly,
  and NO admissible `wExp` reproduces `3` rungs (§3).

  ## ⚠⚠★★★★★★ §5 IS THE ONE THAT SETTLES IT — THE SHIPPED TABLE HAS NO ARITHMETIC IN IT

  The program's modexp chain carries no base, no modulus and no inverse anywhere in its syntax:
  `gLaRwAtLoaded`'s parameter list is pure geometry, and the ONLY carrier of arithmetic is the array
  `arrs "T"`, read as `idx "T" (tOff + base)` by `unaryQROMSegCoh` (`GidneyPrograms.lean:281`).
  ⚠ Those two sentences are a READING of the shipped parameter lists, not theorems in this file;
  what IS a theorem is `shipped_table_binding_is_tSrc` and everything that follows from it.
  And the shipped binding is

      arrs "T" = tSrc = fun a => (5·a + 3 + 9·(a / 16)) % 16          (`GidneyPrograms.lean:1431`)

  — a synthetic non-periodic TEST function, chosen (its own comment says so) so that "every axis is
  observable".  It mentions neither `N` nor `g` nor `y_inv`.

  `shipped_table_is_not_an_EH_lookup_table` turns that into an unconditional theorem, in the form
  that needs no wire map, no address convention and no parameter matching:

  * EVERY EH lookup table — forward (`expTableModNMul`) or inverse (`expTableInvModNMul`), at EVERY
    base, modulus, window width, window offset and exponent width — is **ZERO at address 0**
    (multiplicand digit zero: the pass adds nothing);
  * the shipped table is **NONZERO at the all-zero address of every shipped slice** — after the
    2026-08-13 `numWinMul` split there are `numMults · 2 · numWinMul = 3·2·8 = 48` of them, not the
    12 this header used to name; and `tSrc (32·s) = (178·s + 3) % 16` is odd for EVERY `s`, so the
    claim is now proved unbounded rather than re-bounded.

  Address `0` is address `0` under either bit order, so this does not depend on the §4
  transposition.  ⇒ the identification fails on ARITHMETIC, before any circuit-shape question.

  ⚠ AND THE ANTI-VACUITY, BOTH WAYS.  `eh_table_is_not_identically_zero` /
  `eh_inv_table_is_not_identically_zero` exhibit nonzero entries of the very same families, so §5's
  "zero at address 0" is a statement about the ADDRESS and not about a degenerate table family; and
  the repo's OWN arithmetic-carrying array `GidneyWeld.roundArr` (`GidneyWeld.lean:572-582`, built
  from `expTable`/`expTableInv`, sliced at `((2k+h)·numWinMul + j)·tSize + a` — the program's own
  `tOff` formula) shows exactly what a table with arithmetic in it looks like.  The shipped `arrs`
  is not it.

  ## ⚠ WHAT THIS DOES **NOT** PROVE

  `ModexpFactorMatches` is a `c_equiv` of CHANNELS.  Nothing here refutes it as such: going from
  "the two lookup tables differ at an address" to "the two channels differ" needs a channel
  inequality that no lemma in this repo supplies (§6).  What IS established is that every
  leaf-wise route to it is closed at the shipped `arrs`, and that the four structural columns
  disagree in the four specific, located ways above.  An honest PARTIAL.

  Kernel-clean: no `sorry` / `admit` / `decide` / `native_decide` / new axiom; `#verify_clean` on
  every deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.EHWindowStepMeasuredUnary
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open GExpr Circ
open FormalRV.Shor.Program.GidneyPrograms (arrs tSrc gidneyGadgets)
open FormalRV.Shor.Program.GE2021IdealQFT (idealEnv idealEnvG)
open FormalRV.Shor.WindowedCircuit (copyWindowAt)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW numWindows widthsOf concatWidths mixedScheduleV mixedInvScheduleV)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow
  (mulWidths mulNumWin expTableModNMul prefixW_mulWidths)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (expTableInvModNMul)
open FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary (expWindowStepOfAtMulMeasuredUnary)
open FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting (matchedS)
open FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous (witnessS)

set_option autoImplicit false

/-! ## §0. THE TWO SIDES, READ OUT OF THE SHIPPED OBJECTS.

Everything downstream is stated against these, never against a transcription. -/

/-- The shipped program's exponent/multiplicand constants, read out of `idealEnvG` by
`GExpr.eval` — the same evaluator `Circ.instantiate` uses. -/
theorem shipped_exponent_constants :
    (var "numMults").eval idealEnvG arrs = 3
    ∧ (var "wExp").eval idealEnvG arrs = 2
    ∧ (var "nExp").eval idealEnvG arrs = 6
    ∧ (var "nA").eval idealEnvG arrs = 4
    ∧ (var "numWin").eval idealEnvG arrs = 2
    ∧ (var "numWinMul").eval idealEnvG arrs = 8
    ∧ (var "wMul").eval idealEnvG arrs = 1
    ∧ (var "tSize").eval idealEnvG arrs = 32
    ∧ (var "bits").eval idealEnvG arrs = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ★ **THE PROGRAM'S BLOCK SPLIT IS THE EKERÅ–HÅSTAD REGISTER SPLIT AT `matchedS`.**  The shipped
`nA = 4` is `ℓ + m` and the remainder `nExp − nA = 2` is `ℓ`.

⚠ STATED EXACTLY.  What is PROVED is that the two block WIDTHS are `ℓ+m` and `ℓ` in that order, and
that those two numbers DIFFER at `matchedS` (third conjunct).  The identification "block A carries
the `g`-exponent `x`" is the inference from that width match — and at `matchedS` the inference is
forced, because `x` has `ℓ+m = 4` bits and `y` has `ℓ = 2`, so no other assignment fits.  (It also
agrees with `U_post`, whose FIRST block is `prefixW wX nX = ℓ+m`; `ChannelIdentification` §5.)  This
is what makes §2's order claim a comparison and not an equivocation. -/
theorem program_blocks_are_the_two_EH_registers :
    (var "nA").eval idealEnvG arrs = matchedS.ℓ + matchedS.m
    ∧ (var "nExp").eval idealEnvG arrs - (var "nA").eval idealEnvG arrs = matchedS.ℓ
    ∧ matchedS.ℓ + matchedS.m ≠ matchedS.ℓ := by
  refine ⟨rfl, rfl, ?_⟩
  have h1 : matchedS.ℓ = 2 := rfl
  have h2 : matchedS.m = 2 := rfl
  omega

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.shipped_exponent_constants
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.program_blocks_are_the_two_EH_registers

/-! ## §1. ★★★★★ THE EXPONENT COLUMN AT `matchedS` — COUNT AND WIDTHS **AGREE**. -/

/-- ★★★★★ **THE RUNG COUNT AGREES.**  The audit's `nY + nX` and the program's `numMults` are both
`3` at `matchedS` / `idealEnvG`.  This is the one place in the whole seam where a shape number
matches on the nose, and it is why the schedule question was worth asking rather than assumed. -/
theorem matched_rung_count_is_the_program_numMults :
    numWindows matchedS.ℓ 2 + numWindows (matchedS.ℓ + matchedS.m) 2 = 3
    ∧ (var "numMults").eval idealEnvG arrs = 3 :=
  ⟨rfl, rfl⟩

/-- ★★★★ **AND SO DO THE RUNG WIDTHS.**  Every audit exponent window at `matchedS` has width `2`,
which is the program's uniform `wExp`.  At `matchedS` the two registers are exactly tiled
(`2 % 2 = 0`, `4 % 2 = 0`), so no partial window appears — that is exactly the condition
`MatchedProgramSetting`'s header says the program's model forces. -/
theorem matched_rung_widths_are_the_program_wExp (k : Nat) (hk : k < 3) :
    concatWidths (widthsOf matchedS.ℓ 2) (widthsOf (matchedS.ℓ + matchedS.m) 2)
        (numWindows matchedS.ℓ 2) k = (var "wExp").eval idealEnvG arrs := by
  interval_cases k <;> rfl

/-- ⚠★★★★ **THE COUNT AGREEMENT IS ATTRIBUTABLE TO `wEmax = wExp`, NOT AUTOMATIC.**  At
`wEmax = 1` the audit needs `6` rungs against the program's `3`.  So `matched_rung_count_…` is not
a coincidence of `matchedS`'s `ℓ`, `m` alone — it is the window-width match doing the work, and
`MatchedProgramSetting` was built to arrange exactly that. -/
theorem the_rung_count_agreement_is_attributable_to_the_window_width :
    numWindows matchedS.ℓ 1 + numWindows (matchedS.ℓ + matchedS.m) 1 = 6
    ∧ numWindows matchedS.ℓ 1 + numWindows (matchedS.ℓ + matchedS.m) 1
        ≠ (var "numMults").eval idealEnvG arrs := by
  refine ⟨rfl, ?_⟩
  have ha : numWindows matchedS.ℓ 1 + numWindows (matchedS.ℓ + matchedS.m) 1 = 6 := rfl
  have hb : (var "numMults").eval idealEnvG arrs = 3 := rfl
  omega

/-- The audit's base at rung `k` is a `y_inv` power below `nY`.  Trivial from `mixedScheduleV`, but
stated because §2's order claim is about WHICH base sits at which index. -/
theorem audit_base_is_y_inv_below_nY (g y_inv : Nat) (wC : ℕ → ℕ) (nY k : Nat) (h : k < nY) :
    mixedScheduleV g y_inv wC nY k = y_inv ^ (2 ^ prefixW wC k) := by
  simp only [mixedScheduleV, if_pos h]

/-- …and a `g` power at or above `nY`. -/
theorem audit_base_is_g_at_or_above_nY (g y_inv : Nat) (wC : ℕ → ℕ) (nY k : Nat) (h : ¬ k < nY) :
    mixedScheduleV g y_inv wC nY k = g ^ (2 ^ (prefixW wC k - prefixW wC nY)) := by
  simp only [mixedScheduleV, if_neg h]

/-- The same two facts for the INVERSE schedule (the audit's second pass). -/
theorem audit_inv_base_split (ginv y_inv_inv : Nat) (wC : ℕ → ℕ) (nY k : Nat) :
    (k < nY → mixedInvScheduleV ginv y_inv_inv wC nY k = y_inv_inv ^ (2 ^ prefixW wC k))
    ∧ (¬ k < nY → mixedInvScheduleV ginv y_inv_inv wC nY k
        = ginv ^ (2 ^ (prefixW wC k - prefixW wC nY))) :=
  ⟨fun h => by simp only [mixedInvScheduleV, if_pos h],
   fun h => by simp only [mixedInvScheduleV, if_neg h]⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.matched_rung_count_is_the_program_numMults
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.matched_rung_widths_are_the_program_wExp
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.the_rung_count_agreement_is_attributable_to_the_window_width
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.audit_base_is_y_inv_below_nY
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.audit_base_is_g_at_or_above_nY
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.audit_inv_base_split

/-! ## §2. ⚠★★★★★ THE ORDER **DIFFERS**, AND THE REINDEXING IS A CYCLIC SHIFT.

The audit's concatenated exponent is `x·2^(prefixW wY nY) + y` (`EHPartialWindow.windowV_concat_low`
/ `_high`), so its LOW windows are the `y_inv` ones: the ordered base sequence is
`[y_inv, g, g]` at `matchedS`.  The program's exponent register holds `e1` (block A, the `ℓ+m`-wide
one) in its LOW `nA` bits and `e2` (block B, `ℓ`-wide) above — so its ordered sequence is
`[x, x, y]`.  §0's `program_blocks_are_the_two_EH_registers` is what identifies the blocks.

⇒ THE TWO ORDERS ARE RELATED BY `t = (m + nY) % (nY + nX)` — a rotation, not a relabelling.

⚠ **WHY THE COMPARISON IS LEGITIMATE DESPITE THE WIRE MAP BEING OPEN.**  Both sides index their
exponent windows by a MONOTONE offset into one register: the audit at `eBase + prefixW wC k`, the
program at `expWire + m·wExp`.  `WireMap.wireMap_is_not_injective` establishes that a `toBaseCom`
wire map is a TRANSLATION, and a translation is order-preserving — so whatever the (still
undischarged) offset turns out to be, it carries program rung `m` to audit rung `m`, and the
block-order comparison below is not hostage to it. -/

/-- The program's rung `m` reads its SECOND exponent block (`e2`, the `ℓ`-wide one) exactly when its
window base has reached `nA`. -/
def progRungIsSecondBlock (m : Nat) : Prop :=
  (var "nA").eval idealEnvG arrs ≤ m * (var "wExp").eval idealEnvG arrs

/-- The audit's rung `t` is a `y_inv` rung exactly when `t < nY`. -/
def auditRungIsYBase (t : Nat) : Prop := t < numWindows matchedS.ℓ 2

/-- ★★★★★★ **THE REINDEXING, GIVEN EXPLICITLY.**  The cyclic shift by `nY` carries the program's
rung order onto the audit's, at every rung.

Read exactly: this says the two orderings agree AFTER rotating by `nY`; it does NOT say the two
folds are equal, and §2's next two theorems are the reasons it is not a free move. -/
theorem the_reindexing_is_the_cyclic_shift_by_nY (m : Nat) (hm : m < 3) :
    progRungIsSecondBlock m
      ↔ auditRungIsYBase ((m + numWindows matchedS.ℓ 2)
          % (numWindows matchedS.ℓ 2 + numWindows (matchedS.ℓ + matchedS.m) 2)) := by
  show (4 : Nat) ≤ m * 2 ↔ (m + 1) % 3 < 1
  interval_cases m <;> omega

/-- ⚠★★★★★ **THE NEGATIVE CONTROL, AS A THEOREM — THE IDENTITY REINDEXING FAILS.**  Without the
shift the two orders disagree already at rung `0`: the program's rung `0` is an `x` rung, the
audit's is a `y_inv` rung.  So `the_reindexing_is_the_cyclic_shift_by_nY` is not vacuously true of
any map. -/
theorem the_identity_reindexing_fails :
    ¬ (∀ m, m < 3 → (progRungIsSecondBlock m ↔ auditRungIsYBase m)) := by
  intro h
  have h0 := (h 0 (by omega)).mpr (show auditRungIsYBase 0 from by
    show (0 : Nat) < 1
    omega)
  exact absurd h0 (by show ¬ ((4 : Nat) ≤ 0 * 2); omega)

/-- ⚠★★★★★ **AND THE SHIFT IS NOT FREE: IT FLIPS THE REGISTER ALTERNATION OF EVERY RUNG.**

The program chooses source/target by the parity of `m + pass`
(`GE2021Paper.lean:386`: `pBase + ((m+pass) % 2)·(wBase − pBase)`), and the accumulated parity is
absorbed at readout (`numMults % 2`).  Shifting the rung index by `nY = 1` flips that parity at
every rung and every pass, so the rotation cannot be applied to the schedule alone — it drags the
register assignment with it.  This is `ChannelIdentification` §6's mismatch (2), sharpened from
"different presentation" to "the fix for mismatch (1) breaks mismatch (2)". -/
theorem the_shift_flips_the_register_alternation (m pass : Nat) :
    ((m + numWindows matchedS.ℓ 2) + pass) % 2 ≠ (m + pass) % 2 := by
  show (m + 1 + pass) % 2 ≠ (m + pass) % 2
  omega

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.the_reindexing_is_the_cyclic_shift_by_nY
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.the_identity_reindexing_fails
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.the_shift_flips_the_register_alternation

/-! ## §3. ⚠★★★★★ AT `witnessS` THE EXPONENT COLUMN DOES NOT EVEN AGREE ON COUNTS. -/

/-- ⚠★★★★★ **THE AUDIT'S EXPONENT WINDOWS AT `witnessS` ARE `[3, 5, 4]` — THREE DIFFERENT WIDTHS.**
Both registers have a partial last window (`3 % 5 = 3`, `9 % 5 = 4`), which is exactly what
`widthsOf`/`numWindows` are for and exactly what the program's model has no room for. -/
theorem witness_rung_widths_are_3_5_4 :
    concatWidths (widthsOf witnessS.ℓ 5) (widthsOf (witnessS.ℓ + witnessS.m) 5)
        (numWindows witnessS.ℓ 5) 0 = 3
    ∧ concatWidths (widthsOf witnessS.ℓ 5) (widthsOf (witnessS.ℓ + witnessS.m) 5)
        (numWindows witnessS.ℓ 5) 1 = 5
    ∧ concatWidths (widthsOf witnessS.ℓ 5) (widthsOf (witnessS.ℓ + witnessS.m) 5)
        (numWindows witnessS.ℓ 5) 2 = 4 :=
  ⟨rfl, rfl, rfl⟩

/-- ⚠★★★★★ **NO UNIFORM WINDOW WIDTH REPRODUCES THEM.**  The program's `wExp` is a single scalar,
so the program cannot express the audit's `witnessS` schedule at all. -/
theorem no_uniform_wExp_reproduces_the_witness_widths :
    ¬ ∃ wE : Nat, ∀ k, k < 3 →
        concatWidths (widthsOf witnessS.ℓ 5) (widthsOf (witnessS.ℓ + witnessS.m) 5)
          (numWindows witnessS.ℓ 5) k = wE := by
  rintro ⟨wE, h⟩
  have h0 : (3 : Nat) = wE := by
    rw [← h 0 (by omega)]; exact witness_rung_widths_are_3_5_4.1.symm
  have h1 : (5 : Nat) = wE := by
    rw [← h 1 (by omega)]; exact witness_rung_widths_are_3_5_4.2.1.symm
  omega

/-- ⚠★★★★★ **AND THE RUNG COUNT IS UNREACHABLE TOO.**  The program tiles both exponent registers
exactly (`GE2021Paper.lean:1300-1301` guards `nExp = numMults · wExp`; the cross-block read repair
adds `nA % wExp = 0`), so at `witnessS` only `wExp ∈ {1, 3}` is admissible, giving `12` or `4`
rungs — never the audit's `3`. -/
theorem no_admissible_wExp_reproduces_the_witness_rung_count (w : Nat)
    (hw : 0 < w) (hle : w ≤ 5)
    (hA : (witnessS.ℓ + witnessS.m) % w = 0) (hB : witnessS.ℓ % w = 0) :
    (2 * witnessS.ℓ + witnessS.m) / w
      ≠ numWindows witnessS.ℓ 5 + numWindows (witnessS.ℓ + witnessS.m) 5 := by
  have hn : numWindows witnessS.ℓ 5 + numWindows (witnessS.ℓ + witnessS.m) 5 = 3 := rfl
  have h9 : witnessS.ℓ + witnessS.m = 9 := rfl
  have h3 : witnessS.ℓ = 3 := rfl
  have h12 : 2 * witnessS.ℓ + witnessS.m = 12 := rfl
  rw [hn, h12]
  rw [h9] at hA
  rw [h3] at hB
  interval_cases w <;> omega

/-- ⚠★★★★ **THE HYPOTHESIS BUNDLE ABOVE IS INHABITED (V-anti-vacuity).**  `w = 3` satisfies all
four side conditions, so `no_admissible_wExp_reproduces_the_witness_rung_count` is a real
quantified statement and not a theorem about an empty set — and at `w = 3` the program would run
`12 / 3 = 4` rungs against the audit's `3`. -/
theorem the_witness_wExp_constraints_are_satisfiable :
    (0 : Nat) < 3 ∧ (3 : Nat) ≤ 5
    ∧ (witnessS.ℓ + witnessS.m) % 3 = 0 ∧ witnessS.ℓ % 3 = 0
    ∧ (2 * witnessS.ℓ + witnessS.m) / 3 = 4 :=
  ⟨by omega, by omega, rfl, rfl, rfl⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.witness_rung_widths_are_3_5_4
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.no_uniform_wExp_reproduces_the_witness_widths
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.no_admissible_wExp_reproduces_the_witness_rung_count
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.the_witness_wExp_constraints_are_satisfiable

/-! ## §4. ⚠★★★★ THE MULTIPLICAND COLUMN AND THE ADDRESS ORDER. -/

/-- ⚠★★★★ **THE MULTIPLICAND COLUMN DISAGREES AT `matchedS`.**  Six audit windows of widths
`[3,3,3,3,3,2]` tiling `cm + rest = 17` exactly, against the program's windows of width
`wMul = 1`.  Not a reindexing: different tilings of different registers.

⚠ **BOTH PROGRAM COLUMNS ARE NAMED, 2026-08-13.**  Since the `numWinMul` split there are two window
counts and only ONE of them drives the runway multiply-add: `numWinMul = 8` is the loop bound of
`gMultiplyAddRwLoaded` (`program_table_slice_index_is_rung_pass_window`), while `numWin = 2` drives
only the FLAT chain.  The disagreement is asserted against BOTH (`6 ≠ 8` and `6 ≠ 2`) so that the
claim cannot be read as being about the loop the program no longer runs.

⚠ Note the middle conjuncts especially: `numWin · wMul = 2 ≠ 6 = bits` AND
`numWinMul · wMul = 8 ≠ 6 = bits`, so the SHIPPED environment's multiplicand column does not tile
the program's OWN accumulator under either reading — it under-covers on the flat count and
over-covers on the runway count.  That is an internal degeneracy of the toy environment,
independent of the audit. -/
theorem matched_multiplicand_column_disagrees :
    mulNumWin 17 3 = 6
    ∧ prefixW (mulWidths 17 3) (mulNumWin 17 3) = 17
    ∧ (var "numWin").eval idealEnvG arrs * (var "wMul").eval idealEnvG arrs = 2
    ∧ (var "numWinMul").eval idealEnvG arrs * (var "wMul").eval idealEnvG arrs = 8
    ∧ (var "bits").eval idealEnvG arrs = 6
    ∧ mulNumWin 17 3 ≠ (var "numWin").eval idealEnvG arrs
    ∧ mulNumWin 17 3 ≠ (var "numWinMul").eval idealEnvG arrs := by
  refine ⟨rfl, prefixW_mulWidths 17 3 (by omega), rfl, rfl, rfl, ?_, ?_⟩
  · have ha : mulNumWin 17 3 = 6 := rfl
    have hb : (var "numWin").eval idealEnvG arrs = 2 := rfl
    omega
  · have ha : mulNumWin 17 3 = 6 := rfl
    have hb : (var "numWinMul").eval idealEnvG arrs = 8 := rfl
    omega

/-- The audit's six multiplicand widths, exhibited (the last one is the partial window). -/
theorem matched_mul_widths_are_3_3_3_3_3_2 :
    mulWidths 17 3 0 = 3 ∧ mulWidths 17 3 4 = 3 ∧ mulWidths 17 3 5 = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- ⚠★★★★★ **THE ADDRESS BIT ORDER IS TRANSPOSED — audit side.**  `rfl` against
`EHWindowStepMeasuredUnary.expWindowStepOfAtMulMeasuredUnary`: the MULTIPLICAND digit is copied to
address offset `0` and the EXPONENT digit to address offset `wMj`.  Both copy destinations are
pinned, so this is not a statement about a lookalike. -/
theorem audit_address_puts_the_multiplicand_digit_low
    (dim wEmax wMmax wk wMj bits q_start w1 w2 yBase eBase eOff jOff : Nat) (T : Nat → Nat) :
    ∃ mid post1 post2 : BaseCom dim,
      expWindowStepOfAtMulMeasuredUnary dim wEmax wMmax wk wMj bits q_start w1 w2
          yBase eBase eOff jOff T
        = Com.useq (Com.useq (Com.useq (Com.useq
            (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim (copyWindowAt wMj (yBase + jOff) 0 0)))
            (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim (copyWindowAt wk (eBase + eOff) 0 wMj))))
            mid) post1) post2 :=
  ⟨_, _, _, rfl⟩

/-- ⚠★★★★★ **…AND THE SHIPPED PROGRAM GADGET DOES THE OPPOSITE.**  `rfl` against
`idealEnv.find "gLaRwAtLoaded"`: the EXPONENT digit goes to the address base `A` and the
MULTIPLICAND digit to `A + wExp`.  The two destinations share the same `A`, so the offset `wExp` is
the whole of the difference — this is a genuine transposition, not two unrelated layouts. -/
theorem program_address_puts_the_exponent_digit_low :
    ∃ (A : GExpr) (tail : Circ),
      ((idealEnv.find "gLaRwAtLoaded").map (·.body))
        = some (Circ.call "copyWindowTo" [var "wExp", var "eBase", var "eWin", A] MapExpr.idM
            ⨾ Circ.call "copyWindowTo" [var "wMul", var "srcBase", var "k", add A (var "wExp")] MapExpr.idM
            ⨾ tail) :=
  ⟨_, _, rfl⟩

/-- ⚠★★★★ **THE PROGRAM'S OWN FLAT SIBLING AGREES WITH THE AUDIT, NOT WITH `gLaRwAtLoaded`.**

`gidneyGadgets.find "expWindowStep"` — the unloaded windowed-multiply step that `GidneyWeld.lean`
`#guard`s against the repo's `expWindowStepOf cuccaroAdder` — copies the MULTIPLICAND window to
offset `0` and the EXPONENT window to offset `wM`, i.e. the audit's convention.  So the
transposition is not a repo-wide convention: the shipped loaded-runway chain disagrees with its own
sibling.  ⇒ the address order is an isolated, locatable difference in ONE gadget. -/
theorem the_flat_sibling_uses_the_audit_address_order :
    ∃ tail : Circ,
      ((gidneyGadgets.find "expWindowStep").map (·.body))
        = some (Circ.call "copyWindowAt" [var "wM", var "yBase", var "j", lit 0] MapExpr.idM
            ⨾ Circ.call "copyWindowAt" [var "wE", var "eBase", var "k", var "wM"] MapExpr.idM
            ⨾ tail) :=
  ⟨_, rfl⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.matched_multiplicand_column_disagrees
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.matched_mul_widths_are_3_3_3_3_3_2
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.audit_address_puts_the_multiplicand_digit_low
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.program_address_puts_the_exponent_digit_low
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.the_flat_sibling_uses_the_audit_address_order

/-! ## §5. ⚠⚠★★★★★★ THE TABLE — THE DECISIVE OBSTRUCTION. -/

/-- ★ **THE TABLE SLICE INDEX IS `((2m + pass)·numWinMul + k)·tSize`** — `rfl` against
`idealEnv.find "gMultiplyAddRwLoaded"`, argument slot `14` (`tOff`).  So the program's slice
addressing IS the audit's `(rung, forward/inverse pass, multiplicand window)` triple; the
correspondence question is about the CONTENT of the slice, not about how slices are indexed.  Slot
`6` (`srcBase`) is pinned too, so §2's parity claim is anchored to the shipped syntax.

⚠ **RESTATED 2026-08-13 FOR THE `numWinMul` PARAMETER SPLIT.**  Both the loop bound and the slice
STRIDE were `numWin` before the split and are `numWinMul` after it
(`GE2021Paper.lean:412`, `:420`).  The stride HAD to move with the bound: with `k < numWinMul` a
stride of `numWin < numWinMul` aliases slices across passes — at `fullEnvG`, `(m,pass,k) = (0,0,2)`
and `(0,1,0)` would both address row `2·tSize`.  This module's previous transcription named
`numWin` in both places and the `rfl` failed (MEASURED: `Application type mismatch … rfl`
at `:431`), so this site ERRORED rather than mis-binding — there is no `.call` here whose
`params.zip args` could truncate. -/
theorem program_table_slice_index_is_rung_pass_window :
    ∃ a : List GExpr,
      ((idealEnv.find "gMultiplyAddRwLoaded").map (·.body))
          = some (forRange "k" (lit 0) (var "numWinMul") (Circ.call "gLaRwAtLoaded" a MapExpr.idM))
      ∧ a[14]? = some (mul (add (mul (add (mul (lit 2) (var "m")) (var "pass")) (var "numWinMul"))
                             (var "k")) (var "tSize"))
      ∧ a[6]? = some (add (var "pBase")
                        (mul (mod (add (var "m") (var "pass")) (lit 2))
                             (sub (var "wBase") (var "pBase")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★★★ **THE FORTY-EIGHT SLICE ORIGINS ARE EXACTLY `32·s` FOR `s < 48`.**  Feeding the slice-index
expression pinned above with the SHIPPED `numWinMul = 8` and `tSize = 32`, and the shipped loop
bounds (`numMults = 3` rungs, two passes, `numWinMul = 8` runway windows), the all-zero address of
slice `(m, pass, k)` sits at `32·((2m+pass)·8 + k)` with the index `< 48`.

⚠ **THE NUMBERS MOVED, THE CLAIM DID NOT.**  Before the `numWinMul` split the loop ran `numWin = 2`
windows and there were `3·2·2 = 12` slices; the runway chain now runs `numWinMul = 8` and there are
`3·2·8 = 48`.  The old `< 12` bound is FALSE of the shipped program and is restated here with the
true count rather than weakened away. -/
theorem the_shipped_slice_origins_are_32_times_s (m p k : Nat)
    (hm : m < 3) (hp : p < 2) (hk : k < 8) :
    ((2 * m + p) * (var "numWinMul").eval idealEnvG arrs + k) * (var "tSize").eval idealEnvG arrs
        = 32 * ((2 * m + p) * 8 + k)
    ∧ (2 * m + p) * 8 + k < 48 := by
  have h1 : (var "numWinMul").eval idealEnvG arrs = 8 := rfl
  have h2 : (var "tSize").eval idealEnvG arrs = 32 := rfl
  rw [h1, h2]
  omega

/-- ⚠★★★★ **AND THE OLD TWELVE-SLICE BOUND IS NOW FALSE — a NEGATIVE CONTROL, not a deletion.**
At the shipped parameters the last rung's last runway window sits at slice index `47`, so the
`s < 12` this module used to assert is refuted by an explicit witness (`m = 2`, `pass = 1`,
`k = 7`).  Recorded so the restatement above cannot be mistaken for a cosmetic renaming. -/
theorem the_old_twelve_slice_bound_is_refuted :
    ¬ ((2 * 2 + 1) * (var "numWinMul").eval idealEnvG arrs + 7 < 12) := by
  have h1 : (var "numWinMul").eval idealEnvG arrs = 8 := rfl
  rw [h1]
  omega

/-- **THE SHIPPED TABLE BINDING.**  `idx "T"` under `arrs` IS `tSrc`, at every index and every
`VarEnv` — `GExpr.eval`'s `.idx` arm resolves through the shipped `ArrEnv`.  Without this the §5
headline would be about a function nothing reads. -/
theorem shipped_table_binding_is_tSrc (a : Nat) (env : VarEnv) :
    (idx "T" (lit a)).eval env arrs = tSrc a := rfl

/-- ★★★★★ **EVERY FORWARD EH TABLE VANISHES AT ADDRESS `0`.**  At the all-zero address the
multiplicand digit is `0`, so the windowed pass adds `0`.  Unconditional in the base, the modulus,
the window width, the window offset and the exponent width. -/
theorem ehTable_vanishes_at_the_zero_address (g_k N wMj offj wk : Nat) :
    expTableModNMul g_k N wMj offj wk 0 = 0 := by
  unfold expTableModNMul
  simp

/-- ★★★★★ **AND SO DOES EVERY INVERSE EH TABLE.** -/
theorem ehInvTable_vanishes_at_the_zero_address (g_kinv N wMj offj wk : Nat) :
    expTableInvModNMul g_kinv N wMj offj wk 0 = 0 := by
  unfold expTableInvModNMul
  simp

/-- ⚠★★★★ **ANTI-VACUITY (V2), FORWARD.**  The same family is NOT identically zero — one entry of
`expTableModNMul 2 5 1 0 1` is `2`.  So `ehTable_vanishes_at_the_zero_address` is a statement about
the ADDRESS, not about a degenerate table family. -/
theorem eh_table_is_not_identically_zero : expTableModNMul 2 5 1 0 1 3 = 2 := rfl

/-- ⚠★★★★ **ANTI-VACUITY (V2), INVERSE.** -/
theorem eh_inv_table_is_not_identically_zero : expTableInvModNMul 2 5 1 0 1 3 = 3 := rfl

/-- ⚠★★★★★ **THE SHIPPED TABLE IS NONZERO AT THE ALL-ZERO ADDRESS OF EVERY SHIPPED SLICE.**
The shipped slices are `tOff = 32·s` for `s < 48` (`numMults = 3`, two passes, `numWinMul = 8`,
`tSize = 32`).

⚠ **RESTATED 2026-08-13.**  The old form was bounded at `s < 12` and discharged by
`interval_cases`; after the `numWinMul` split the shipped slice count is `48`, so that bound is
FALSE of the shipped program (`the_old_twelve_slice_bound_is_refuted`).  Rather than re-bound a
number that goes stale at the next re-split, the arithmetic is now proved for EVERY `s`:
`tSrc (32·s) = (5·32·s + 3 + 9·2·s) % 16 = (178·s + 3) % 16`, whose argument is ODD, so it is never
`0` and in particular never `0` at any of the 48 shipped origins. -/
theorem shipped_table_is_nonzero_at_every_slice_origin (s : Nat) :
    tSrc (32 * s) ≠ 0 := by
  have h : 32 * s / 16 = 2 * s := by omega
  show (5 * (32 * s) + 3 + 9 * (32 * s / 16)) % 16 ≠ 0
  rw [h]
  omega

/-- ★★★★★★ **THE DELIVERABLE — THE SHIPPED LOOKUP TABLE IS NOT AN EKERÅ–HÅSTAD TABLE, AT ANY
SLICE, FOR ANY PARAMETERS, IN EITHER DIRECTION.**

At the all-zero address of every one of the forty-eight shipped table slices — and in fact at
`32·s` for EVERY `s`, see the erratum on the lemma above — the program's table entry differs from
EVERY entry of the EH lookup families: forward and inverse, at every base, modulus, window width,
window offset and exponent width.

⚠ WHY THIS FORM AND NOT ANOTHER.  Address `0` is address `0` under either bit order, so this
statement is independent of §4's transposition; it quantifies over all EH parameters, so it is
independent of the wire map and of any parameter matching; and it names the SHIPPED array binding
(`shipped_table_binding_is_tSrc`) and the SHIPPED slice stride, so it is not about a lookalike
table.  ⇒ every leaf-wise route to `ModexpFactorMatches` is closed at the shipped `arrs`, on
arithmetic grounds, before any circuit-shape question is asked.

⚠ AND WHAT IT IS NOT.  It is NOT `¬ ModexpFactorMatches`; see §6. -/
theorem shipped_table_is_not_an_EH_lookup_table (s : Nat)
    (g_k N wMj offj wk : Nat) (env : VarEnv) :
    (idx "T" (lit (32 * s))).eval env arrs ≠ expTableModNMul g_k N wMj offj wk 0
    ∧ (idx "T" (lit (32 * s))).eval env arrs ≠ expTableInvModNMul g_k N wMj offj wk 0 := by
  rw [shipped_table_binding_is_tSrc, ehTable_vanishes_at_the_zero_address,
      ehInvTable_vanishes_at_the_zero_address]
  exact ⟨shipped_table_is_nonzero_at_every_slice_origin s,
         shipped_table_is_nonzero_at_every_slice_origin s⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.program_table_slice_index_is_rung_pass_window
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.the_shipped_slice_origins_are_32_times_s
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.the_old_twelve_slice_bound_is_refuted
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.shipped_table_binding_is_tSrc
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.ehTable_vanishes_at_the_zero_address
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.ehInvTable_vanishes_at_the_zero_address
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.eh_table_is_not_identically_zero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.eh_inv_table_is_not_identically_zero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.shipped_table_is_nonzero_at_every_slice_origin
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor.shipped_table_is_not_an_EH_lookup_table

/-! ## §6. ⚠ WHAT IS **NOT** PROVED — the residue, exactly.

1. **`ChannelIdentification.ModexpFactorMatches` is NOT refuted.**  It is a `BaseCom.c_equiv`, i.e.
   an equality of CHANNELS.  §5 shows the two objects' lookup CONTENT differs at a named address;
   turning that into a channel inequality needs (a) that the differing table bit reaches a gate —
   `unaryQROMSegCoh`'s leaf emits `CX` at exactly the set bits of `idx "T" (tOff + base)`
   (`GidneyPrograms.lean:281-287`), which is a reading of the source, not a theorem here — and (b)
   a separating input state.  Neither is attempted.  What §5 DOES close is every leaf-wise route.

2. **The two objects are never put at the same parameter point.**  §1's agreement is at
   `matchedS` / `idealEnvG`; §3 shows `witnessS` fails.  No environment is exhibited at which BOTH
   columns agree, and `MatchedProgramSetting`'s header already records that matching forces
   `wEmax ∣ ℓ` and `wEmax ∣ (ℓ+m)`, which `witnessS` violates.

3. **The reindexing is not applied.**  §2 gives the shift and proves it is forced and non-trivial;
   it does not prove that rotating the program's fold yields the audit's fold.  That would need a
   commutation lemma for the rungs (modular multiplications by constants do commute as arithmetic,
   but the rungs are circuits over a coset+runway representation, and no such lemma exists here).

4. **Mismatches (4) and (5) of `ChannelIdentification` §6 are untouched** — the oblivious carry
   runway (`gRunwayAdd` against one `cuccaroAdder`) and the deferred phase correction
   (`ge2021Unlookup` against `sharedWordRelease`).  §5 makes them moot at the shipped `arrs`, but
   they are live for any repaired environment.

5. **Mismatch (3), the object fork, is not decided.**  Whether the right target is
   `EHMeasuredUnaryPipeline` or the select-swap `EHMeasuredUnaryPC` column is still open, and §5's
   argument applies verbatim to both (both read `expTableModNMul`-family tables).

6. **No resource or cost claim** is made about either object.

7. ⚠ **REGISTRATION.**  This module is NOT yet imported by `FormalRV/Shor/ProgramAdapters.lean`
   (its siblings `ChannelIdentification` and `WireMap` are, at `:393-394`).  Until that import line
   is added, `lake build` will not compile this file — the same "an unimported file is never built"
   trap the repo has hit before.  Left to the integrator because the aggregator is outside this
   module's assignment. -/

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ModexpFactor
