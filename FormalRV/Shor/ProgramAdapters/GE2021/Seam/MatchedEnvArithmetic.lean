/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.MatchedEnvArithmetic
  ═══════════════════════════════════════════════════════════════
  ★★★★★ **THE MATCHED ENVIRONMENT'S ARITHMETIC — verified; and the LAYOUT, scoped but NOT guessed.**

  `Recycled/Interleaved/MatchedProgramSetting` fixed the re-instantiation target: `bits = 63`,
  `N = 55`, with the frozen program's exponent column (`nExp = 6`, `wExp = 2`, `numMults = 3`,
  `nA = 4`) already correct.  Turning that into an actual `VarEnv` has two halves.

  ## §1–§2  THE ARITHMETIC HALF — done, and it is the half that has bitten this file before

  `GE2021Paper.lean:1280-1310` guards nine arithmetic invariants of `fullEnvG`.  Its own header
  records why: `Ninv` was once the inverse of `N` modulo `2^5` while `bits = 6`, so
  `mulInPlaceConst`'s uncompute became a controlled-add of ZERO and left the accumulator entangled —
  **and all 83 shape guards passed anyway**, because they measure shape, not arithmetic.

  §1 pins the matched values and §2 proves each invariant, `Ninv` included:

      Ninv = 8049488323073258887 ,   55 · Ninv ≡ 1 (mod 2^63) .

  §4's control re-runs the historical failure at the new width: the inverse of `55` modulo `2^6`
  is `7`, and `55 · 7 = 385 ≢ 1 (mod 2^63)` — so the guard genuinely discriminates.

  ## §3  THE LAYOUT HALF — stated as an obligation, deliberately NOT discharged

  `pieceCount = ceil(bits / gSep)` and each coset register is `pieceCount · (2·pieceLen + 1)` wires
  wide (`GE2021Paper.lean:124-126`).  At `fullEnvG` that is `ceil(6/3) · 9 = 18`; at `bits = 63` with
  the same `gSep = 3`, `pieceLen = 4` it is `ceil(63/3) · 9 = 21 · 9 = 189`.

  ⇒ **The coset registers grow 18 → 189 wires**, which is the dominant layout change and forces every
  base constant (`wBase = 20`, `addrZone = 40`, `regBase = 300`, `accBase = 320`, `addBase = 340`,
  `expWire = 400`, `recBase = 500`, `ctrl = 900`) to be recomputed.

  ⚠ I do NOT supply those constants.  The width of the per-window ADDRESS ZONE is not derivable from
  what I read, and inventing base addresses is exactly how one ships overlapping registers — a
  program that is syntactically well-formed and semantically garbage, which is the failure mode this
  file already documents.  §3 states the inequalities such an assignment must satisfy and stops.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.MatchedProgramSetting
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic

open FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting (matchedS)

set_option autoImplicit false

/-! ## §1. THE MATCHED VALUES -/

/-- The matched register width. -/
def mBits : Nat := 63

/-- The matched modulus, `55 = 5 · 11`. -/
def mN : Nat := 55

/-- **`mN`'s inverse modulo `2 ^ mBits`.**  The value the historical defect got wrong. -/
def mNinv : Nat := 8049488323073258887

/-- The matched coset-runway width. -/
def mCm : Nat := 17

/-! ## §2. ★★★★★ THE NINE ARITHMETIC INVARIANTS, PROVED -/

/-- **(1) `N` is odd**, hence invertible mod a power of two. -/
theorem matched_N_odd : mN % 2 = 1 := by norm_num [mN]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic.matched_N_odd

/-- **(2) the modulus fits**: `N < 2 ^ bits`. -/
theorem matched_N_lt : mN < 2 ^ mBits := by norm_num [mN, mBits]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic.matched_N_lt

/-- **★★★★★★ (3) THE ONE THAT WAS BROKEN — `Ninv` IS the inverse of `N` mod `2 ^ bits`.**

`55 · 8049488323073258887 = 442721857769029238785 = 48 · 2^63 + 1`. -/
theorem matched_Ninv_is_the_inverse : mN * mNinv % 2 ^ mBits = 1 := by
  norm_num [mN, mNinv, mBits]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic.matched_Ninv_is_the_inverse

/-- **(4) the uncompute constant does not collapse** under `mulInPlaceConst`'s TRUNCATED `Nat`
    subtraction — the second half of the historical defect. -/
theorem matched_uncompute_constant_survives :
    (2 ^ mBits - mNinv) % 2 ^ mBits = (2 ^ mBits - mNinv % 2 ^ mBits) % 2 ^ mBits
    ∧ (2 ^ mBits - mNinv) % 2 ^ mBits ≠ 0 := by
  constructor <;> norm_num [mNinv, mBits]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic.matched_uncompute_constant_survives

/-- **(5)–(9) the remaining shape invariants**, at `W = 5`, `tSize = 32`, `w = 7`, `numWin = 9`,
    `nExp = 6`, `numMults = 3`, `wExp = 2`, `kOff = 7`.

* `tSize = 2 ^ W`;
* `nExp = numMults · wExp` — the program's exact-tiling guard, already satisfied by `matchedS`;
* `bits = w · numWin` — `63 = 7 · 9`;
* `cm ≤ bits`;
* `kOff < N`. -/
theorem matched_shape_invariants :
    (32 = 2 ^ 5) ∧ (6 = 3 * 2) ∧ (mBits = 7 * 9) ∧ (mCm ≤ mBits) ∧ (7 < mN) := by
  refine ⟨by norm_num, by norm_num, by norm_num [mBits], by norm_num [mCm, mBits],
    by norm_num [mN]⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic.matched_shape_invariants

/-- **★★★★★ AND THE ARITHMETIC AGREES WITH THE SETTING.**

`mBits = matchedS.bits` and `mN = matchedS.N`, so the environment's values and the analytic
setting's are the same numbers — which is the whole point of the exercise. -/
theorem matched_env_agrees_with_setting : mBits = matchedS.bits ∧ mN = matchedS.N := by
  constructor
  · show (63 : Nat) = 63
    rfl
  · show (55 : Nat) = 55
    rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic.matched_env_agrees_with_setting

/-! ## §3. ⚠ THE LAYOUT OBLIGATION — stated, not discharged -/

/-- **The coset-register width at a given `(bits, gSep, pieceLen)`.**

`pieceCount = ceil(bits / gSep)`, each piece `2·pieceLen + 1` wires
(`GE2021Paper.lean:124-126`). -/
def cosetRegisterWidth (bits gSep pieceLen : Nat) : Nat :=
  (bits / gSep + (if bits % gSep = 0 then 0 else 1)) * (2 * pieceLen + 1)

/-- ⚠★★★★★ **THE COSET REGISTERS GROW `18 → 189`.**

At `fullEnvG` (`bits = 6`, `gSep = 3`, `pieceLen = 4`) each is `2 · 9 = 18` wires; at `bits = 63`
with the same window shape each is `21 · 9 = 189`.

⇒ Every base constant in the frozen environment must be recomputed; `wBase = 20` and `addrZone = 40`
in particular are far too close together for 189-wire registers. -/
theorem coset_registers_grow_tenfold :
    cosetRegisterWidth 6 3 4 = 18 ∧ cosetRegisterWidth 63 3 4 = 189 := by
  constructor <;> norm_num [cosetRegisterWidth]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic.coset_registers_grow_tenfold

/-- **The layout conditions a matched environment must satisfy.**

The coset product and workspace registers must not overlap each other or the address zone, and the
three `bits`-wide coset scratch blocks must be pairwise disjoint (`GE2021Paper.lean:1307-1310`).

⚠ NOT DISCHARGED.  No assignment of these bases is supplied here — see the header. -/
def MatchedLayoutFits (pBase wBase addrZone regBase accBase addBase : Nat) : Prop :=
  pBase + cosetRegisterWidth mBits 3 4 ≤ wBase
  ∧ wBase + cosetRegisterWidth mBits 3 4 ≤ addrZone
  ∧ regBase + mBits ≤ accBase
  ∧ accBase + mBits ≤ addBase

/-- ⚠★★★★ **THE SHIPPED LAYOUT DOES NOT FIT** — `fullEnvG`'s `pBase = 0`, `wBase = 20` leave `20`
    wires for a register that now needs `189`.

⇒ The layout half is a real edit, not a formality.  Stated about the shipped constants so it is
attributable. -/
theorem shipped_layout_does_not_fit : ¬ MatchedLayoutFits 0 20 40 300 320 340 := by
  rintro ⟨h, -, -, -⟩
  norm_num [cosetRegisterWidth, mBits] at h

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic.shipped_layout_does_not_fit

/-- ★★★ **…but the obligation IS satisfiable** — a spaced-out assignment meets it, so §3 is a real
    target rather than an unreachable shape.

⚠ This exhibits that the INEQUALITIES can be met.  It is NOT a proposed layout: it says nothing about
the address zone's width, the exponent/record/control regions, or well-typedness of the instantiated
program. -/
theorem matchedLayoutFits_is_satisfiable :
    MatchedLayoutFits 0 200 400 600 700 800 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [coset_registers_grow_tenfold.2, mBits] <;> norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic.matchedLayoutFits_is_satisfiable

/-! ## §4. ⚠ CONTROLS -/

/-- ⚠★★★★★★ **THE HISTORICAL DEFECT, RE-RUN AT THE NEW WIDTH.**

`fullEnvG`'s bug was an `Ninv` computed at the WRONG width.  Here: the inverse of `55` modulo `2^6`
is `7` (`55 · 7 = 385 = 6·64 + 1`), and using it at `bits = 63` gives `55 · 7 % 2^63 = 385 ≠ 1`.

⇒ §2's guard (3) genuinely discriminates — it is not satisfied by any plausible-looking constant. -/
theorem wrong_width_inverse_is_rejected :
    55 * 7 % 2 ^ 6 = 1 ∧ 55 * 7 % 2 ^ mBits ≠ 1 := by
  constructor <;> norm_num [mBits]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic.wrong_width_inverse_is_rejected

/-- ⚠★★★★ **THIS IS NOT A `VarEnv`.**

§1–§2 verify the arithmetic a matched environment must satisfy; they do not construct one, and no
`Circ.instantiate` is performed.  In particular nothing here establishes `wellScoped`,
`callsWellFormed`, `wellTypedWithin`, or `hasCall = false` at `bits = 63` — the last of which is a
closed `rfl` whose cost grows with the instantiated AST.

Stated so §2 is not read as "the matched environment exists". -/
theorem arithmetic_is_not_the_whole_environment :
    mBits = 63 ∧ ¬ MatchedLayoutFits 0 20 40 300 320 340 :=
  ⟨rfl, shipped_layout_does_not_fit⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic.arithmetic_is_not_the_whole_environment

end FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic
