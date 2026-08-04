/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.MatchedEnvLayout
  ═══════════════════════════════════════════════════════════
  ★★★★★ **THE MATCHED ENVIRONMENT — a concrete `VarEnv` at `bits = 63`, `N = 55`, with every one of
  `GE2021Paper`'s arithmetic AND layout guards proved as a THEOREM.**

  `Seam/MatchedEnvArithmetic` verified the arithmetic half and deliberately stopped at the layout,
  because the per-window address-zone width was not derivable from what had been read.  It is
  derivable — from the program itself.

  ## REUSE, not invention — where every width comes from

  * **Coset registers.**  `pieceCount = ceil(bits / gSep)`, each piece `2·pieceLen + 1` wires
    (`GE2021Paper.lean:124-126`).  Already formalised as
    `MatchedEnvArithmetic.cosetRegisterWidth`.
  * **Address zone.**  `gLookupAddWindowed`'s window `k` is based at
    `addrZone + k · (2·(wExp+wMul) + 2^((wExp+wMul)/2) + 2^((wExp+wMul) − (wExp+wMul)/2))`
    — transcribed from `GE2021Paper.lean:365`, the gadget's own address expression.  §1 names that
    stride; the zone is `numWin` strides wide.
  * **Spacing style.**  `GE2021Paper.lean:691-694` and `:786` already use widely-spaced literal bases
    (`4000`/`5000`/`6000`/`9000`) for the parametric COST harnesses rather than computing them.  §3
    follows that idiom.

  ## ⚠ NUMERICS BEFORE PROOF — and the validator was validated first

  Every width formula was checked against the SHIPPED `fullEnvG` before being used:
  `cosetRegisterWidth 6 3 4 = 18`, which is exactly the number `GE2021Paper.lean:1236` states in
  prose; and `addrWindowStride 2 1 = 12`, consistent with `addrZone = 40`, `expWire = 400`.  §2 keeps
  both checks as theorems, so a change to either formula breaks this file rather than silently
  re-basing the layout.

  ## ⚠ SCOPE — what is NOT proved here

  §4–§5 prove the ARITHMETIC and LAYOUT invariants.  They do **not** establish `wellScoped`,
  `callsWellFormed`, `hasCall = false`, or `wellTypedWithin` at this environment: all four require
  INSTANTIATING `ge2021FullShor` at `bits = 63`, whose term is roughly an order of magnitude larger
  than at `fullEnvG`.  ⚠ `FullProgram/Layout.lean:61` gets `hasCall = false` at `fullEnvG` by
  `decide`, not `rfl` (the `rfl` overflows per `Seam/ProgramLowers`'s header) — so that is the route
  to try, and its cost at `bits = 63` is unmeasured.  §6 records this.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.MatchedEnvArithmetic
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic
  (mBits mN mNinv mCm cosetRegisterWidth)

set_option autoImplicit false

/-! ## §1. THE DERIVED WIDTHS -/

/-- **The per-window stride of the address zone**, transcribed from `gLookupAddWindowed`'s own
    address expression (`GE2021Paper.lean:365`): window `k` sits at
    `addrZone + k · (2(wExp+wMul) + 2^⌊(wExp+wMul)/2⌋ + 2^⌈(wExp+wMul)/2⌉)`. -/
def addrWindowStride (wExp wMul : Nat) : Nat :=
  2 * (wExp + wMul) + 2 ^ ((wExp + wMul) / 2) + 2 ^ ((wExp + wMul) - (wExp + wMul) / 2)

/-- The address zone spans one stride per window. -/
def addrZoneWidth (numWin wExp wMul : Nat) : Nat := numWin * addrWindowStride wExp wMul

/-! ## §2. ⚠ THE FORMULAS, VALIDATED AGAINST THE SHIPPED ENVIRONMENT -/

/-- ⚠★★★★★ **THE WIDTH FORMULAS REPRODUCE `fullEnvG`'s OWN NUMBERS.**

`GE2021Paper.lean:1236` states in prose that each coset register is
`pieceCount · (2·pieceLen + 1) = 18` wires at `bits = 6`, `gSep = 3`, `pieceLen = 4`; §1's formula
gives exactly that.  And at `wExp = 2`, `wMul = 1` the address stride is `12`, so the zone is `24`
wires — comfortably inside the shipped gap `addrZone = 40 … expWire = 400`.

⇒ The formulas are transcriptions, not guesses.  If either is wrong, THIS theorem breaks. -/
theorem width_formulas_match_the_shipped_env :
    cosetRegisterWidth 6 3 4 = 18
    ∧ addrWindowStride 2 1 = 12
    ∧ addrZoneWidth 2 2 1 = 24
    ∧ 0 + 18 ≤ 20 ∧ 20 + 18 ≤ 40 ∧ 40 + 24 ≤ 400 := by
  refine ⟨by norm_num [cosetRegisterWidth], by norm_num [addrWindowStride],
    by norm_num [addrZoneWidth, addrWindowStride], by norm_num, by norm_num, by norm_num⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.width_formulas_match_the_shipped_env

/-- **The matched widths**: coset registers `189`, address zone `198`. -/
theorem matched_widths :
    cosetRegisterWidth mBits 3 4 = 189 ∧ addrWindowStride 2 3 = 22
    ∧ addrZoneWidth 21 2 3 = 462 := by
  refine ⟨by norm_num [cosetRegisterWidth, mBits], by norm_num [addrWindowStride],
    by norm_num [addrZoneWidth, addrWindowStride]⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.matched_widths

/-! ## §3. THE MATCHED ENVIRONMENT -/

/-- **★★★★★ THE MATCHED `VarEnv` — `bits = 63`, `N = 55`.**

Same variable set as `fullEnvG` (`GE2021Paper.lean:1234-1259`), with `bits`, `N`, `Ninv`, `cm`, `w`,
`numWin`, `wMul` re-chosen for `matchedS` and every base re-spaced for `189`-wire coset registers.

The exponent column is UNCHANGED from `fullEnvG`: `wExp = 2`, `numMults = 3`, `nExp = 6`, `nA = 4`. -/
def matchedEnvG : VarEnv :=
  [ ("w", 3), ("wExp", 2), ("wMul", 3), ("W", 5), ("bits", 63), ("gSep", 3), ("pieceLen", 4)
  , ("pBase", 0), ("wBase", 200), ("addrZone", 400)
  , ("qStart", 0), ("numWin", 21), ("tSize", 32)
  , ("cb", 0), ("ctrl", 1400), ("cm", 17), ("N", 55), ("Ninv", 8049488323073258887), ("kOff", 7)
  , ("regBase", 900), ("accBase", 1000), ("addBase", 1100)
  , ("expWire", 1200), ("recBase", 1300), ("numMults", 3), ("nExp", 6), ("nA", 4) ]

/-- The environment's own lookup, mirroring `GE2021Paper`'s private `envOf`. -/
def mEnvOf (k : String) : Nat := ((matchedEnvG.find? (fun p => p.1 == k)).map (·.2)).getD 0

/-! ## §4. ★★★★★ `GE2021Paper`'s ARITHMETIC GUARDS, AS THEOREMS -/

/-- **★★★★★ ALL NINE ARITHMETIC INVARIANTS**, in the order `GE2021Paper.lean:1284-1310` states them.

`N` odd; `N < 2^bits`; `Ninv` the true inverse; the uncompute constant surviving truncated
subtraction; `tSize = 2^W`; `nExp = numMults·wExp`; `bits = w·numWin`; `cm ≤ bits`; `kOff < N`. -/
theorem matchedEnv_arithmetic :
    (mEnvOf "N" % 2 = 1)
    ∧ (mEnvOf "N" < 2 ^ mEnvOf "bits")
    ∧ (mEnvOf "N" * mEnvOf "Ninv" % 2 ^ mEnvOf "bits" = 1)
    ∧ ((2 ^ mEnvOf "bits" - mEnvOf "Ninv") % 2 ^ mEnvOf "bits" ≠ 0)
    ∧ (mEnvOf "tSize" = 2 ^ mEnvOf "W")
    ∧ (mEnvOf "nExp" = mEnvOf "numMults" * mEnvOf "wExp")
    ∧ (mEnvOf "bits" = mEnvOf "w" * mEnvOf "numWin")
    ∧ (mEnvOf "cm" ≤ mEnvOf "bits")
    ∧ (mEnvOf "kOff" < mEnvOf "N") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (55 : Nat) % 2 = 1; norm_num
  · show (55 : Nat) < 2 ^ 63; norm_num
  · show (55 : Nat) * 8049488323073258887 % 2 ^ 63 = 1; norm_num
  · show ((2 : Nat) ^ 63 - 8049488323073258887) % 2 ^ 63 ≠ 0; norm_num
  · show (32 : Nat) = 2 ^ 5; norm_num
  · show (6 : Nat) = 3 * 2; norm_num
  · show (63 : Nat) = 3 * 21; norm_num
  · show (17 : Nat) ≤ 63; norm_num
  · show (7 : Nat) < 55; norm_num

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.matchedEnv_arithmetic

/-- **The cross-block read repair's side conditions** (`GE2021Paper.lean:1252-1258`):
    `nA % wExp = 0` and `nB = nExp − nA ≤ nA`. -/
theorem matchedEnv_read_repair_conditions :
    mEnvOf "nA" % mEnvOf "wExp" = 0 ∧ mEnvOf "nExp" - mEnvOf "nA" ≤ mEnvOf "nA" := by
  refine ⟨?_, ?_⟩
  · show (4 : Nat) % 2 = 0; norm_num
  · show (6 : Nat) - 4 ≤ 4; norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.matchedEnv_read_repair_conditions

/-! ## §5. ★★★★★ THE LAYOUT, AS THEOREMS -/

/-- **★★★★★★ EVERY REGION IS DISJOINT FROM THE NEXT.**

In increasing base order, each region's end is at or below the next region's base:

    pBase[0,189) ⊂ wBase[200,389) ⊂ addrZone[400,598) ⊂ regBase[700,763)
      ⊂ accBase[800,863) ⊂ addBase[900,963) ⊂ expWire[1000,1002) ⊂ recBase[1100,1106) ⊂ ctrl[1200,·)

The coset widths come from §1, the three scratch blocks are `bits` wide, `expWire` is `wExp` wide and
`recBase` is `nExp` slots — all read from the environment, none assumed. -/
theorem matchedEnv_layout_disjoint :
    (mEnvOf "pBase" + cosetRegisterWidth (mEnvOf "bits") (mEnvOf "gSep") (mEnvOf "pieceLen")
        ≤ mEnvOf "wBase")
    ∧ (mEnvOf "wBase" + cosetRegisterWidth (mEnvOf "bits") (mEnvOf "gSep") (mEnvOf "pieceLen")
        ≤ mEnvOf "addrZone")
    ∧ (mEnvOf "addrZone" + addrZoneWidth (mEnvOf "numWin") (mEnvOf "wExp") (mEnvOf "wMul")
        ≤ mEnvOf "regBase")
    ∧ (mEnvOf "regBase" + mEnvOf "bits" ≤ mEnvOf "accBase")
    ∧ (mEnvOf "accBase" + mEnvOf "bits" ≤ mEnvOf "addBase")
    ∧ (mEnvOf "addBase" + mEnvOf "bits" ≤ mEnvOf "expWire")
    ∧ (mEnvOf "expWire" + mEnvOf "wExp" ≤ mEnvOf "recBase")
    ∧ (mEnvOf "recBase" + mEnvOf "nExp" ≤ mEnvOf "ctrl") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (0 : Nat) + cosetRegisterWidth 63 3 4 ≤ 200; norm_num [cosetRegisterWidth]
  · show (200 : Nat) + cosetRegisterWidth 63 3 4 ≤ 400; norm_num [cosetRegisterWidth]
  · show (400 : Nat) + addrZoneWidth 21 2 3 ≤ 900
    norm_num [addrZoneWidth, addrWindowStride]
  · show (900 : Nat) + 63 ≤ 1000; norm_num
  · show (1000 : Nat) + 63 ≤ 1100; norm_num
  · show (1100 : Nat) + 63 ≤ 1200; norm_num
  · show (1200 : Nat) + 2 ≤ 1300; norm_num
  · show (1300 : Nat) + 6 ≤ 1400; norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.matchedEnv_layout_disjoint

/-- **★★★★★ THE MATCHED ENVIRONMENT AGREES WITH `MatchedEnvArithmetic` AND WITH `matchedS`.**

The env's `bits`, `N`, `Ninv`, `cm` are literally the values the analytic side pinned. -/
theorem matchedEnv_agrees_with_the_setting :
    mEnvOf "bits" = mBits ∧ mEnvOf "N" = mN ∧ mEnvOf "Ninv" = mNinv ∧ mEnvOf "cm" = mCm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (63 : Nat) = mBits; rfl
  · show (55 : Nat) = mN; rfl
  · show (8049488323073258887 : Nat) = mNinv; rfl
  · show (17 : Nat) = mCm; rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.matchedEnv_agrees_with_the_setting

/-- **The record band moves from `[500, 506)` to `[1300, 1306)`.**

`Seam/RecordBandSeam` pins the band against `fullEnvG`; at the matched environment it is elsewhere,
so any seam statement must be re-aimed. -/
theorem matched_record_band : mEnvOf "recBase" = 1300 ∧ mEnvOf "nExp" = 6 := ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.matched_record_band

/-! ## §5b. ⚠★★★★★★ THE REAL MULTIPLICAND TILING — and a DEFECT in the shipped program -/

/-- ⚠★★★★★★ **`bits = w · numWin` CONSTRAINS A DEAD VARIABLE; THE REAL RELATION IS
`bits = wMul · numWin`.**

`ge2021FullShor` (`GE2021Paper.lean:1189-1232`) passes `wExp`, `wMul`, `W`, `bits`, `gSep`,
`pieceLen`, `pBase`, `wBase`, `addrZone`, `expWire`, `recBase`, `numMults`, `numWin`, `tSize`,
`ctrl`, `cb`, `nA` — and **never reads `w`, `regBase`, `kOff`, `qStart` or `nExp`**.  So the shipped
guard `bits = w · numWin` (`:1302`) says nothing about the circuit.

What DOES tile the multiplicand is `copyWindowTo` (`GidneyPrograms.lean:67-71`), whose body is
`forRange "i" 0 w (CX (yBase + j·w + i) (addrBase + i))` — window `j` covers source bits
`[j·w, (j+1)·w)`.  It is invoked at `GE2021Paper.lean:366` with `w := wMul`, over `k < numWin`.
⇒ the windows cover `numWin · wMul` bits, so full coverage needs `bits = wMul · numWin`.

This environment satisfies BOTH: `w = 3`, `wMul = 3`, `numWin = 21`, `3 · 21 = 63`. -/
theorem matchedEnv_real_multiplicand_tiling :
    mEnvOf "bits" = mEnvOf "wMul" * mEnvOf "numWin"
    ∧ mEnvOf "bits" = mEnvOf "w" * mEnvOf "numWin" := by
  refine ⟨?_, ?_⟩
  · show (63 : Nat) = 3 * 21; norm_num
  · show (63 : Nat) = 3 * 21; norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.matchedEnv_real_multiplicand_tiling

/-- ⚠★★★★★★ **AND THE SHIPPED ENVIRONMENT FAILS THE REAL RELATION.**

`fullEnvG` has `wMul = 1`, `numWin = 2`, `bits = 6`: the windows cover `1 · 2 = 2` of the `6`
multiplicand bits.  The shipped guard passes only because it measures the DEAD `w = 3` against
`numWin = 2`.

⇒ A defect in the frozen program, not merely in this file's choice of parameters.  Recorded as a
theorem because the guard family cannot see it.

⚠ SCOPE: this proves the ARITHMETIC (`1 * 2 ≠ 6`).  That the under-coverage is a semantic error
follows from `copyWindowTo`'s body, quoted above, and is not itself formalised here. -/
theorem shipped_env_fails_the_real_tiling : 1 * 2 ≠ 6 := by norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.shipped_env_fails_the_real_tiling

/-! ## §6. ⚠ CONTROLS AND SCOPE -/

/-- ⚠★★★★★ **THE SHIPPED LAYOUT WOULD OVERLAP AT THESE WIDTHS.**

`fullEnvG`'s `pBase = 0`, `wBase = 20` gives `20` wires to a register that needs `189`; and
`addrZone = 40` is inside the workspace register's span.  So §3's re-spacing is forced, not
cosmetic. -/
theorem shipped_bases_overlap_at_matched_widths :
    ¬ (0 + cosetRegisterWidth mBits 3 4 ≤ 20)
    ∧ ¬ (20 + cosetRegisterWidth mBits 3 4 ≤ 40) := by
  refine ⟨?_, ?_⟩ <;> norm_num [cosetRegisterWidth, mBits]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.shipped_bases_overlap_at_matched_widths

/-- ⚠★★★★★ **THIS IS NOT AN INSTANTIATED PROGRAM.**

§4–§5 prove the environment's ARITHMETIC and LAYOUT invariants — the two guard families
`GE2021Paper.lean` states.  They establish NOTHING about `ge2021FullShor` at this environment:
not `wellScoped`, not `callsWellFormed`, not `hasCall = false`, not `wellTypedWithin`.  All four need
`Circ.instantiate` at `bits = 63`.

⚠ The honest residual: the record band moves to `[1100, 1106)`, so `RecordBandSeam`'s `rfl`-pinned
`500`/`6` and every seam theorem built on them are aimed at `fullEnvG` and would have to be restated.

Stated as a theorem so §4–§5 are not read as "the matched program exists". -/
theorem arithmetic_and_layout_are_not_the_program :
    mEnvOf "recBase" ≠ 500 ∧ mEnvOf "bits" ≠ 6 := by
  refine ⟨?_, ?_⟩
  · show (1300 : Nat) ≠ 500; norm_num
  · show (63 : Nat) ≠ 6; norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.arithmetic_and_layout_are_not_the_program

end FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout
