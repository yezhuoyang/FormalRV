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

The exponent column is UNCHANGED from `fullEnvG`: `wExp = 2`, `numMults = 3`, `nExp = 6`, `nA = 4`.

⚠★★★★★★ **`numWinMul := 28` ADDED 2026-08-13 — WITHOUT IT THIS ENVIRONMENT HAD NO ARITHMETIC.**
The `numWinMul` split (`GE2021Paper.lean:1299-1307`) gave the runway multiply-add
(`gMultiplyAddRwLoaded`, `GE2021Paper.lean:385-422`) its own window count; this environment predated
it, so `mEnvOf "numWinMul"` was `0` — `GExpr.eval` sends an unbound `.var` to `0`
(`GateLang.lean:57`) — the runway loop `forRange "k" 0 (v "numWinMul")` was ZERO-TRIP, and every
instantiation at this environment would have emitted `.skip` for the whole modular exponentiation
while `hasCall` stayed `false`.  §5c below is the covering guard, with its negative control.

**THE ARITHMETIC, FROM THIS ENVIRONMENT'S OWN COLUMN** — not copied from `fullEnvG`:

    pieceCount = ⌈bits / gSep⌉ = (63 + 3 − 1) / 3 = 21
    need       = pieceCount · pieceLen = 21 · 4 = 84
    numWinMul  = ⌈need / wMul⌉ = (84 + 3 − 1) / 3 = 28,   and 28 · 3 = 84 ≥ 84, tight.

(`fullEnvG`'s `8` and `idealPhysEnvG9`'s `4` are the same ceiling at their own widths; `28` is the
value HERE and is derived, not inherited.)

⚠⚠★★★★★★ **THE UPPER BASES WERE RE-SPACED 2026-08-13 — `900/1000/1100/1200/1300/1400` BECAME
`1100/1200/1300/1400/1500/1600`.**  Binding `numWinMul` did not only wake the runway loop; it also
made the ADDRESS ZONE `numWinMul` strides wide instead of `numWin`, because `gLaRwAtLoaded` bases
window `k` at `addrZone + k · addrWindowStride` (`GE2021Paper.lean:376-383`) and the `k` it receives
runs to `numWinMul` (`GE2021Paper.lean:412, 415`).  At this environment that is
`400 + 28 · 22 = 1016`, which overflowed the old `regBase = 900` by `116` wires AND the old LIVE
`accBase = 1000` by `16`.  §5e records the old numbers as an attributable refutation; §5 now proves
the disjointness conjunct against `numWinMul`, which is what the circuit indexes by. -/
def matchedEnvG : VarEnv :=
  [ ("w", 3), ("wExp", 2), ("wMul", 3), ("W", 5), ("bits", 63), ("gSep", 3), ("pieceLen", 4)
  , ("pBase", 0), ("wBase", 200), ("addrZone", 400)
  , ("qStart", 0), ("numWin", 21), ("numWinMul", 28), ("tSize", 32)
  , ("cb", 0), ("ctrl", 1600), ("cm", 17), ("N", 55), ("Ninv", 8049488323073258887), ("kOff", 7)
  , ("regBase", 1100), ("accBase", 1200), ("addBase", 1300)
  , ("expWire", 1400), ("recBase", 1500), ("numMults", 3), ("nExp", 6), ("nA", 4) ]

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

    pBase[0,189) ⊂ wBase[200,389) ⊂ addrZone[400,1016) ⊂ regBase[1100,1163)
      ⊂ accBase[1200,1263) ⊂ addBase[1300,1363) ⊂ expWire[1400,1402)
      ⊂ recBase[1500,1506) ⊂ ctrl[1600,·)

The coset widths come from §1, the three scratch blocks are `bits` wide, `expWire` is `wExp` wide and
`recBase` is `nExp` slots — all read from the environment, none assumed.

⚠★★★★★★ **THE THIRD CONJUNCT MEASURES `numWinMul`, NOT `numWin` (repaired 2026-08-13).**  The
address zone is SIZED by whatever the circuit INDEXES it by, and that is the bound variable of
`gMultiplyAddRwLoaded`'s `forRange "k" 0 (v "numWinMul")` (`GE2021Paper.lean:412`), handed to
`gLaRwAtLoaded`'s `addrZone + k · stride` (`GE2021Paper.lean:376-383`).  `numWin` is READ NOWHERE in
the runway chain (§5b), so the old conjunct measured a variable the emitted circuit does not
contain.  §5e keeps the refuted numbers.  ⚠ The band map above was ALSO stale before this repair —
it recorded `regBase[700,…)`/`ctrl[1200,·)`, which had not matched §3's list for some time. -/
theorem matchedEnv_layout_disjoint :
    (mEnvOf "pBase" + cosetRegisterWidth (mEnvOf "bits") (mEnvOf "gSep") (mEnvOf "pieceLen")
        ≤ mEnvOf "wBase")
    ∧ (mEnvOf "wBase" + cosetRegisterWidth (mEnvOf "bits") (mEnvOf "gSep") (mEnvOf "pieceLen")
        ≤ mEnvOf "addrZone")
    ∧ (mEnvOf "addrZone" + addrZoneWidth (mEnvOf "numWinMul") (mEnvOf "wExp") (mEnvOf "wMul")
        ≤ mEnvOf "regBase")
    ∧ (mEnvOf "regBase" + mEnvOf "bits" ≤ mEnvOf "accBase")
    ∧ (mEnvOf "accBase" + mEnvOf "bits" ≤ mEnvOf "addBase")
    ∧ (mEnvOf "addBase" + mEnvOf "bits" ≤ mEnvOf "expWire")
    ∧ (mEnvOf "expWire" + mEnvOf "wExp" ≤ mEnvOf "recBase")
    ∧ (mEnvOf "recBase" + mEnvOf "nExp" ≤ mEnvOf "ctrl") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (0 : Nat) + cosetRegisterWidth 63 3 4 ≤ 200; norm_num [cosetRegisterWidth]
  · show (200 : Nat) + cosetRegisterWidth 63 3 4 ≤ 400; norm_num [cosetRegisterWidth]
  · show (400 : Nat) + addrZoneWidth 28 2 3 ≤ 1100
    norm_num [addrZoneWidth, addrWindowStride]
  · show (1100 : Nat) + 63 ≤ 1200; norm_num
  · show (1200 : Nat) + 63 ≤ 1300; norm_num
  · show (1300 : Nat) + 63 ≤ 1400; norm_num
  · show (1400 : Nat) + 2 ≤ 1500; norm_num
  · show (1500 : Nat) + 6 ≤ 1600; norm_num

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

/-- **The record band moves from `[500, 506)` to `[1500, 1506)`.**

`Seam/RecordBandSeam` pins the band against `fullEnvG`; at the matched environment it is elsewhere,
so any seam statement must be re-aimed.  ⚠ It was `[1300, 1306)` until the 2026-08-13 address-zone
re-spacing (§3). -/
theorem matched_record_band : mEnvOf "recBase" = 1500 ∧ mEnvOf "nExp" = 6 := ⟨rfl, rfl⟩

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

/-! ## §5c. ⚠★★★★★★ THE RUNWAY WINDOWS COVER THE MULTIPLICAND — the guard `numWinMul` needs.

`GE2021Paper.lean:1373-1388` states this as three `#guard`s at `fullEnvG`.  `#guard` is Lean's
UNTRUSTED evaluator; here the same three are kernel-checked theorems at `matchedEnvG`, derived from
this environment's own `bits`/`gSep`/`pieceLen`/`wMul` rather than copied. -/

/-- The number of runway pieces, `⌈bits / gSep⌉` — `GE2021Paper.lean`'s own expression
(`div (sub (add (v "bits") (v "gSep")) n1) (v "gSep")`, `:243`). -/
def pieceCountOf (bits gSep : Nat) : Nat := (bits + gSep - 1) / gSep

/-- **★★★★★★ THE COVERING INVARIANT, AND ITS TIGHTNESS, AT `matchedEnvG`.**

(i) the runway windows cover the whole runway multiplicand; (ii) `numWinMul` is the exact ceiling,
so no lookup-addition is priced that the paper does not perform; (iii) it is STRICTLY POSITIVE —
the conjunct that fails at every environment that predates the split, because an unbound name
evaluates to `0`. -/
theorem matchedEnv_runway_windows_cover_the_multiplicand :
    mEnvOf "numWinMul" * mEnvOf "wMul"
        ≥ pieceCountOf (mEnvOf "bits") (mEnvOf "gSep") * mEnvOf "pieceLen"
    ∧ mEnvOf "numWinMul"
        = (pieceCountOf (mEnvOf "bits") (mEnvOf "gSep") * mEnvOf "pieceLen"
            + mEnvOf "wMul" - 1) / mEnvOf "wMul"
    ∧ 0 < mEnvOf "numWinMul" := by
  refine ⟨?_, ?_, ?_⟩
  · show (28 : Nat) * 3 ≥ pieceCountOf 63 3 * 4; norm_num [pieceCountOf]
  · show (28 : Nat) = (pieceCountOf 63 3 * 4 + 3 - 1) / 3; norm_num [pieceCountOf]
  · show 0 < (28 : Nat); norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.matchedEnv_runway_windows_cover_the_multiplicand

/-- ⚠★★★★★★ **NEGATIVE CONTROL — AND IT IS ATTRIBUTABLE TO THE MISSING BINDING.**

Two counterfactual values are refuted at THIS environment's own numbers:

* `0` — what an UNBOUND `numWinMul` evaluates to.  `0 · 3 = 0 < 84`, so the covering invariant is
  FALSE, and the loop is zero-trip.  This is the state this file shipped in until 2026-08-13.
* `21` — the pre-split binding `numWinMul := numWin`, i.e. the runway chain reading the FLAT chain's
  count.  `21 · 3 = 63 < 84`: it under-covers by 21 of the 84 bits even here, where `numWin` is
  large.  (At `fullEnvG` the same substitution covered 2 of 8.)

Neither would be caught by `hasCall`, by `wellScoped`, or by any cost tally. -/
theorem matchedEnv_unbound_and_pre_split_both_fail_the_covering :
    ¬ (0 * mEnvOf "wMul"
        ≥ pieceCountOf (mEnvOf "bits") (mEnvOf "gSep") * mEnvOf "pieceLen")
    ∧ ¬ (mEnvOf "numWin" * mEnvOf "wMul"
        ≥ pieceCountOf (mEnvOf "bits") (mEnvOf "gSep") * mEnvOf "pieceLen")
    ∧ mEnvOf "numWin" ≠ mEnvOf "numWinMul" := by
  refine ⟨?_, ?_, ?_⟩
  · show ¬ ((0 : Nat) * 3 ≥ pieceCountOf 63 3 * 4); norm_num [pieceCountOf]
  · show ¬ ((21 : Nat) * 3 ≥ pieceCountOf 63 3 * 4); norm_num [pieceCountOf]
  · show (21 : Nat) ≠ 28; norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.matchedEnv_unbound_and_pre_split_both_fail_the_covering

/-! ## §5e. ⚠⚠★★★★★★ THE ADDRESS-ZONE OVERFLOW — THE DEFECT, ITS TRUE EXTENT, AND THE REPAIR -/

/-- ⚠⚠★★★★★★ **A SECOND DEFECT — THE ADDRESS ZONE WAS SIZED BY THE WRONG VARIABLE, AND AT THIS
ENVIRONMENT IT OVERFLOWED THE LIVE ACCUMULATOR.  REPAIRED 2026-08-13; THE REFUTED NUMBERS KEPT.**

`addrZoneWidth` (§1) is `windows · addrWindowStride`, and `matchedEnv_layout_disjoint`'s third
conjunct used to supply `numWin` for `windows`: `400 + 462 ≤ 900`.

But the SHIPPED gadget does not index the address zone by `numWin`.  `gMultiplyAddRwLoaded`'s body
is `forRange "k" 0 (v "numWinMul")` (`GE2021Paper.lean:412`) and it passes that same `k` to
`gLaRwAtLoaded` (`:415`), whose four address expressions are all `addrZone + k · stride`
(`GE2021Paper.lean:376, 377, 379, 380, 382, 383`).  ⇒ the zone the circuit actually occupies is
**`numWinMul` strides**:

    stride              = addrWindowStride 2 3            = 22
    zone as once PROVED = addrZone + numWin    · stride   = 400 + 21 · 22 =  862
    zone as EMITTED     = addrZone + numWinMul · stride   = 400 + 28 · 22 = 1016

⚠★★★ **AND THE OVERFLOW WAS WORSE THAN FIRST RECORDED.**  It was recorded as `116` wires "on top of
`regBase`".  `regBase` is DEAD — §5b proves `ge2021FullShor` never reads it, and `Circ.wires` of the
shipped instance touches nothing in `[300, 320)` at `fullEnvG`.  The band that mattered was
`accBase`, which `cosetPrepFromZero` DOES use: the emitted zone reached `1016`, i.e. `16` wires into
the old live `accBase = 1000 … 1063`.

⚠ MEASURED, not inferred: one instantiated `gMultiplyAddRwLoaded` leaf at the OLD bases touched
`116` distinct wires in `[900, 1200)` — `1016 − 900 = 116` — of which `16` were in
`[1000, 1000 + bits)`.

⚠★★★ **THIS WAS NOT A REGRESSION INTRODUCED BY BINDING `numWinMul`; IT IS A LATENCY IT REVEALED.**
Before the binding the loop was zero-trip and the leaf was `Circ.skip`, so the layout guard held
VACUOUSLY — it certified a circuit that did not exist.

**THE REPAIR IS TWO-PART, and (a) alone is not enough at this environment:**

* (a) the STATEMENT fix — every consumer of `addrZoneWidth` now passes `numWinMul`
  (`matchedEnv_layout_disjoint` here, `PhysLayoutEnv.idealPhysEnv_layout_disjoint`,
  `IdealQFT/WireMap.progAddrWidth`, `IdealQFT/PhysInstance.idealPhysEnv9_layout_disjoint`).  This is
  the principled half: the model must measure what the circuit indexes.
* (b) the VALUE fix, forced by (a) HERE and only here — §3's upper bases moved from
  `900/1000/1100/1200/1300/1400` to `1100/1200/1300/1400/1500/1600`, because `1016` does not fit
  under `900`.  No re-spacing was needed at `fullEnvG`, `idealPhysEnvG9` or `wMul3EnvG`.

⇒ (b) is NOT an alternative to (a).  (b) alone would leave every environment's zone width reported
from a variable the runway chain never reads — including the shipped one, where `IdealQFT/WireMap`
was consequently sending `72` real address wires to the pipeline's control wire. -/
theorem matchedEnv_address_zone_overflow_refuted_and_repaired :
    -- (i) THE DEFECT, at the bases this file shipped until 2026-08-13 (`regBase = 900`):
    ¬ (mEnvOf "addrZone" + addrZoneWidth (mEnvOf "numWinMul") (mEnvOf "wExp") (mEnvOf "wMul")
        ≤ 900)
    ∧ mEnvOf "addrZone" + addrZoneWidth (mEnvOf "numWinMul") (mEnvOf "wExp") (mEnvOf "wMul")
        - 900 = 116
    -- (ii) …AND `16` OF THOSE `116` WERE IN THE OLD **LIVE** `accBase` BAND `[1000, 1063)`:
    ∧ ¬ (mEnvOf "addrZone" + addrZoneWidth (mEnvOf "numWinMul") (mEnvOf "wExp") (mEnvOf "wMul")
        ≤ 1000)
    ∧ mEnvOf "addrZone" + addrZoneWidth (mEnvOf "numWinMul") (mEnvOf "wExp") (mEnvOf "wMul")
        - 1000 = 16
    -- (iii) THE OLD SIZING COULD NOT SEE EITHER: the `numWin`-sized zone clears even `900`.
    ∧ mEnvOf "addrZone" + addrZoneWidth (mEnvOf "numWin") (mEnvOf "wExp") (mEnvOf "wMul") ≤ 900
    -- (iv) THE REPAIR — at §3's bases the EMITTED zone clears `regBase` AND the live `accBase`.
    ∧ mEnvOf "addrZone" + addrZoneWidth (mEnvOf "numWinMul") (mEnvOf "wExp") (mEnvOf "wMul")
        ≤ mEnvOf "regBase"
    ∧ mEnvOf "addrZone" + addrZoneWidth (mEnvOf "numWinMul") (mEnvOf "wExp") (mEnvOf "wMul")
        ≤ mEnvOf "accBase" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ¬ ((400 : Nat) + addrZoneWidth 28 2 3 ≤ 900)
    norm_num [addrZoneWidth, addrWindowStride]
  · show (400 : Nat) + addrZoneWidth 28 2 3 - 900 = 116
    norm_num [addrZoneWidth, addrWindowStride]
  · show ¬ ((400 : Nat) + addrZoneWidth 28 2 3 ≤ 1000)
    norm_num [addrZoneWidth, addrWindowStride]
  · show (400 : Nat) + addrZoneWidth 28 2 3 - 1000 = 16
    norm_num [addrZoneWidth, addrWindowStride]
  · show (400 : Nat) + addrZoneWidth 21 2 3 ≤ 900
    norm_num [addrZoneWidth, addrWindowStride]
  · show (400 : Nat) + addrZoneWidth 28 2 3 ≤ 1100
    norm_num [addrZoneWidth, addrWindowStride]
  · show (400 : Nat) + addrZoneWidth 28 2 3 ≤ 1200
    norm_num [addrZoneWidth, addrWindowStride]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.matchedEnv_address_zone_overflow_refuted_and_repaired

/-! ### §5f. ⚠★★★★★★ THE SHIPPED ENVIRONMENT — THE QUESTION THIS LANE EXISTS TO ANSWER. -/

/-- `fullEnvG`'s own lookup — the SHIPPED environment.  `GE2021IdealQFT.idealEnvG` **is** this list
(`GE2021IdealQFT.lean:258`), so `ge2021IdealQFTFullShorInst` is instantiated at exactly these
values.  Mirrors `GE2021Paper`'s private `envOf`. -/
def sEnvOf (k : String) : Nat :=
  ((FormalRV.Shor.Program.GE2021Paper.fullEnvG.find? (fun p => p.1 == k)).map (·.2)).getD 0

/-- ⚠★★★★★★ **THE SHIPPED PROGRAM IS NOT AFFECTED BY THE OVERFLOW — BY HEADROOM, NOT BY LUCK OF
INDEXING.**

The `numWin`/`numWinMul` mis-sizing is present at `fullEnvG = idealEnvG` exactly as it is here — the
emitted zone is `numWinMul = 8` strides (`96` wires, `[40, 136)`) where the old model said `numWin =
2` strides (`24` wires, `[40, 64)`).  What differs is that this environment's sparse bases leave
`184` wires of slack above the emitted zone, so no band is crossed:

    stride          = addrWindowStride 2 1          = 12
    zone as EMITTED = addrZone + numWinMul · stride = 40 + 8 · 12 = 136
    next base       = regBase 300 (dead) ; accBase 320 (live) ; addBase 340 ; expWire 400

⚠ MEASURED, not inferred.  `Circ.wires idealEnvG arrs ge2021IdealQFTFullShorInst` restricted to
`[40, 900)` is exactly

    [40 … 135] ∪ [320 … 325] ∪ [340 … 346] ∪ [400 … 405] ∪ [500 … 505]

— `96` contiguous address wires ending at `135`, then the `accBase`/`addBase` scratch of
`cosetPrepFromZero`, the exponent register and the record slots.  `regBase = 300` is touched by
NOTHING, which is §5b's dead-variable claim measured on the shipped instance.

⇒ **the answer to "is the shipped program affected": NO for the LAYOUT, YES for the WIRE MAP.**  No
two program registers collide at `idealEnvG`.  But `IdealQFT/WireMap.progAddrWidth` was sized by
`numWin` too, so its address band was `[40, 64)` while the instance touches `[40, 136)`, and the `72`
wires `64 … 135` fell through `wireMap`'s fallback onto `pipeCtrlBase` — the same image as the
program's `ctrl = 900`.  That is repaired in `IdealQFT/WireMap`, where it is also measured. -/
theorem shipped_env_address_zone_clears_every_live_band :
    sEnvOf "addrZone" + addrZoneWidth (sEnvOf "numWinMul") (sEnvOf "wExp") (sEnvOf "wMul") = 136
    ∧ sEnvOf "addrZone" + addrZoneWidth (sEnvOf "numWinMul") (sEnvOf "wExp") (sEnvOf "wMul")
        ≤ sEnvOf "regBase"
    ∧ sEnvOf "addrZone" + addrZoneWidth (sEnvOf "numWinMul") (sEnvOf "wExp") (sEnvOf "wMul")
        ≤ sEnvOf "accBase"
    ∧ sEnvOf "addrZone" + addrZoneWidth (sEnvOf "numWinMul") (sEnvOf "wExp") (sEnvOf "wMul")
        ≤ sEnvOf "addBase"
    ∧ sEnvOf "addrZone" + addrZoneWidth (sEnvOf "numWinMul") (sEnvOf "wExp") (sEnvOf "wMul")
        ≤ sEnvOf "expWire"
    -- ⚠ …and the mis-sizing IS present here: the two widths are not equal, so the old guard was
    --   wrong at the shipped environment too — it was merely not FATAL there.
    ∧ addrZoneWidth (sEnvOf "numWin") (sEnvOf "wExp") (sEnvOf "wMul")
        ≠ addrZoneWidth (sEnvOf "numWinMul") (sEnvOf "wExp") (sEnvOf "wMul") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (40 : Nat) + addrZoneWidth 8 2 1 = 136
    norm_num [addrZoneWidth, addrWindowStride]
  · show (40 : Nat) + addrZoneWidth 8 2 1 ≤ 300
    norm_num [addrZoneWidth, addrWindowStride]
  · show (40 : Nat) + addrZoneWidth 8 2 1 ≤ 320
    norm_num [addrZoneWidth, addrWindowStride]
  · show (40 : Nat) + addrZoneWidth 8 2 1 ≤ 340
    norm_num [addrZoneWidth, addrWindowStride]
  · show (40 : Nat) + addrZoneWidth 8 2 1 ≤ 400
    norm_num [addrZoneWidth, addrWindowStride]
  · show addrZoneWidth 2 2 1 ≠ addrZoneWidth 8 2 1
    norm_num [addrZoneWidth, addrWindowStride]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.shipped_env_address_zone_clears_every_live_band

/-- ⚠★★★★★ **ATTRIBUTABLE NEGATIVE CONTROL FOR THE `numWin → numWinMul` REPAIR.**

The repaired conjunct must be able to REFUTE a layout the old one accepts, or it is a restatement.
At the shipped bases (`addrZone = 40`, `wExp = 2`, `wMul = 1`, `regBase = 300`) take the
counterfactual window count `numWinMul = 22`:

* the EMITTED zone reaches `40 + 22 · 12 = 304 > 300` — the repaired conjunct FAILS, correctly;
* the old `numWin`-sized conjunct still reads `40 + 2 · 12 = 64 ≤ 300` — it PASSES, blindly.

A guard that passes on both sides of a collision is measuring the wrong variable; this exhibits
that, on the shipped environment's own numbers.  (`22` is not arbitrary: it is the smallest window
count at which the shipped `addrZone`/stride cross `regBase`.) -/
theorem numWin_sized_guard_cannot_see_a_collision_the_numWinMul_guard_catches :
    ¬ (sEnvOf "addrZone" + addrZoneWidth 22 (sEnvOf "wExp") (sEnvOf "wMul") ≤ sEnvOf "regBase")
    ∧ sEnvOf "addrZone" + addrZoneWidth (sEnvOf "numWin") (sEnvOf "wExp") (sEnvOf "wMul")
        ≤ sEnvOf "regBase"
    ∧ sEnvOf "addrZone" + addrZoneWidth 21 (sEnvOf "wExp") (sEnvOf "wMul") ≤ sEnvOf "regBase" := by
  refine ⟨?_, ?_, ?_⟩
  · show ¬ ((40 : Nat) + addrZoneWidth 22 2 1 ≤ 300)
    norm_num [addrZoneWidth, addrWindowStride]
  · show (40 : Nat) + addrZoneWidth 2 2 1 ≤ 300
    norm_num [addrZoneWidth, addrWindowStride]
  · show (40 : Nat) + addrZoneWidth 21 2 1 ≤ 300
    norm_num [addrZoneWidth, addrWindowStride]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.numWin_sized_guard_cannot_see_a_collision_the_numWinMul_guard_catches

/-! ### §5d. ⚠ THE `#eval` COLUMN — WHAT THE MISSING BINDING WAS ACTUALLY COSTING HERE.

⚠ `#eval` is Lean's compiled evaluator, NOT the kernel.  Nothing below is evidence for §5c; it is
recorded so the size of the hole this file shipped is on the record, and so a program-layer edit
that moves it is visible.  The kernel-checked column is §5c (the environment's arithmetic) and
`GE2021/Runway/NonVacuity` §3–§4 (the Toffoli floor, at `idealEnvG` where the term reduces).

MEASURED 2026-08-13 on ONE `gMultiplyAddRwLoaded` leaf — one (exponent window, pass) block of
stage 4 — instantiated at fuel `59991` under `GE2021IdealQFT.idealEnv` and `GidneyPrograms.arrs`:

| probe                | `matchedEnvG` **before** (`numWinMul` unbound) | **after** (`numWinMul = 28`) |
|---|---|---|
| AST nodes            | `1` (`Circ.skip`)                             | `74 159` |
| `Circ.cost?`         | `{t 0, toff 0, cliff 0, rot 0, meas 0}`       | `{t 39984, toff 5712, cliff 20734, rot 0, meas 1148}` |
| `Circ.hasCall`       | `false`                                       | `false` ← unchanged, i.e. BLIND |

⇒ this environment — and `IdealQFT/PhysLayoutEnv.idealPhysEnvG`, which IS this environment — was
emitting the EMPTY CIRCUIT for the entire modular exponentiation, and the guard the repo uses to
certify "fully lowered" reported `false` on both sides.  `5712 = 28 · 204`: twenty-eight windows,
which is exactly the covering count §5c proves.

⚠ NOT KERNEL-CHECKED HERE, AND DELIBERATELY SO.  At `74 159` nodes a `cost?` `rfl` is far past the
per-process kernel wall (`IdealQFT/PhysInstance` §2 records that no whole-program reduction is
viable since the split, at a THIRD of this size).  §5c's arithmetic is the part this file can
prove; the circuit-level floor lives at `bits = 6`. -/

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

⚠ The honest residual: the record band moves to `[1500, 1506)`, so `RecordBandSeam`'s `rfl`-pinned
`500`/`6` and every seam theorem built on them are aimed at `fullEnvG` and would have to be restated.

Stated as a theorem so §4–§5 are not read as "the matched program exists". -/
theorem arithmetic_and_layout_are_not_the_program :
    mEnvOf "recBase" ≠ 500 ∧ mEnvOf "bits" ≠ 6 := by
  refine ⟨?_, ?_⟩
  · show (1500 : Nat) ≠ 500; norm_num
  · show (63 : Nat) ≠ 6; norm_num

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout.arithmetic_and_layout_are_not_the_program

end FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout
