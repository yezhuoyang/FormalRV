/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap
  ═════════════════════════════════════════════════════
  ★★★★★★ **GAP G1 — THE WIRE MAP between the PROGRAM's absolute wire numbers and the AUDIT
  column's packed pipeline footprint.**

  `ChannelIdentification.shipped_hadamard_stage_is_the_exponent_placement_factor` (:553) carries

      hfit : off + 400 = eBaseDefaultVMul wEmax wMmax bits

  as a LIVE hypothesis, and its docstring names it "the wire-map obligation".  This file supplies the
  map, and — more usefully — **CHARACTERISES that hypothesis exactly**.

  ## THE ONE-LINE ANSWER

  `EHMulConcreteSideConditions` (the `params` bundle every seam statement carries) has the field

      ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits          (EHMulConcreteCapstone.lean:88)

  so under `params` the fit condition is **literally** `off + expWire = S.bits` (§4).  That single
  rewrite decides everything:

  * ⚠ **UNSATISFIABLE at `matchedS`** — at both named environments, because `matchedS.bits = 63` is
    smaller than either program exponent base (`400` at `idealEnvG`, `1400` at `idealPhysEnvG`), and
    `off` is a `Nat` (a lowering offset can only push the program's wires UP).
  * ★ **SATISFIABLE at `witnessS`** (`bits = 414`) against `idealEnvG`, and the offset is FORCED:
    `off = 414 − 400 = 14`.  §4 therefore ships
    `hadamard_stage_is_the_exponent_placement_factor_at_witnessS`, an **UNCONDITIONAL** instance of
    `ChannelIdentification`'s §4 capstone — its live hypothesis is discharged, not assumed.
  * ⚠ **AND THE RESIDUE, NAMED.**  Aligning the exponent register does NOT make the program fit:
    `params` forces `3·fullDimM + 4 + 4(wEmax+wMmax) = 5·S.bits + 3(2ℓ+m)` (§5, an EXACT identity),
    which caps `fullDimM` at `698` at `witnessS` while the program's `ctrl` wire sits at
    `off + 900 = 914`.  §5 proves the general floor as a theorem: fitting the shipped program needs
    `1515 ≤ 2·S.bits + 3(2ℓ+m)`, i.e. `S.bits ≥ 740` at `witnessS`'s exponent column — against its
    actual `414`.  (The literals `698` / `914` / `740` are the validator's; the Lean theorems state
    the inequalities, not the numerals.)

  ## WHY A SINGLE `off` CANNOT BE THE WIRE MAP

  The program's layout is SPARSE (literal bases `0 / 200 / 400 / 1100 / 1200 / 1300 / 1400 / 1500 /
  1600`; the band widths §2 proves sum to `1190` live quantum wires at `idealPhysEnvG` — that TOTAL
  is the validator's arithmetic, not a theorem here.  ⚠ Both lists moved on 2026-08-13: the address
  zone is `numWinMul` strides, not `numWin`, so it is `616` wide and the upper bases had to clear
  `400 + 616 = 1016`.)  The pipeline's is PACKED:
  `ctrl | addr | adder | y | exp | scratch` tiling `[0, fullDimM)` contiguously (§1, PROVED at every
  parameter point), with `fullDimM ≤ 107` at `matchedS` (validator).  A `toBaseCom` offset is a
  TRANSLATION; the required map is a PACKING.  §3 builds the packing as a named `wireMap` and proves
  the two places it must collapse:

  * the program's TWO coset registers (`pBase`, `wBase`) share the pipeline's ONE `y` register, and
  * the program's `numWinMul` per-window address zones share the pipeline's ONE `2(wEmax+wMmax)`
    zone,

  hence `wireMap` is **NOT injective** (§3, exhibited on named wires), and that non-injectivity is
  the register-level content of the gap.  ⚠ That theorem is about the map §3 builds; the statement
  that NO injective map exists is the separate WIDTH obstruction, which is independent of every base
  address: at `matchedS`, `params` forces the pipeline's `y` register to at most `19` wires while
  `cosetRegisterWidth 63 3 4 = 189`.  ⚠ It is setting-specific — at `witnessS` it does NOT fire, and
  §3 records that control.

  ## REUSE

  Nothing here is re-derived.  `eBaseDefaultVMul` / `expTopIdxVMul` / `expTopIdxVMul_eq`
  (`EHMulTwoCoset.lean:72-80`), `fullDimM` (`MeasuredOracleTarget.lean:151`), `prefixW_widthsOf`
  (`EHPartialWindow.lean:148`), `cosetRegisterWidth` (`MatchedEnvArithmetic.lean:131`),
  `addrWindowStride` / `addrZoneWidth` (`MatchedEnvLayout.lean:60-64`), the eight disjointness
  conjuncts `idealPhysEnv_layout_disjoint` (`PhysLayoutEnv.lean:351`), `matchedS` / `witnessS`, and
  `ChannelIdentification`'s own §4 capstone are all CONSUMED, not restated.

  ## NUMERICS

  `.recycle_design/validate_wiremap.py` — 61 checks, 9 attributable negative controls, all FIRING.
  It enumerates both layouts at both environments, solves the fit condition over `(wEmax, wMmax,
  cm+rest, off)` at both settings (0 solutions at `matchedS`, 1160 at `witnessS`/`idealEnvG`, all
  with `off = 14`), and brute-forces the `S.bits ≥ 740` floor against the closed form.

  Kernel-clean: no `sorry` / `admit` / `decide` / `native_decide` / new axiom; `#verify_clean` on
  every deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT (idealEnvG)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
  (eBaseDefaultVMul expTopIdxVMul expTopIdxVMul_eq)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (expPlacementPrepAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous (witnessS)
open FormalRV.Audit.GidneyEkera2021.MatchedProgramSetting (matchedS)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MeasuredOracleTarget (fullDimM)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysLayoutEnv
  (physEnvOf idealPhysEnvG idealPhysEnv_layout_disjoint idealPhysEnv_coherent_exponent_zone)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ChannelIdentification
  (hadamardStageInst shipped_hadamard_stage_is_the_exponent_placement_factor)
open FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvArithmetic (cosetRegisterWidth)
open FormalRV.Shor.ProgramAdapters.GE2021MatchedEnvLayout (addrWindowStride addrZoneWidth)
open FormalRV.SQIRPort (map_qubits)

set_option autoImplicit false

/-! ## §1. ★★★★★ THE PIPELINE'S BANDS — named, and they TILE `[0, fullDimM)`.

`expMulInputAccOfVMul`'s footprint (`EHMulTwoCoset.lean:70-77`) is, in increasing wire order,

    ctrl (1) | address+AND (2(wEmax+wMmax)) | Cuccaro adder (2B+1) | y (B) | exponent (Le)

with `B = cm + rest`, and `fullDimM` (`MeasuredOracleTarget.lean:151`) appends the `2B` prep
scratch.  §1 names each base so the map in §3 has somewhere to land, and proves the bands are
CONTIGUOUS — which is the reason a single `off` cannot realise the map: the pipeline leaves no gaps
and the program is nothing but gaps. -/

/-- The pipeline's lookup-control wire. -/
def pipeCtrlBase : Nat := 0

/-- The pipeline's address + AND zone base — ONE zone, reused by every window. -/
def pipeAddrBase : Nat := 1

/-- The pipeline's Cuccaro adder block base (`accumulator | addend | carry`, `2B+1` wires). -/
def pipeAdderBase (wEmax wMmax : Nat) : Nat := 1 + 2 * (wEmax + wMmax)

/-- The pipeline's `y` register base — ONE multiplicand register, `B` wires. -/
def pipeYBase (wEmax wMmax B : Nat) : Nat := pipeAdderBase wEmax wMmax + (2 * B + 1)

/-- The pipeline's exponent register base.  This IS `eBaseDefaultVMul`. -/
def pipeExpBase (wEmax wMmax B : Nat) : Nat := eBaseDefaultVMul wEmax wMmax B

/-- The pipeline's prep-scratch base.  This IS `expTopIdxVMul`. -/
def pipeScratchBase (wEmax wMmax B Le : Nat) : Nat := expTopIdxVMul wEmax wMmax B Le

/-- ★★★★★ **THE SIX BANDS TILE, WITH NO GAP AND NO OVERLAP**, at every parameter point.

The fourth conjunct is the one §3 and §4 both need: the `y` register's TOP is exactly
`eBaseDefaultVMul`, so the exponent register begins where the data ends. -/
theorem pipeline_bands_tile (wEmax wMmax B Le : Nat) :
    pipeCtrlBase + 1 = pipeAddrBase
    ∧ pipeAddrBase + 2 * (wEmax + wMmax) = pipeAdderBase wEmax wMmax
    ∧ pipeAdderBase wEmax wMmax + (2 * B + 1) = pipeYBase wEmax wMmax B
    ∧ pipeYBase wEmax wMmax B + B = pipeExpBase wEmax wMmax B
    ∧ pipeExpBase wEmax wMmax B + Le = pipeScratchBase wEmax wMmax B Le := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · show pipeAdderBase wEmax wMmax + (2 * B + 1) + B = eBaseDefaultVMul wEmax wMmax B
    unfold pipeAdderBase eBaseDefaultVMul
    omega
  · show eBaseDefaultVMul wEmax wMmax B + Le = expTopIdxVMul wEmax wMmax B Le
    exact (expTopIdxVMul_eq wEmax wMmax B Le).symm

/-- **`fullDimM` IS the pipeline's top**, once `prefixW_widthsOf` collapses the two window sums.
Consumed, not restated: `EHPartialWindow.prefixW_widthsOf` does the whole job. -/
theorem fullDimM_eq (S : EHWeldSetting) (wEmax wMmax cm rest : Nat) (hwE : 0 < wEmax) :
    fullDimM S wEmax wMmax cm rest
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + (S.ℓ + (S.ℓ + S.m)) + 2 * (cm + rest) := by
  unfold fullDimM
  rw [prefixW_widthsOf S.ℓ wEmax hwE, prefixW_widthsOf (S.ℓ + S.m) wEmax hwE,
    expTopIdxVMul_eq]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.pipeline_bands_tile
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.fullDimM_eq

/-! ## §2. THE PROGRAM'S BANDS — named at the two SHIPPED environments.

Widths are READ, never invented: `cosetRegisterWidth` (`MatchedEnvArithmetic.lean:131`) for the two
coset registers, `addrZoneWidth` (`MatchedEnvLayout.lean:64`) for the address zone, `bits` for the
three scratch blocks, `numMults · wExp` for the coherent exponent register. -/

/-- The program's coset-register width at `V`. -/
def progCosetWidth (V : VarEnv) : Nat :=
  cosetRegisterWidth (physEnvOf V "bits") (physEnvOf V "gSep") (physEnvOf V "pieceLen")

/-- The program's address-zone width at `V` — one stride per window the CIRCUIT indexes.

⚠★★★★★★ **THIS READ `numWin` UNTIL 2026-08-13, AND THAT WAS WRONG AT THE SHIPPED ENVIRONMENT.**

The window index that reaches the address expression is the bound variable of
`gMultiplyAddRwLoaded`'s body, `forRange "k" 0 (v "numWinMul")` (`GE2021Paper.lean:412`), passed as
`gLaRwAtLoaded`'s `k` (`GE2021Paper.lean:415`); `gLaRwAtLoaded` bases window `k` at
`addrZone + k · addrWindowStride` (`GE2021Paper.lean:376-383`).  So the emitted zone is `numWinMul`
strides.  `numWin` is not merely a different number — `MatchedEnvLayout` §5b proves the runway chain
never reads it at all, so a width computed from `numWin` is computed from a variable the emitted
circuit does not contain.

⚠ MEASURED at `idealEnvG`, the SHIPPED environment (`Circ.wires` of
`ge2021IdealQFTFullShorInst`): the instance touches `[40, 136)` — `numWinMul · stride = 8 · 12 = 96`
wires — while the old `numWin`-sized width declared `[40, 64)`.  The 72 wires `64 … 135` therefore
missed EVERY arm of `wireMap` below and fell through to the `pipeCtrlBase` fallback, i.e. they were
identified with the program's `ctrl` wire `900`.  That is a mis-classification of real address
qubits, not an instance of the documented `recBase`/`regBase` lossiness. -/
def progAddrWidth (V : VarEnv) : Nat :=
  addrZoneWidth (physEnvOf V "numWinMul") (physEnvOf V "wExp") (physEnvOf V "wMul")

/-- The IDEAL-QFT program's exponent-register width at `V`: `numMults · wExp` (coherent, not
recycled — `PhysLayoutEnv.idealPhysEnv_coherent_exponent_zone`). -/
def progExpWidth (V : VarEnv) : Nat := physEnvOf V "numMults" * physEnvOf V "wExp"

/-- **THE SHIPPED ENVIRONMENT'S BANDS, AS LITERALS.**  Bases and widths, together, so §3's map is
checkable against them by hand. -/
theorem shipped_program_bands :
    physEnvOf idealEnvG "pBase" = 0 ∧ progCosetWidth idealEnvG = 18
    ∧ physEnvOf idealEnvG "wBase" = 20
    ∧ physEnvOf idealEnvG "addrZone" = 40 ∧ progAddrWidth idealEnvG = 96
    ∧ physEnvOf idealEnvG "accBase" = 320 ∧ physEnvOf idealEnvG "addBase" = 340
    ∧ physEnvOf idealEnvG "expWire" = 400 ∧ progExpWidth idealEnvG = 6
    ∧ physEnvOf idealEnvG "recBase" = 500 ∧ physEnvOf idealEnvG "ctrl" = 900 := by
  refine ⟨rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show cosetRegisterWidth 6 3 4 = 18; norm_num [cosetRegisterWidth]
  · show addrZoneWidth 8 2 1 = 96; norm_num [addrZoneWidth, addrWindowStride]

/-- ⚠★★★★★★ **THE SHIPPED ADDRESS BAND WAS A FOUR-FOLD UNDER-COUNT — AND THE LAYOUT SURVIVED IT
ONLY BY HEADROOM.**  The negative control for the `numWin → numWinMul` repair above, stated at the
shipped environment's own numbers.

* the width the band USED to report, `addrZoneWidth numWin  = addrZoneWidth 2 2 1 = 24`;
* the width the circuit EMITS,        `addrZoneWidth numWinMul = addrZoneWidth 8 2 1 = 96`;
* they differ, so the old `progAddrWidth` was not a conservative bound but a wrong one;
* the emitted zone `[40, 136)` nevertheless clears every LIVE band at `idealEnvG` —
  `accBase = 320`, `addBase = 340`, `expWire = 400` — with `184` wires of slack.  ⇒ the shipped
  PROGRAM has no wire collision; only the shipped WIRE MAP was wrong.
* ⚠ ATTRIBUTION: the old `numWin`-sized guard cannot see a collision at all.  At the counterfactual
  `numWinMul = 22` (same `addrZone`, same stride) the emitted zone reaches `304 > 300 = regBase`,
  yet `addrZone + addrZoneWidth numWin … = 64 ≤ 300` still holds.  A guard that passes on both
  sides of a collision is measuring the wrong variable. -/
theorem shipped_address_band_was_undercounted_but_the_layout_has_headroom :
    addrZoneWidth (physEnvOf idealEnvG "numWin") 2 1 = 24
    ∧ addrZoneWidth (physEnvOf idealEnvG "numWinMul") 2 1 = 96
    ∧ addrZoneWidth (physEnvOf idealEnvG "numWin") 2 1
        ≠ addrZoneWidth (physEnvOf idealEnvG "numWinMul") 2 1
    ∧ physEnvOf idealEnvG "addrZone" + progAddrWidth idealEnvG ≤ physEnvOf idealEnvG "accBase"
    ∧ physEnvOf idealEnvG "addrZone" + progAddrWidth idealEnvG ≤ physEnvOf idealEnvG "addBase"
    ∧ physEnvOf idealEnvG "addrZone" + progAddrWidth idealEnvG ≤ physEnvOf idealEnvG "expWire"
    -- the attributable negative control: a counterfactual window count the OLD guard cannot see
    ∧ ¬ (40 + addrZoneWidth 22 2 1 ≤ 300)
    ∧ 40 + addrZoneWidth (physEnvOf idealEnvG "numWin") 2 1 ≤ 300 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show addrZoneWidth 2 2 1 = 24; norm_num [addrZoneWidth, addrWindowStride]
  · show addrZoneWidth 8 2 1 = 96; norm_num [addrZoneWidth, addrWindowStride]
  · show addrZoneWidth 2 2 1 ≠ addrZoneWidth 8 2 1
    norm_num [addrZoneWidth, addrWindowStride]
  · show (40 : Nat) + addrZoneWidth 8 2 1 ≤ 320; norm_num [addrZoneWidth, addrWindowStride]
  · show (40 : Nat) + addrZoneWidth 8 2 1 ≤ 340; norm_num [addrZoneWidth, addrWindowStride]
  · show (40 : Nat) + addrZoneWidth 8 2 1 ≤ 400; norm_num [addrZoneWidth, addrWindowStride]
  · show ¬ ((40 : Nat) + addrZoneWidth 22 2 1 ≤ 300)
    norm_num [addrZoneWidth, addrWindowStride]
  · show (40 : Nat) + addrZoneWidth 2 2 1 ≤ 300; norm_num [addrZoneWidth, addrWindowStride]

/-- **THE MATCHED ENVIRONMENT'S BANDS, AS LITERALS.**  The coset registers are `189` wires and the
address zone `616`, so the live quantum footprint is `1190` wires — the number §3's width
obstruction is about.

⚠★★★★★★ **RE-STATED 2026-08-13 WITH TRUE NUMBERS.**  The address zone was recorded as `462`
(`numWin = 21` strides) and the upper bases as `900 / 1000 / 1100 / 1200 / 1300 / 1400`.  Both were
wrong together: the emitted zone is `numWinMul = 28` strides — `616` wires, reaching `1016` — which
overflowed the old `regBase = 900` by `116` wires and the old LIVE `accBase = 1000` by `16`.
`Seam/MatchedEnvLayout` §3 re-spaced the upper bases (`1100 / 1200 / 1300 / 1400 / 1500 / 1600`) and
records the old numbers as an attributable refutation; this theorem follows the environment. -/
theorem matched_program_bands :
    physEnvOf idealPhysEnvG "pBase" = 0 ∧ progCosetWidth idealPhysEnvG = 189
    ∧ physEnvOf idealPhysEnvG "wBase" = 200
    ∧ physEnvOf idealPhysEnvG "addrZone" = 400 ∧ progAddrWidth idealPhysEnvG = 616
    ∧ physEnvOf idealPhysEnvG "accBase" = 1200 ∧ physEnvOf idealPhysEnvG "addBase" = 1300
    ∧ physEnvOf idealPhysEnvG "expWire" = 1400 ∧ progExpWidth idealPhysEnvG = 6
    ∧ physEnvOf idealPhysEnvG "recBase" = 1500 ∧ physEnvOf idealPhysEnvG "ctrl" = 1600 := by
  refine ⟨rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show cosetRegisterWidth 63 3 4 = 189; norm_num [cosetRegisterWidth]
  · show addrZoneWidth 28 2 3 = 616; norm_num [addrZoneWidth, addrWindowStride]

/-- **THE PROGRAM'S BANDS ARE PAIRWISE DISJOINT — REUSED, NOT RE-DERIVED.**

All eight conjuncts are `PhysLayoutEnv.idealPhysEnv_layout_disjoint` verbatim; the ninth
(`expWire + numMults·wExp ≤ recBase`, the COHERENT exponent zone the recycled guard does not cover)
is `idealPhysEnv_coherent_exponent_zone.1`.  Restated here only so §3's injectivity claims have
their hypothesis in one place. -/
theorem matched_program_bands_disjoint :
    (physEnvOf idealPhysEnvG "pBase" + progCosetWidth idealPhysEnvG
        ≤ physEnvOf idealPhysEnvG "wBase")
    ∧ (physEnvOf idealPhysEnvG "wBase" + progCosetWidth idealPhysEnvG
        ≤ physEnvOf idealPhysEnvG "addrZone")
    ∧ (physEnvOf idealPhysEnvG "addrZone" + progAddrWidth idealPhysEnvG
        ≤ physEnvOf idealPhysEnvG "regBase")
    ∧ (physEnvOf idealPhysEnvG "accBase" + physEnvOf idealPhysEnvG "bits"
        ≤ physEnvOf idealPhysEnvG "addBase")
    ∧ (physEnvOf idealPhysEnvG "addBase" + physEnvOf idealPhysEnvG "bits"
        ≤ physEnvOf idealPhysEnvG "expWire")
    ∧ (physEnvOf idealPhysEnvG "expWire" + progExpWidth idealPhysEnvG
        ≤ physEnvOf idealPhysEnvG "recBase") :=
  ⟨idealPhysEnv_layout_disjoint.1, idealPhysEnv_layout_disjoint.2.1,
   idealPhysEnv_layout_disjoint.2.2.1, idealPhysEnv_layout_disjoint.2.2.2.2.1,
   idealPhysEnv_layout_disjoint.2.2.2.2.2.1, idealPhysEnv_coherent_exponent_zone.1⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.shipped_program_bands
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.shipped_address_band_was_undercounted_but_the_layout_has_headroom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.matched_program_bands
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.matched_program_bands_disjoint

/-! ## §3. ★★★★★★ THE WIRE MAP — and the two places it MUST collapse. -/

/-- **★★★★★★ THE WIRE MAP.**  Program absolute wire ↦ pipeline absolute wire, band by band, at a
NAMED environment `V` and NAMED pipeline parameters `(wEmax, wMmax, B)`.

The register correspondence, stated once:

| program band | pipeline band |
|---|---|
| `ctrl` (1 wire)                    | `pipeCtrlBase` (wire `0`) |
| `addrZone` (`numWin` strides)      | `pipeAddrBase` (ONE `2(wEmax+wMmax)` zone) — FOLDED |
| `accBase` (`bits`)                 | adder block, low half |
| `addBase` (`bits`)                 | adder block, high half |
| `pBase` (coset product)            | `y` register |
| `wBase` (coset workspace)          | `y` register — COLLIDES with `pBase` |
| `expWire` (`numMults·wExp`)        | `pipeExpBase = eBaseDefaultVMul` |
| `recBase`                          | none — CLASSICAL record slots |
| `regBase`                          | none — dead (`MatchedEnvLayout` §5b: never read) |

⚠ The two "FOLDED"/"COLLIDES" rows are not sloppiness; they are the gap.  The pipeline has ONE
address zone and ONE multiplicand register where the program has `numWin` and two.

⚠ AND THE FALLBACK IS LOSSY TOO.  Everything outside the listed bands — the `recBase` record slots,
the dead `regBase` block, and every wire between the sparse bases — is sent to `pipeCtrlBase`.  So
`wireMap` is TOTAL but identifies three different families of wires, and must only ever be read
together with `wireMap_is_not_injective`. -/
def wireMap (V : VarEnv) (wEmax wMmax B : Nat) (q : Nat) : Nat :=
  if q = physEnvOf V "ctrl" then pipeCtrlBase
  else if physEnvOf V "addrZone" ≤ q ∧ q < physEnvOf V "addrZone" + progAddrWidth V then
    pipeAddrBase + (q - physEnvOf V "addrZone") % (2 * (wEmax + wMmax))
  else if physEnvOf V "accBase" ≤ q ∧ q < physEnvOf V "accBase" + physEnvOf V "bits" then
    pipeAdderBase wEmax wMmax + (q - physEnvOf V "accBase")
  else if physEnvOf V "addBase" ≤ q ∧ q < physEnvOf V "addBase" + physEnvOf V "bits" then
    pipeAdderBase wEmax wMmax + B + (q - physEnvOf V "addBase")
  else if physEnvOf V "pBase" ≤ q ∧ q < physEnvOf V "pBase" + progCosetWidth V then
    pipeYBase wEmax wMmax B + (q - physEnvOf V "pBase")
  else if physEnvOf V "wBase" ≤ q ∧ q < physEnvOf V "wBase" + progCosetWidth V then
    pipeYBase wEmax wMmax B + (q - physEnvOf V "wBase")
  else if physEnvOf V "expWire" ≤ q ∧ q < physEnvOf V "expWire" + progExpWidth V then
    pipeExpBase wEmax wMmax B + (q - physEnvOf V "expWire")
  else pipeCtrlBase

/-- ★★★★★ **THE EXPONENT ROW, PROVED — and it is the row §4 needs.**

At the shipped environment and `witnessS`'s satisfying pipeline point `(wEmax, wMmax, B) =
(1, 1, 136)`, the six exponent wires `400 … 405` land on `eBaseDefaultVMul 1 1 136 + k = 414 + k`,
i.e. exactly on the pipeline's exponent register, in order. -/
theorem wireMap_exponent_row (k : Nat) (hk : k < 6) :
    wireMap idealEnvG 1 1 136 (400 + k) = eBaseDefaultVMul 1 1 136 + k := by
  interval_cases k <;> rfl

/-- ★★★★★ **…AND IT IS THE `+14` SHIFT.**  `off = 14` is not chosen: it is `S.bits − expWire`
(§4), and on the exponent band the wire map IS that translation. -/
theorem wireMap_exponent_row_is_the_shift (k : Nat) (hk : k < 6) :
    wireMap idealEnvG 1 1 136 (400 + k) = 14 + (400 + k) := by
  interval_cases k <;> rfl

/-- **THE CONTROL ROW.**  The program's `ctrl = 900` goes to the pipeline's wire `0`. -/
theorem wireMap_control_row : wireMap idealEnvG 1 1 136 900 = pipeCtrlBase := rfl

/-- **THE ADDER ROWS.**  `accBase` lands in the adder block's low half and `addBase` in its high
half; disjointly, so these two program registers are NOT collapsed. -/
theorem wireMap_adder_rows (k : Nat) (hk : k < 6) :
    wireMap idealEnvG 1 1 136 (320 + k) = pipeAdderBase 1 1 + k
    ∧ wireMap idealEnvG 1 1 136 (340 + k) = pipeAdderBase 1 1 + 136 + k
    ∧ wireMap idealEnvG 1 1 136 (320 + k) < wireMap idealEnvG 1 1 136 (340 + k) := by
  have h1 : wireMap idealEnvG 1 1 136 (320 + k) = pipeAdderBase 1 1 + k := by
    interval_cases k <;> rfl
  have h2 : wireMap idealEnvG 1 1 136 (340 + k) = pipeAdderBase 1 1 + 136 + k := by
    interval_cases k <;> rfl
  exact ⟨h1, h2, by omega⟩

/-- ⚠★★★★★★ **THE COLLISION — TWO COSET REGISTERS, ONE `y` REGISTER.**

`pBase + k` and `wBase + k` have the SAME image for every `k` in the coset register.  This is the
register-level content of gap G1: the pipeline's `expMulInputAccOfVMul` footprint carries a single
`B`-wide multiplicand register, while `ge2021IdealQFTFullShor` prepares TWO coset registers and
alternates them across the `numMults` multiplications (`QFTSwap.readoutStage`'s
`pBase + (numMults % 2)·(wBase − pBase)` is the program's own record of the alternation).

Exhibited at `k = 0` and `k = 1` on NAMED wires, not as a shape claim. -/
theorem wireMap_collides_the_two_coset_registers :
    wireMap idealEnvG 1 1 136 0 = wireMap idealEnvG 1 1 136 20
    ∧ wireMap idealEnvG 1 1 136 1 = wireMap idealEnvG 1 1 136 21
    ∧ wireMap idealEnvG 1 1 136 0 = pipeYBase 1 1 136 := by
  refine ⟨rfl, rfl, rfl⟩

/-- ⚠★★★★★ **AND THE ADDRESS ZONE FOLDS.**  The program's window-`1` address wire `40 + 4` has the
same image as window-`0`'s `40`: `numWin` program zones share ONE pipeline zone of
`2(wEmax+wMmax) = 4` wires. -/
theorem wireMap_folds_the_address_zones :
    wireMap idealEnvG 1 1 136 40 = wireMap idealEnvG 1 1 136 44
    ∧ wireMap idealEnvG 1 1 136 41 = wireMap idealEnvG 1 1 136 45 := ⟨rfl, rfl⟩

/-- ⚠★★★★★★ **THE MAP IS NOT INJECTIVE — the honest headline of §3.**

Immediate from the coset collision (`0 ≠ 20`, same image).

⚠ READ THIS EXACTLY.  This is a statement about the map §3 BUILDS, not about all maps: it does not
by itself prove that no injective program→pipeline map exists.  What DOES prove an impossibility, at
`matchedS`, is the WIDTH obstruction below — `189` coset wires cannot inject into a band of at most
`19` — and that argument is about the two layouts, not about this function.  The two must not be
conflated: a translation (`toBaseCom`'s `off`) fails for the reason in §4, this map fails by
construction, and the width obstruction fails for every map at all. -/
theorem wireMap_is_not_injective : ¬ Function.Injective (wireMap idealEnvG 1 1 136) := by
  intro h
  have := h wireMap_collides_the_two_coset_registers.1
  omega

/-- ⚠★★★★★★ **THE WIDTH OBSTRUCTION — independent of every base address.**

At `matchedS`, `params.ht` (`eBaseDefaultVMul wEmax wMmax (cm+rest) = 63`) with `1 ≤ wEmax`,
`1 ≤ wMmax` forces the pipeline's data width `cm + rest ≤ 19`.  The program's coset register at
`idealPhysEnvG` is `cosetRegisterWidth 63 3 4 = 189` wires.  `189 > 19`, so the `pBase` row of the
map cannot even be INJECTIVE ON ITS OWN BAND, whatever the bases are.

⇒ At `matchedS` the gap is not a matter of choosing `off`; the target register is ten times too
narrow. -/
theorem coset_register_is_wider_than_the_pipeline_y_register
    (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions matchedS wEmax wMmax cm rest ginv y_inv_inv) :
    cm + rest ≤ 19 ∧ cm + rest < progCosetWidth idealPhysEnvG := by
  have ht := params.ht
  have h1 := params.hwEmax
  have h2 := params.hwMmax
  have hb : matchedS.bits = 63 := rfl
  have hcw : progCosetWidth idealPhysEnvG = 189 := matched_program_bands.2.1
  rw [hb] at ht
  unfold eBaseDefaultVMul at ht
  omega

/-- ⚠★★★★ **AND THE CONTROL: at `witnessS` the WIDTH obstruction does NOT fire.**

`witnessS.bits = 414` admits `cm + rest = 136`, and the shipped environment's coset register is
`cosetRegisterWidth 6 3 4 = 18 ≤ 136`.  So the previous theorem is attributable to `matchedS`'s
`bits = 63` and to nothing else — the width obstruction is a fact about the SETTING, not a generic
one, and §4/§5's obstruction at `witnessS` is a DIFFERENT one. -/
theorem width_obstruction_does_not_fire_at_witnessS :
    eBaseDefaultVMul 1 1 136 = witnessS.bits ∧ progCosetWidth idealEnvG ≤ 136 := by
  refine ⟨?_, ?_⟩
  · show eBaseDefaultVMul 1 1 136 = 414
    unfold eBaseDefaultVMul; norm_num
  · rw [shipped_program_bands.2.1]; norm_num

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.wireMap_exponent_row
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.wireMap_exponent_row_is_the_shift
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.wireMap_control_row
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.wireMap_adder_rows
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.wireMap_collides_the_two_coset_registers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.wireMap_folds_the_address_zones
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.wireMap_is_not_injective
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.coset_register_is_wider_than_the_pipeline_y_register
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.width_obstruction_does_not_fire_at_witnessS

/-! ## §4. ★★★★★★ THE LIVE HYPOTHESIS, CHARACTERISED — and DISCHARGED at `witnessS`. -/

/-- **★★★★★★ THE ONE REWRITE.**  Under `params`, `ChannelIdentification`'s fit condition is
LITERALLY `off + base = S.bits`.  Everything else in §4 is a consequence of this line.

⚠ It is `params.ht` and nothing else that does this; a version of the seam without the `params`
bundle would leave `eBaseDefaultVMul wEmax wMmax (cm+rest)` free and the analysis below would not
apply. -/
theorem fit_is_exactly_the_settings_bits (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv off base : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    (off + base = eBaseDefaultVMul wEmax wMmax (cm + rest)) ↔ (off + base = S.bits) := by
  rw [params.ht]

/-- **★★★★★ THE OFFSET IS FORCED, AND IT IS A CEILING ON THE PROGRAM'S EXPONENT BASE.**

`off = S.bits − base` and `base ≤ S.bits`.  Since `off : Nat`, a lowering offset can only push the
program's wires UP: the program's exponent base can never sit ABOVE the setting's `bits`. -/
theorem fit_forces_the_offset (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv off base : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hfit : off + base = eBaseDefaultVMul wEmax wMmax (cm + rest)) :
    base ≤ S.bits ∧ off = S.bits - base ∧ off + base = S.bits := by
  rw [params.ht] at hfit
  omega

/-- ⚠★★★★★★ **THE ATTRIBUTION CONTROL — the field the refutation rests on is NOT a dead
hypothesis.**

Every theorem below discharges `params.ht`.  If `ht` were unsatisfiable at `matchedS` the
"unsatisfiable" verdicts would be true for the WRONG reason (over-determination: a true conclusion
attributed to a cause that contributed nothing).  It is satisfiable at both named settings, at
`wEmax = wMmax = 1`:

    eBaseDefaultVMul 1 1 19  = 63  = matchedS.bits ,
    eBaseDefaultVMul 1 1 136 = 414 = witnessS.bits .

⇒ the refutation at `matchedS` is driven by `S.bits = 63 < 400`, not by an empty premise.

⚠ SCOPE: this exhibits a solution of the FIELD `ht` only.  It does NOT construct an inhabitant of
the whole `EHMulConcreteSideConditions` bundle (`hbudget`, `hfitAll`, `hfitT`, `hgg`, `hyi` are not
checked here), and must not be quoted as one. -/
theorem params_ht_is_satisfiable_at_both_settings :
    eBaseDefaultVMul 1 1 19 = matchedS.bits ∧ eBaseDefaultVMul 1 1 136 = witnessS.bits := by
  refine ⟨?_, ?_⟩
  · show eBaseDefaultVMul 1 1 19 = 63; unfold eBaseDefaultVMul; norm_num
  · show eBaseDefaultVMul 1 1 136 = 414; unfold eBaseDefaultVMul; norm_num

/-- ⚠★★★★★★ **UNSATISFIABLE AT `matchedS`, AT THE SHIPPED ENVIRONMENT.**

`matchedS.bits = 63 < 400 = physEnvOf idealEnvG "expWire"`.  So
`ChannelIdentification.shipped_hadamard_stage_is_the_exponent_placement_factor` can NEVER be applied
at `matchedS`, for any `off`, any `(wEmax, wMmax, cm, rest)` and any `params`. -/
theorem fit_is_unsatisfiable_at_matchedS_shipped_env
    (wEmax wMmax cm rest ginv y_inv_inv off : Nat)
    (params : EHMulConcreteSideConditions matchedS wEmax wMmax cm rest ginv y_inv_inv) :
    off + physEnvOf idealEnvG "expWire" ≠ eBaseDefaultVMul wEmax wMmax (cm + rest) := by
  intro hfit
  have h := (fit_forces_the_offset matchedS wEmax wMmax cm rest ginv y_inv_inv off _ params
    hfit).2.2
  have he : physEnvOf idealEnvG "expWire" = 400 := rfl
  have hb : matchedS.bits = 63 := rfl
  omega

/-- ⚠★★★★★★ **AND AT THE MATCHED ENVIRONMENT, WHERE IT IS WORSE.**

`idealPhysEnvG`'s exponent base is `1400` (it was `1200` before the 2026-08-13 address-zone
re-spacing), so re-basing the program to `bits = 63` makes the gap `1337` wires WIDER, not narrower.
⇒ moving to `idealPhysEnvG` — the fix for the WIDTH FLOOR (`PhysLayoutEnv` §3c) — does NOT fix the
wire map. -/
theorem fit_is_unsatisfiable_at_matchedS_matched_env
    (wEmax wMmax cm rest ginv y_inv_inv off : Nat)
    (params : EHMulConcreteSideConditions matchedS wEmax wMmax cm rest ginv y_inv_inv) :
    off + physEnvOf idealPhysEnvG "expWire" ≠ eBaseDefaultVMul wEmax wMmax (cm + rest) := by
  intro hfit
  have h := (fit_forces_the_offset matchedS wEmax wMmax cm rest ginv y_inv_inv off _ params
    hfit).2.2
  have he : physEnvOf idealPhysEnvG "expWire" = 1400 := rfl
  have hb : matchedS.bits = 63 := rfl
  omega

/-- **★★★★★ THE SATISFYING POINT.**  `witnessS.bits = 414`, and `eBaseDefaultVMul 1 1 136 = 414`,
so `off = 14` solves the fit condition at the shipped environment.  Both halves as one `rfl`-grade
arithmetic fact. -/
theorem witnessS_fit_point :
    witnessS.bits = 414
    ∧ eBaseDefaultVMul 1 1 136 = 414
    ∧ 14 + physEnvOf idealEnvG "expWire" = eBaseDefaultVMul 1 1 136 := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold eBaseDefaultVMul; norm_num
  · show 14 + 400 = eBaseDefaultVMul 1 1 136
    unfold eBaseDefaultVMul; norm_num

/-- ★★★★★★ **DELIVERABLE — `ChannelIdentification`'s §4 CAPSTONE, WITH ITS LIVE HYPOTHESIS
DISCHARGED.**

The shipped instantiated `hadamards` stage lowers at offset `14` and its channel IS the pipeline's
exponent-placement factor `expPlacementPrepAtMul 1 1 136 6`, at every `dim > 414`.  The wire-map
hypothesis `hfit` is GONE — supplied by `witnessS_fit_point`, not assumed.

⚠ SCOPE, and it is the whole of §5: this identifies ONE factor.  `dim` is still free here, and §5
proves that the value `dim` must take in the seam — `fullDimM witnessS 1 1 cm rest = 698` — does NOT
exceed the program's own `ctrl` wire at `14 + 900 = 914`.  So this theorem is a real, unconditional
factor identification and NOT a step of the seam. -/
theorem hadamard_stage_is_the_exponent_placement_factor_at_witnessS (dim : Nat) (hdim : 414 < dim) :
    eBaseDefaultVMul 1 1 136 = witnessS.bits
    ∧ ∃ C : BaseCom dim,
      hadamardStageInst.toBaseCom arrs dim idealEnvG 14 = some C
      ∧ BaseCom.c_equiv C (Com.embedU
          (map_qubits (fun q => q) (expPlacementPrepAtMul 1 1 136 6) : BaseUCom dim)) := by
  refine ⟨params_ht_is_satisfiable_at_both_settings.2,
    shipped_hadamard_stage_is_the_exponent_placement_factor dim 14 1 1 136 ?_ ?_⟩
  · show 14 + 400 = eBaseDefaultVMul 1 1 136
    unfold eBaseDefaultVMul; norm_num
  · show eBaseDefaultVMul 1 1 136 < dim
    rw [witnessS_fit_point.2.1]
    exact hdim

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.fit_is_exactly_the_settings_bits
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.fit_forces_the_offset
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.params_ht_is_satisfiable_at_both_settings
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.fit_is_unsatisfiable_at_matchedS_shipped_env
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.fit_is_unsatisfiable_at_matchedS_matched_env
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.witnessS_fit_point
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.hadamard_stage_is_the_exponent_placement_factor_at_witnessS

/-! ## §5. ⚠★★★★★★ THE RESIDUE — the exponent fit does NOT make the program fit.

`ProgramMarginalMatchesMeasuredOracle` lowers the program at `dim = fullDimM S wEmax wMmax cm rest`.
`uc_eval` is the ZERO matrix on an ill-typed leaf, so a wire at or above `dim` degenerates the
channel.  §5 measures whether the program's TOP wire — the lookup control, `Circ.X (var "ctrl")` in
`ChannelIdentification.prepBlock`, absolute index `physEnvOf V "ctrl"` — clears `fullDimM`.

It does not, and the reason is an EXACT identity: `params.ht` ties `fullDimM` to `S.bits` from
BOTH sides at once. -/

/-- ★★★★★★ **THE EXACT IDENTITY.**  Under `params`,

    3 · fullDimM + 4 + 4(wEmax + wMmax) = 5 · S.bits + 3(2ℓ + m) .

`fullDimM = eBase + Le + 2B` and `params.ht` says `eBase = S.bits`, i.e. `3B = S.bits − 2 −
2(wEmax+wMmax)`; eliminating `B` gives the identity.  It is an EQUALITY, not an estimate, so no
slack is being conceded. -/
theorem fullDimM_identity (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    3 * fullDimM S wEmax wMmax cm rest + 4 + 4 * (wEmax + wMmax)
      = 5 * S.bits + 3 * (S.ℓ + (S.ℓ + S.m)) := by
  have ht := params.ht
  have h1 := params.hwEmax
  rw [fullDimM_eq S wEmax wMmax cm rest h1, ht]
  unfold eBaseDefaultVMul at ht
  omega

/-- ★★★★★★ **THE JOINT CONSTRAINT.**  If the exponent register aligns AND the program's wire `top`
fits inside `fullDimM`, then

    3 · top + 12 ≤ 2 · S.bits + 3 · base + 3 · (2ℓ + m) .

Derived from `fullDimM_identity` and `2 ≤ wEmax + wMmax` (both `params` fields), with `off` and
`cm + rest` both eliminated.  This is the arithmetic form of "the wire map must place the whole
program, not just the exponent register". -/
theorem joint_fit_constraint (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv off base top : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hfit : off + base = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hfits : off + top ≤ fullDimM S wEmax wMmax cm rest) :
    3 * top + 12 ≤ 2 * S.bits + 3 * base + 3 * (S.ℓ + (S.ℓ + S.m)) := by
  have hid := fullDimM_identity S wEmax wMmax cm rest ginv y_inv_inv params
  have hoff := (fit_forces_the_offset S wEmax wMmax cm rest ginv y_inv_inv off base params hfit).2.2
  have h1 := params.hwEmax
  have h2 := params.hwMmax
  omega

/-- ⚠★★★★★★ **AND IT FAILS AT `witnessS` — THE PROGRAM'S CONTROL WIRE ESCAPES `fullDimM`.**

At `witnessS` (`bits = 414`, `ℓ = 3`, `m = 6`, so `2ℓ + m = 12`) the shipped environment's control
wire `900` needs `off + 901 ≤ fullDimM`, and the joint constraint gives
`3·901 + 12 = 2715 ≤ 2·414 + 3·400 + 3·12 = 2064`.  False.

⇒ the exponent-placement factor is identified at `witnessS` (§4) and the program STILL does not fit
the pipeline's width.  §4 must not be quoted as a step of the seam. -/
theorem program_control_wire_escapes_fullDimM_at_witnessS
    (wEmax wMmax cm rest ginv y_inv_inv off : Nat)
    (params : EHMulConcreteSideConditions witnessS wEmax wMmax cm rest ginv y_inv_inv)
    (hfit : off + physEnvOf idealEnvG "expWire" = eBaseDefaultVMul wEmax wMmax (cm + rest)) :
    fullDimM witnessS wEmax wMmax cm rest < off + (physEnvOf idealEnvG "ctrl" + 1) := by
  by_contra hcon
  rw [Nat.not_lt] at hcon
  have he : physEnvOf idealEnvG "expWire" = 400 := rfl
  have hc : physEnvOf idealEnvG "ctrl" = 900 := rfl
  rw [he] at hfit
  rw [hc] at hcon
  have h := joint_fit_constraint witnessS wEmax wMmax cm rest ginv y_inv_inv off 400 901
    params hfit hcon
  have hb : witnessS.bits = 414 := rfl
  have hl : witnessS.ℓ = 3 := rfl
  have hm : witnessS.m = 6 := rfl
  rw [hb, hl, hm] at h
  omega

/-- ⚠★★★★★★ **WHAT WOULD BE NEEDED, EXACTLY.**  For ANY setting `S` and any `params`, placing the
shipped program's control wire inside `fullDimM` while aligning its exponent register forces

    1515 ≤ 2 · S.bits + 3 · (2ℓ + m) .

At `witnessS`'s exponent column (`2ℓ + m = 12`) that is `S.bits ≥ 740`; `witnessS.bits = 414`.  At
`matchedS`'s (`2ℓ + m = 6`) it is `S.bits ≥ 749`; `matchedS.bits = 63`.  ⚠ AND the fit condition
separately forces `400 ≤ S.bits`, so `740` is the operative floor at `idealEnvG`.

⇒ THE NAMED RESIDUE OF G1: no setting in this repo satisfies it, and this inequality — not a
missing definition — is what the wire map costs. -/
theorem fitting_the_shipped_program_forces_a_large_setting (S : EHWeldSetting)
    (wEmax wMmax cm rest ginv y_inv_inv off : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hfit : off + physEnvOf idealEnvG "expWire" = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hfits : off + (physEnvOf idealEnvG "ctrl" + 1) ≤ fullDimM S wEmax wMmax cm rest) :
    1515 ≤ 2 * S.bits + 3 * (S.ℓ + (S.ℓ + S.m)) := by
  have he : physEnvOf idealEnvG "expWire" = 400 := rfl
  have hc : physEnvOf idealEnvG "ctrl" = 900 := rfl
  rw [he] at hfit
  rw [hc] at hfits
  have h := joint_fit_constraint S wEmax wMmax cm rest ginv y_inv_inv off 400 901
    params hfit hfits
  omega

/-- ⚠★★★★ **THE TWO NAMED SETTINGS ARE BOTH BELOW THE FLOOR** — the arithmetic, so the previous
theorem is not read as an abstract inequality. -/
theorem no_named_setting_clears_the_floor :
    2 * witnessS.bits + 3 * (witnessS.ℓ + (witnessS.ℓ + witnessS.m)) = 864
    ∧ 2 * matchedS.bits + 3 * (matchedS.ℓ + (matchedS.ℓ + matchedS.m)) = 144
    ∧ (864 : Nat) < 1515 ∧ (144 : Nat) < 1515 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · show 2 * 414 + 3 * (3 + (3 + 6)) = 864; norm_num
  · show 2 * 63 + 3 * (2 + (2 + 2)) = 144; norm_num

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.fullDimM_identity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.joint_fit_constraint
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.program_control_wire_escapes_fullDimM_at_witnessS
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.fitting_the_shipped_program_forces_a_large_setting
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.no_named_setting_clears_the_floor

/-! ## §6. ⚠ CONTROLS AND SCOPE — what this file does NOT prove. -/

/-- ⚠★★★★★ **THE ANTI-VACUITY CONTROL, AND IT FIRES.**

Every statement above is pinned to a NAMED environment.  At the EMPTY environment `physEnvOf`
returns `0` for every key (`GExpr.eval` resolves an unbound variable to `0`), so all nine program
bands sit at wire `0`, the layout is degenerate, and the fit condition collapses to
`off = eBaseDefaultVMul …` — satisfiable for free.  ⇒ a `∀ V` version of §4 would be VACUOUS, and
this is the theorem that says so. -/
theorem empty_env_collapses_every_band :
    physEnvOf [] "pBase" = 0 ∧ physEnvOf [] "wBase" = 0 ∧ physEnvOf [] "addrZone" = 0
    ∧ physEnvOf [] "accBase" = 0 ∧ physEnvOf [] "addBase" = 0 ∧ physEnvOf [] "expWire" = 0
    ∧ physEnvOf [] "recBase" = 0 ∧ physEnvOf [] "ctrl" = 0
    ∧ progCosetWidth [] = 0 ∧ progExpWidth [] = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ⚠★★★★★★ **THIS FILE PROVES NO SEAM.**

Three things it does NOT establish, stated as a theorem so no docstring can be read as claiming
them.

1. **`wireMap` is not a semantic relabelling.**  It is a function on wire NUMBERS.  Nothing here
   relates `BaseCom.c_eval (relabel wireMap c)` to `c_eval c` — indeed `wireMap` is not injective
   (§3), so no such transport can exist for it.
2. **`ProgramMarginalMatchesMeasuredOracle` is neither proved nor refuted.**  §5 shows the program's
   control wire escapes `fullDimM` at both named settings; turning that into a refutation of the
   marginal equation additionally needs `uc_eval`'s ill-typed-leaf behaviour to propagate through
   `physMarginalOf`, which is NOT proved here.  (`PhysLayoutEnv.width_gap_does_not_refute_the_channel`
   is the standing warning that a width gap carries no information about `c_eval`.)
3. **The `ctrl` wire's index is read from the ENVIRONMENT, not from a lowering.**  §5's `900` is
   `physEnvOf idealEnvG "ctrl"`; that the lowered program names absolute wire `off + 900` follows
   from `ChannelIdentification.prepBlock`'s `Circ.X (var "ctrl")` stage, which is quoted, not
   re-proved.

Stated as `witnessS.bits ≠ 740 ∧ matchedS.bits ≠ 749` so it cannot be discharged by accident. -/
theorem this_file_is_not_the_seam : witnessS.bits ≠ 740 ∧ matchedS.bits ≠ 749 := by
  refine ⟨?_, ?_⟩
  · show (414 : Nat) ≠ 740; norm_num
  · show (63 : Nat) ≠ 749; norm_num

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.empty_env_collapses_every_band
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap.this_file_is_not_the_seam

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.WireMap
