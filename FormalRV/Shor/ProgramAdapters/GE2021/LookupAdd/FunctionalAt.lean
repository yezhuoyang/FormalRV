/-
  FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.FunctionalAt
  ═══════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **One whole window's VALUE, with the footprint hypotheses discharged** —
  the ∀-parameter form of `LookupAdd/Functional.laWindow_value`.

  ## What changes

  `laWindow_value` carries FIVE ∀-quantified `∉ wires` families, one per stage that could disturb the
  accumulator's augend register.  Here they become TWO layout facts:

  * `haug_lt` — every augend wire lies strictly below the address zone.  This is
    `RunwayChain/Layout.pos_lt_addrBase`'s territory: the accumulator sits below `addrBase` and the
    augend wires are inside the accumulator.
  * `haug_ne` — no augend wire is one of the `W` output wires.  This is the parity/offset fact
    `RunwayMulCorrect.segOffset_ne_runwayAddendIdx` already proves: an augend bit sits at an ODD
    within-segment offset (`augendIdx b i = b + 2i + 1`) while every output wire is at an EVEN one
    (`addendIdx b i = b + 2i + 2`), and the output map IS `runwayAddendIdx`
    (`LookupAdd/Functional.posSeg_eq_runwayAddendIdx`).

  Four of the five families come from `Unlookup/WorkspaceAt.pp_stages_off` (one inequality in, four
  out); the fifth, the RESET stage, cannot come from an inequality at all — it acts ON the word
  register — so it comes from `resetStage_notMem_wires`, which is exactly `haug_ne`.

  ## What is NOT claimed

  Nothing about the phase, and nothing about which number the window adds beyond what
  `laWindow_value` already says.  This module only replaces hypotheses.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.WorkspaceAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctionalAt

open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.Contract.CircIR
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (SegCfg LowersToReader)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering (qromX)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace (wAt)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt
  (PPArgsOK pp_stages_off resetStage_notMem_wires)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering (laWindow)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional (LaPre laWindow_value)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate
  (rwEnvOf pieceCount IterReadyAt)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous (contiguousDecode)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional (segBase segReg)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. ★★★ THE WINDOW'S VALUE, ∀-PARAMETER -/

/-- **★★★ One whole window adds the table entry** — with all five footprint families replaced by
the two layout facts described in the header.

`haug_lt` is `pos_lt_addrBase`'s shape and `haug_ne` is `segOffset_ne_runwayAddendIdx`'s; neither
mentions `wires`, so a caller reasons about the LAYOUT rather than about term footprints. -/
theorem laWindow_value_at
    (env : VarEnv) (aenv : ArrEnv) (c : SegCfg) (bits gSep q : Nat)
    (W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE : GExpr)
    (H : LaPre c bits gSep q)
    (HP : PPArgsOK env wE addrBaseE ppLowE ppHighE)
    (hfrag : mzFragment (qromX W addrBase ancBase posBase posStride segLen segStride tOff
      d ctrl base) = true)
    (hlow : LowersToReader env aenv (qromX W addrBase ancBase posBase posStride segLen segStride
      tOff d ctrl base) c)
    -- ★★★ WEAKENED 2026-07-29 with the rest of the value column: a LIST equality here made every
    -- consumer uninstantiable at the window fold's `("k", 0 + k) :: env`.  See
    -- `LookupAdd/Functional.lookupAdd_value` for why the ACTION agreement is sufficient.
    (henv : ∀ f, Circ.applyNat env GE2021RunwayCertificate.rwAdder f
      = Circ.applyNat (rwEnvOf bits gSep (gSep + 1) q) GE2021RunwayCertificate.rwAdder f)
    (s : (Nat → Bool) × (Nat → Bool)) (hs : s.1 = c.st)
    (hready : IterReadyAt gSep q (pieceCount bits gSep) c.st)
    (hno : ∀ m, m < pieceCount bits gSep →
      segReg gSep m (fun i => EGate.applyNat c.impl c.st (i + q))
        + 1 * decodeReg (cuccaroAdder.addendIdx (segBase gSep m)) gSep
            (fun i => EGate.applyNat c.impl c.st (i + q))
        < 2 ^ (gSep + 1))
    -- ★ the two LAYOUT facts that replace the five `∉ wires` families
    (haug_lt : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      cuccaroAdder.augendIdx (segBase gSep m) i' + q < addrBaseE.eval env [])
    (haug_ne : ∀ m i' k, m < pieceCount bits gSep → i' < gSep + 1 → k < WE.eval env aenv →
      cuccaroAdder.augendIdx (segBase gSep m) i' + q
        ≠ wAt env aenv posBaseE posStrideE segLenE segStrideE k) :
    contiguousDecode gSep (pieceCount bits gSep)
        (fun i => (Circ.denote env aenv
          (laWindow W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base
            WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE) s).1 (i + q))
      = contiguousDecode gSep (pieceCount bits gSep) (fun i => c.st (i + q))
        + c.word % 2 ^ c.W := by
  refine laWindow_value env aenv c bits gSep q W addrBase ancBase posBase posStride segLen
    segStride tOff d ctrl base WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
    ppHighE H hfrag hlow henv s hs hready hno
    (fun m i' hm hi => (pp_stages_off env aenv wE addrBaseE ppLowE ppHighE HP _
      (haug_lt m i' hm hi)).1)
    (fun m i' hm hi => (pp_stages_off env aenv wE addrBaseE ppLowE ppHighE HP _
      (haug_lt m i' hm hi)).2.1)
    (fun m i' hm hi => (pp_stages_off env aenv wE addrBaseE ppLowE ppHighE HP _
      (haug_lt m i' hm hi)).2.2.1)
    (fun m i' hm hi => (pp_stages_off env aenv wE addrBaseE ppLowE ppHighE HP _
      (haug_lt m i' hm hi)).2.2.2)
    (fun m i' hm hi => resetStage_notMem_wires env aenv WE posBaseE posStrideE segLenE segStrideE _
      (fun k hk => haug_ne m i' k hm hi hk))

/-! ## §2. THE TWO LAYOUT FACTS ARE ABOUT THE LAYOUT, NOT ABOUT TERMS

Both are consequences of facts the tree already carries, and §2 records the route rather than
re-deriving it — the point of the refactor is that a caller now reasons here instead of about
`Circ.wires`. -/

/-- **★ The augend/word disjointness is PARITY.**  Augend bit `i` of segment `m` sits at
within-segment offset `2i+1` (odd); every output wire sits at `2i'+2` (even).  At the shipped
widths: augend wires `{1,3,5,7} ∪ {10,12,14,16}`, word wires `{2,4,6,11,13}` — disjoint. -/
theorem shipped_augend_word_disjoint :
    ((List.range 2).flatMap (fun m => (List.range 4).map (fun i => 9 * m + 2 * i + 1)))
      = [1, 3, 5, 7, 10, 12, 14, 16]
    ∧ (((List.range 2).flatMap (fun m => (List.range 4).map (fun i => 9 * m + 2 * i + 1))).all
        (fun a => !([2, 4, 6, 11, 13].contains a))) = true := by
  constructor <;> decide

/-- **★ …and every augend wire is below the address zone**, which is `haug_lt` at the shipped
numbers: the accumulator tops out at `18` and `addrBase = 19`. -/
theorem shipped_augend_below_addrBase :
    (((List.range 2).flatMap (fun m => (List.range 4).map (fun i => 9 * m + 2 * i + 1))).all
      (fun a => a < 19)) = true := by decide

end FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctionalAt

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctionalAt.laWindow_value_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctionalAt.shipped_augend_word_disjoint
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctionalAt.shipped_augend_below_addrBase
