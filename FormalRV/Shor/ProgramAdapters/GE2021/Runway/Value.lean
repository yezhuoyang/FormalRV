/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Value
  ────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **FUNCTIONAL correctness ON THE PROGRAM** — the piece theorem for the
  shipped `gRunwayAdd`, at every parameter.

  This module is the two-line COLLECTOR that composes `Runway/Functional.lean`'s action agreement
  with `Runway/ValueGate.lean`'s pure-`Gate` induction.  It proves no arithmetic of its own.

  ## What this module DELIBERATELY does not import

  * `GE2021/Runway/Cost.lean` — a value theorem must not depend on a resource count.
  * `GE2021/Runway/Layout.lean`, `Config6.lean`, `Witness.lean`.

  Moved verbatim from `GE2021RunwayCertificate` §6 (the two program-side theorems).
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueGate
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional
  (segStride segBase segReg_segAdd_exact_base)
open FormalRV.Shor.RunwayWindowed.RunwayLayout (segAddAt runwayAddKAt)

set_option autoImplicit false
set_option maxRecDepth 40000

/-- **★★★ THE PIECE THEOREM, ON THE PROGRAM, AT EVERY PARAMETER.**  Run the frozen GE2021
carry-runway adder on any state whose pieces are clean; then EVERY piece's `pieceLen`-bit register
holds exactly that piece's `a_m + b_m`.

This is `Circ.applyNat` of the SHIPPED program — no `flatC`, no `#guard`, no single-configuration
`decide`. -/
theorem gRunwayAdd_piece_value (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (f : Nat → Bool) (hclean : kCleanAt (pieceLen - 1) q (pieceCount bits gSep) f)
    (m : Nat) (hm : m < pieceCount bits gSep) :
    segRegAt (pieceLen - 1) q m (Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f)
      = segAugAt (pieceLen - 1) q m f + segAddendAt (pieceLen - 1) q m f := by
  rw [gRunwayAdd_represents bits gSep pieceLen q hL f]
  exact segRegAt_runwayAddKAt_eq (pieceLen - 1) q (pieceCount bits gSep) f hclean m hm

/-- The same statement with every index written out in GE2021's own vocabulary: piece `m` lives at
`q + m·(2·pieceLen+1)`, its augend register is `pieceLen` bits at `… + 2i+1`, its addend payload is
`pieceLen - 1` bits at `… + 2i+2`. -/
theorem gRunwayAdd_piece_value_explicit (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (f : Nat → Bool) (hclean : kCleanAt (pieceLen - 1) q (pieceCount bits gSep) f)
    (m : Nat) (hm : m < pieceCount bits gSep) :
    decodeReg (fun i => q + m * (2 * pieceLen + 1) + 2 * i + 1) pieceLen
        (Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f)
      = decodeReg (fun i => q + m * (2 * pieceLen + 1) + 2 * i + 1) (pieceLen - 1) f
        + decodeReg (fun i => q + m * (2 * pieceLen + 1) + 2 * i + 2) (pieceLen - 1) f := by
  have hidxA : cuccaroAdder.augendIdx (q + segBase (pieceLen - 1) m)
      = fun i => q + m * (2 * pieceLen + 1) + 2 * i + 1 := by
    funext i
    show q + segBase (pieceLen - 1) m + 2 * i + 1 = _
    rw [segBase_reparam pieceLen m hL]
  have hidxB : cuccaroAdder.addendIdx (q + segBase (pieceLen - 1) m)
      = fun i => q + m * (2 * pieceLen + 1) + 2 * i + 2 := by
    funext i
    show q + segBase (pieceLen - 1) m + 2 * i + 2 = _
    rw [segBase_reparam pieceLen m hL]
  have hw : pieceLen - 1 + 1 = pieceLen := by omega
  have h := gRunwayAdd_piece_value bits gSep pieceLen q hL f hclean m hm
  unfold segRegAt segAugAt segAddendAt at h
  rw [hidxA, hidxB, hw] at h
  exact h

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_piece_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_piece_value_explicit
