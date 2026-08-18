/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Value
  ────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **FUNCTIONAL correctness ON THE PROGRAM** — the piece theorem for the
  shipped `gRunwayAdd`, at every parameter, in the paper's CONTIGUOUS register layout.

  This module is the two-line COLLECTOR that composes `Runway/Functional.lean`'s action agreement
  with `Runway/ValueGate.lean`'s pure-`Gate` induction.  It proves no arithmetic of its own.

  ## What this module DELIBERATELY does not import

  * `GE2021/Runway/Cost.lean` — a value theorem must not depend on a resource count.
  * `GE2021/Runway/Layout.lean`, `Config6.lean`, `Witness.lean`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueGate
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo

set_option autoImplicit false
set_option maxRecDepth 40000

/-- **★★★ THE PIECE THEOREM, ON THE PROGRAM, AT EVERY PARAMETER.**  Run the frozen GE2021
carry-runway adder on any state whose pieces are clean; then EVERY piece's `pieceLen`-bit
accumulator register — the CONTIGUOUS band `[q + m·pieceLen, q + (m+1)·pieceLen)` — holds exactly
that piece's `a_m + b_m`, carry deposited in its runway.

This is `Circ.applyNat` of the SHIPPED program — no `flatC`, no `#guard`, no single-configuration
`decide`.

★ RESTATED FROM THE INTERLEAVED FORM.  The old statement read the augend at
`cuccaroAdder.augendIdx (q + segBase (pieceLen-1) m)` = `q + m·(2·pieceLen+1) + 2i + 1` and the
addend two wires above it.  Under the repair the register lives at `q + m·pieceLen + i` and the
addend at `q + pieceCount·pieceLen + m·(pieceLen+1) + i`, so ONLY the index family moved — which
is exactly what the repair moved.  The width parameter is now `pieceLen` rather than `pieceLen-1`:
the relocated adder's natural width IS the full register, so the truncated-subtraction
re-parameterisation disappears from the statement and survives only inside the payload width,
where it belongs.

★ `hL : 0 < pieceLen` IS RETAINED.  It is what makes `(pieceLen-1)+1 = pieceLen`, i.e. what makes
the runway EXIST.  It does NOT exclude the degenerate corner: at `pieceLen = 1` the payload width
is `0` and both operand terms are identically `0` — see `ValueFold.pieceLen_one_is_degenerate`. -/
theorem gRunwayAdd_piece_value (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (f : Nat → Bool)
    (hclean : relocKCleanAt pieceLen q (q + pieceCount bits gSep * pieceLen)
                (pieceCount bits gSep) f)
    (m : Nat) (hm : m < pieceCount bits gSep) :
    relocSegRegAt pieceLen q m (Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f)
      = relocSegAugAt pieceLen q m f
        + relocSegAddendAt pieceLen (q + pieceCount bits gSep * pieceLen) m f := by
  rw [gRunwayAdd_represents bits gSep pieceLen q f]
  exact relocSegRegAt_relocRunwayAddAt_eq pieceLen q (q + pieceCount bits gSep * pieceLen) hL
    (pieceCount bits gSep) (le_refl _) f hclean m hm

/-- The same statement with every index written out in GE2021's own vocabulary, so the wire
arithmetic can be checked by eye against `anc/estimate_costs.py:164-166`: piece `m`'s accumulator
is `pieceLen` bits at `q + m·pieceLen + i`, its augend payload the low `pieceLen-1` of those, and
its addend payload `pieceLen-1` bits at `q + pieceCount·pieceLen + m·(pieceLen+1) + i`.

⚠ HONEST NOTE ON ITS CONTENT.  Under the repair this is `rfl`-equal to `gRunwayAdd_piece_value` —
the new index functions ARE the definitions verbatim — so its proof collapses to a single
application and it carries NO new content.  The pre-repair version was NOT free: it needed
`segBase_reparam` plus two `funext` bridges to turn `segBase (pieceLen-1) m` into
`m·(2·pieceLen+1)`.  It is kept only so the indices are legible on the page. -/
theorem gRunwayAdd_piece_value_explicit (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (f : Nat → Bool)
    (hclean : relocKCleanAt pieceLen q (q + pieceCount bits gSep * pieceLen)
                (pieceCount bits gSep) f)
    (m : Nat) (hm : m < pieceCount bits gSep) :
    decodeReg (fun i => q + m * pieceLen + i) pieceLen
        (Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f)
      = decodeReg (fun i => q + m * pieceLen + i) (pieceLen - 1) f
        + decodeReg
            (fun i => q + pieceCount bits gSep * pieceLen + m * (pieceLen + 1) + i)
            (pieceLen - 1) f :=
  gRunwayAdd_piece_value bits gSep pieceLen q hL f hclean m hm

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_piece_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_piece_value_explicit
