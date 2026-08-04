/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Witness
  ───────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **ANTI-VACUITY** for the carry-runway adder — an explicit parameter tuple
  and entry state satisfying EVERY hypothesis of the columns at once.

  ★ WITNESS is legitimately a SINK in the module DAG.  A joint non-degeneracy witness is only worth
  anything if ONE tuple satisfies the COST, FUNCTIONAL/value and SUPPORT hypotheses SIMULTANEOUSLY
  (the repo's own `audit-dischargeability-not-just-axioms` rule), so this module depends on
  `Runway/{Base,Cost,Functional,Value,ValueGate}.lean`.  What matters for the separation is the
  other direction: NOTHING imports this file.

  ## What this module DELIBERATELY does not import

  * `GE2021/Runway/Layout.lean` and `GE2021/Runway/Config6.lean` — not needed by the witness.
  * `FormalRV.Contract.*` — no obligation is stated here.

  Moved verbatim from `GE2021RunwayCertificate` §3 (`gRunwayAdd_nonidentity`) and §7.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Cost
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Value
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueGate
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets arrs)
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo

set_option autoImplicit false
set_option maxRecDepth 40000

/-- Non-degeneracy of the emitted term, PARAMETRICALLY: with at least one piece the adder is not
the identity gate.  (`Gate.I` and `Gate.seq` are different constructors.) -/
theorem gRunwayAdd_nonidentity (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (hpc : 0 < pieceCount bits gSep) :
    Circ.toGate (rwEnvOf bits gSep pieceLen q) rwAdder ≠ Gate.I := by
  rw [gRunwayAdd_toGate bits gSep pieceLen q hL]
  obtain ⟨n, hn⟩ : ∃ n, pieceCount bits gSep = n + 1 := ⟨pieceCount bits gSep - 1, by omega⟩
  rw [hn]
  intro h
  exact Gate.noConfusion h

/-! ## ANTI-VACUITY — a witness with two pieces, a live carry, and a non-trivial output

A ∀-theorem whose hypotheses are unsatisfiable is worthless however clean its axioms, and
`#verify_clean` cannot see that.  The tuple below satisfies EVERY hypothesis of the value column and
is non-degenerate on each axis that could hide a vacuous claim:

  * `pieceCount = 2` — the loop runs more than once, so the fold is not the empty product;
  * `pieceLen = 4` — each piece runs 4 MAJ and 4 UMA iterations, so neither inner loop is empty;
  * `toff = 16 > 0` — the emitted circuit is not the identity;
  * output `9`, operands `3` and `6` — the output is neither `0` nor either operand, and `9 ≥ 2^3`
    so the CARRY GENUINELY LANDS IN THE RUNWAY, which is the entire point of the construction. -/

/-- The witness state: augend payload `3` (bits 1, 3), addend payload `6` (bits 4, 6), every
ancilla / runway / addend-top bit clear. -/
def witF : Nat → Bool := fun i => i == 1 || i == 3 || i == 4 || i == 6

theorem wit_kClean : kCleanAt 3 0 2 witF := by
  intro j hj
  rcases j with _ | _ | j
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · omega

theorem wit_operands : segAugAt 3 0 0 witF = 3 ∧ segAddendAt 3 0 0 witF = 6 := by
  constructor <;> decide

/-- The witness output, obtained FROM the ∀-theorem (not by re-running the circuit): piece 0's
4-bit register holds `3 + 6 = 9`.  `9 ≥ 8`, so the runway bit is set. -/
theorem gRunwayAdd_witness_value :
    segRegAt 3 0 0 (Circ.applyNat (rwEnvOf 6 3 4 0) rwAdder witF) = 9 := by
  have h := gRunwayAdd_piece_value 6 3 4 0 (by norm_num) witF wit_kClean 0 (by decide)
  rw [h, wit_operands.1, wit_operands.2]

/-- **★ THE NON-VACUITY CERTIFICATE.**  An explicit parameter tuple satisfying every hypothesis of
the theorems above, with ≥ 2 pieces, ≥ 2 loop iterations per piece, a positive Toffoli count, and a
stated output that is neither `0` nor either operand. -/
theorem gRunwayAdd_nonvacuous :
    ∃ bits gSep pieceLen q : Nat,
      0 < pieceLen
      ∧ 2 ≤ pieceCount bits gSep
      ∧ 2 ≤ pieceLen
      ∧ (Circ.cost (rwEnvOf bits gSep pieceLen q) arrs rwAdder).toff = 16
      ∧ rwAdder.hasCall = false
      ∧ ∃ f : Nat → Bool,
          kCleanAt (pieceLen - 1) q (pieceCount bits gSep) f
          ∧ segAugAt (pieceLen - 1) q 0 f = 3
          ∧ segAddendAt (pieceLen - 1) q 0 f = 6
          ∧ segRegAt (pieceLen - 1) q 0
              (Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f) = 9 := by
  refine ⟨6, 3, 4, 0, by norm_num, by decide, by norm_num, ?_, rwAdder_hasCall,
    witF, wit_kClean, wit_operands.1, wit_operands.2, gRunwayAdd_witness_value⟩
  rw [gRunwayAdd_toff]
  decide

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_nonidentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.wit_kClean
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.wit_operands
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_witness_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_nonvacuous
