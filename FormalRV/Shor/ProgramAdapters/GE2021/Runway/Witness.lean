/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Witness
  ───────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **ANTI-VACUITY** for the carry-runway adder — an explicit parameter tuple
  and entry state satisfying EVERY hypothesis of the columns at once, in the paper's CONTIGUOUS
  register layout.

  ★ WITNESS is legitimately a SINK in the module DAG.  A joint non-degeneracy witness is only worth
  anything if ONE tuple satisfies the COST, FUNCTIONAL/value and SUPPORT hypotheses SIMULTANEOUSLY
  (the repo's own `audit-dischargeability-not-just-axioms` rule), so this module depends on
  `Runway/{Base,Cost,Functional,Value,ValueGate}.lean`.  What matters for the separation is the
  other direction: NOTHING imports this file.

  ## ⚠ THE WITNESS BIT-PATTERN MOVED, AND THE OLD ONE IS INERT

  The relocation map (`RelocatedTransport.lean:15-19`, `relocate_carry` / `_augend` / `_addend`)
  sends interleaved augend slot `i` (wire `accBase+2i+1`) to `accBase+i` and addend slot `i`
  (wire `accBase+2i+2`) to `addBase+i`.  At `(bits, gSep, pieceLen, q) = (6, 3, 4, 0)`:
  `pieceCount = 2`, `L = 4`, `A = q + 2·4 = 8`; piece 0 is `relocatedAdderCircuit 0 8 4` and
  piece 1 is `relocatedAdderCircuit 4 13 4`.  So the old true-set `{1, 3, 4, 6}` maps to
  `{0, 1, 9, 10}`.

  ⚠ The old pattern is not merely wrong here — it is INERT: `{1,3,4,6}` lands entirely inside the
  two ACCUMULATOR bands `[0,4) ∪ [4,8)`, leaving both addend bands all-zero, so both pieces add 0
  and the circuit's output equals its input.  That is why the witness had to be recomputed rather
  than re-indexed by hand.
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

/-! ## §1. STRUCTURAL non-degeneracy of the emitted chain -/

/-- Non-degeneracy of the emitted chain, PARAMETRICALLY: with at least one piece it is not the
identity gate.  (`Gate.I` and `Gate.seq` are different constructors.)

⚠ THE SUBJECT CHANGED, AND SO DID THE ROUTE.  The pre-repair version said
`Circ.toGate … rwAdder ≠ Gate.I` and proved it by rewriting with `gRunwayAdd_toGate`, which no
longer exists — see `Runway/Functional.lean`'s header for why a relocated TERM-level lowering
cannot be built.  This is the same claim about the certified right-hand side the program is now
proved to ACT as; §3 below carries the SEMANTIC non-degeneracy, which is the stronger of the two
and is the one this repo has been burned by not having. -/
theorem gRunwayAdd_nonidentity (bits gSep pieceLen q : Nat)
    (hpc : 0 < pieceCount bits gSep) :
    relocRunwayAddAt pieceLen q (q + pieceCount bits gSep * pieceLen) (pieceCount bits gSep)
      ≠ Gate.I := by
  obtain ⟨n, hn⟩ : ∃ n, pieceCount bits gSep = n + 1 := ⟨pieceCount bits gSep - 1, by omega⟩
  rw [hn]
  intro h
  exact Gate.noConfusion h

/-! ## §2. ANTI-VACUITY — a witness with two pieces, a live carry, and a non-trivial output

A ∀-theorem whose hypotheses are unsatisfiable is worthless however clean its axioms, and
`#verify_clean` cannot see that.  The tuple below satisfies EVERY hypothesis of the value column
and is non-degenerate on each axis that could hide a vacuous claim:

  * `pieceCount = 2` — the loop runs more than once, so the fold is not the empty product;
  * `pieceLen = 4` — each piece runs 4 MAJ and 4 UMA iterations, so neither inner loop is empty;
  * `toff = 16 > 0` — the emitted circuit is not the identity;
  * output `9`, operands `3` and `6` — the output is neither `0` nor either operand, and `9 ≥ 2^3`
    so the CARRY GENUINELY LANDS IN THE RUNWAY, which is the entire point of the construction —
    and unlike the pre-repair file that last clause is now STATED (§2's last conjunct), not merely
    asserted in prose about the number 9. -/

/-- The witness state, in the PAPER'S CONTIGUOUS coordinates: augend payload `3` in piece 0's
accumulator band (wires 0, 1), addend payload `6` in piece 0's addend band (wires 9, 10); every
ancilla / runway / addend-pad bit clear.

Derived, not guessed: old wire 1 (aug i=0) → 0; old 3 (aug i=1) → 1; old 4 (add i=1) → 9;
old 6 (add i=2) → 10. -/
def witF : Nat → Bool := fun i => i == 0 || i == 1 || i == 9 || i == 10

/-- Entry cleanliness at the six guarded wires: carry-ins 12 and 17, runways 3 and 7, addend-tops
11 and 16. -/
theorem wit_kClean : relocKCleanAt 4 0 8 2 witF := by
  intro j hj
  rcases j with _ | _ | j
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · omega

/-- The operand VALUES are unchanged from the pre-repair witness — deliberately, so the
certificate's arithmetic content is identical and only the coordinates move. -/
theorem wit_operands : relocSegAugAt 4 0 0 witF = 3 ∧ relocSegAddendAt 4 8 0 witF = 6 := by
  constructor <;> decide

/-- The witness output, obtained FROM the ∀-theorem (not by re-running the circuit): piece 0's
4-wide CONTIGUOUS accumulator band `[0,4)` holds `3 + 6 = 9`.  `9 ≥ 2^3`, so the deferred carry
lands on the runway wire `q + 0·pieceLen + (pieceLen-1) = 3`. -/
theorem gRunwayAdd_witness_value :
    relocSegRegAt 4 0 0 (Circ.applyNat (rwEnvOf 6 3 4 0) rwAdder witF) = 9 := by
  have hA : (0 : Nat) + pieceCount 6 3 * 4 = 8 := rfl
  have h := gRunwayAdd_piece_value 6 3 4 0 (by norm_num) witF (hA ▸ wit_kClean) 0 (by decide)
  rw [hA] at h
  rw [h, wit_operands.1, wit_operands.2]

/-- **★ THE NON-VACUITY CERTIFICATE.**  An explicit parameter tuple satisfying every hypothesis of
the theorems above, with ≥ 2 pieces, ≥ 2 loop iterations per piece, a positive Toffoli count, a
stated output that is neither `0` nor either operand — and, NEW, the circuit fact that the carry
really is deposited on the runway wire.

★ THE COST CONJUNCT SURVIVES UNCHANGED at `toff = 16`: the relocated MAJ/UMA cell is an `.ite`
whose BOTH branches are CX;CX;CCX, and both sweeps still run `pieceLen` trips, so the per-piece
count is identical to the interleaved one. -/
theorem gRunwayAdd_nonvacuous :
    ∃ bits gSep pieceLen q : Nat,
      0 < pieceLen
      ∧ 2 ≤ pieceCount bits gSep
      ∧ 2 ≤ pieceLen
      ∧ (Circ.cost (rwEnvOf bits gSep pieceLen q) arrs rwAdder).toff = 16
      ∧ rwAdder.hasCall = false
      ∧ ∃ f : Nat → Bool,
          relocKCleanAt pieceLen q (q + pieceCount bits gSep * pieceLen)
            (pieceCount bits gSep) f
          ∧ relocSegAugAt pieceLen q 0 f = 3
          ∧ relocSegAddendAt pieceLen (q + pieceCount bits gSep * pieceLen) 0 f = 6
          ∧ relocSegRegAt pieceLen q 0
              (Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f) = 9
          ∧ Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f
              (rwAccBase pieceLen q 0 + (pieceLen - 1)) = true := by
  refine ⟨6, 3, 4, 0, by norm_num, by decide, by norm_num, ?_, rwAdder_hasCall,
    witF, wit_kClean, wit_operands.1, wit_operands.2, gRunwayAdd_witness_value, ?_⟩
  · rw [gRunwayAdd_toff]
    decide
  · rw [gRunwayAdd_represents 6 3 4 0]
    decide

/-! ## §3. ★★ THE LAYOUT IS LOAD-BEARING — an ATTRIBUTABLE negative control

The pre-repair file had no theorem demonstrating that the value column could catch a layout error
at all.  This is that theorem: read the SAME output of the SAME program at the INTERLEAVED index
family the pre-repair column used, and the piece equation FAILS.  So `gRunwayAdd_piece_value` is a
claim about WHERE the register is, not only about what it holds.

The interleaved family is written out (`fun i => 0 + 2·i + 1`, width 4 — the pre-repair
`segRegAt 3 0 0`) rather than named, so this survives the deletion of the interleaved vocabulary
and is self-contained.

MEASURED: the contiguous reading is `9` (= 3 + 6, carry in the runway since `9 ≥ 2^3`) and the
interleaved reading is `2`.  `2` is also ≠ the interleaved operand sum, so the control fails both
as an equation and as a coincidence. -/
theorem gRunwayAdd_piece_value_refutes_interleaved :
    relocSegRegAt 4 0 0 (Circ.applyNat (rwEnvOf 6 3 4 0) rwAdder witF) = 9
      ∧ decodeReg (fun i => 0 + 2 * i + 1) 4
          (Circ.applyNat (rwEnvOf 6 3 4 0) rwAdder witF) = 2 := by
  refine ⟨gRunwayAdd_witness_value, ?_⟩
  rw [gRunwayAdd_represents 6 3 4 0]
  decide

/-- ★ **SEMANTIC non-degeneracy**: the shipped adder is not the identity ACTION.  Piece 0's
register reads `3` on entry and `9` on exit at the witness tuple, so no ∀-state theorem above is
a statement about an inert gadget. -/
theorem gRunwayAdd_acts_nonidentically :
    relocSegRegAt 4 0 0 witF = 3
      ∧ relocSegRegAt 4 0 0 (Circ.applyNat (rwEnvOf 6 3 4 0) rwAdder witF) = 9
      ∧ Circ.applyNat (rwEnvOf 6 3 4 0) rwAdder witF ≠ witF := by
  refine ⟨by decide, gRunwayAdd_witness_value, ?_⟩
  intro h
  have h9 : relocSegRegAt 4 0 0 (Circ.applyNat (rwEnvOf 6 3 4 0) rwAdder witF) = 9 :=
    gRunwayAdd_witness_value
  rw [h] at h9
  exact absurd h9 (by decide)

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_nonidentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.wit_kClean
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.wit_operands
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_witness_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_nonvacuous
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_piece_value_refutes_interleaved
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_acts_nonidentically
