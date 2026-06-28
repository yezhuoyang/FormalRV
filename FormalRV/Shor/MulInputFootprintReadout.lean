/-
  FormalRV.Shor.MulInputFootprintReadout — Task 4C (step C): the explicit y-register READOUT of the full
  multiplier footprint, and the resulting INJECTIVITY of `v ↦ mulInputOf … v` on residues `v < 2^bits`.

  This is the honest, reusable core of the footprint→compact bridge.  It does NOT prove a dimension-changing
  equality `f_to_vec foot (mulInputOf … v) = basis_vector (2^bits) v` (that is ill-typed in spirit).  It
  proves the EXPLICIT READOUT: decoding the y-register of `mulInputOf … v` recovers `v` (mod `2^bits`), hence
  the map `v ↦ mulInputOf … v` is injective on `v < 2^bits` — distinguished by the y-register bits alone,
  with all control/address/scratch positions fixed/canonical.

  Reuse only: `mulInputOf_eq_encodeReg`, `encodeReg_at`, `decodeReg_eq_mod_of_testBit` (the layout lemmas),
  `ulookup_ctrl_idx = 0`.  No `sorry`/axioms/native_decide.

  NB: this is the data-register readout, the piece a control-Born-marginal equivalence between the full
  footprint and the compact target would consume.  The full Born-marginal theorem itself (Task 4C step B)
  is NOT proved here — see the report.
-/
import FormalRV.Arithmetic.Windowed.WindowedCircuitCorrect
import FormalRV.Arithmetic.Windowed.WindowedInPlace
import FormalRV.Arithmetic.Correctness  -- canonical home of `FormalRV.Framework.funbool_to_nat_agree`
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.MulInputFootprintReadout

open FormalRV.Framework FormalRV.BQAlgo FormalRV.Shor.WindowedCircuit

/-- The qubit index of bit `i` of the y-register inside the full multiplier footprint:
    `yBase + i` with `yBase = 1 + 2w + A.span bits`. -/
def yRegIdx (A : Adder) (w bits i : Nat) : Nat := (1 + 2 * w + A.span bits) + i

/-- **y-register readout (per bit).**  Bit `i` (`i < bits = numWin·w`) of the y-register of
    `mulInputOf … v` is exactly `v.testBit i`. -/
theorem mulInputOf_yReg_testBit (A : Adder) (w bits numWin v : Nat)
    (hbits : numWin * w = bits) (i : Nat) (hi : i < bits) :
    mulInputOf A w bits numWin v (yRegIdx A w bits i) = v.testBit i := by
  unfold yRegIdx
  rw [mulInputOf_eq_encodeReg A w bits numWin v _ (by unfold ulookup_ctrl_idx; omega),
      encodeReg_at (1 + 2 * w + A.span bits) (numWin * w) v i (by omega)]

/-- **y-register readout (whole register).**  Decoding the `bits`-wide y-register of `mulInputOf … v`
    returns `v % 2^bits`. -/
theorem mulInputOf_yReg_decode (A : Adder) (w bits numWin v : Nat) (hbits : numWin * w = bits) :
    decodeReg (yRegIdx A w bits) bits (mulInputOf A w bits numWin v) = v % 2 ^ bits :=
  decodeReg_eq_mod_of_testBit (yRegIdx A w bits) bits v (mulInputOf A w bits numWin v)
    (fun i hi => mulInputOf_yReg_testBit A w bits numWin v hbits i hi)

/-- The readout recovers `v` exactly when `v` is a residue `< 2^bits`. -/
theorem mulInputOf_yReg_decode_of_lt (A : Adder) (w bits numWin v : Nat)
    (hbits : numWin * w = bits) (hv : v < 2 ^ bits) :
    decodeReg (yRegIdx A w bits) bits (mulInputOf A w bits numWin v) = v := by
  rw [mulInputOf_yReg_decode A w bits numWin v hbits, Nat.mod_eq_of_lt hv]

/-- **Injectivity on residues.**  On `v < 2^bits`, `v ↦ mulInputOf … v` is injective: two footprint states
    that agree everywhere must encode the same residue (the y-register decodes back to `v`). -/
theorem mulInputOf_inj_of_lt (A : Adder) (w bits numWin v₁ v₂ : Nat)
    (hbits : numWin * w = bits) (h₁ : v₁ < 2 ^ bits) (h₂ : v₂ < 2 ^ bits)
    (heq : mulInputOf A w bits numWin v₁ = mulInputOf A w bits numWin v₂) : v₁ = v₂ := by
  have d := mulInputOf_yReg_decode_of_lt A w bits numWin v₁ hbits h₁
  rw [heq, mulInputOf_yReg_decode_of_lt A w bits numWin v₂ hbits h₂] at d
  exact d.symm

-- `funbool_to_nat_agree` (binary-digit uniqueness) now lives canonically in
-- `FormalRV/Arithmetic/Correctness.lean` (namespace `FormalRV.Framework`, next to `funbool_to_nat_congr`);
-- it is re-exported into scope here via the `open FormalRV.Framework` above.

#verify_clean FormalRV.Shor.MulInputFootprintReadout.mulInputOf_yReg_testBit
#verify_clean FormalRV.Shor.MulInputFootprintReadout.mulInputOf_yReg_decode_of_lt
#verify_clean FormalRV.Shor.MulInputFootprintReadout.mulInputOf_inj_of_lt

end FormalRV.Shor.MulInputFootprintReadout
