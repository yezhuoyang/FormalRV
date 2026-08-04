/-
  FormalRV.Shor.CFS.EHTruncReadout — the VALUE-PARAMETRIC truncated masked readout, and its
  instantiation at the two-register Ekerå–Håstad target `ehCfsTarget g h N x y = (g^x·h^y) % N`.

  The single-register masked readout `truncCleanReadout … e = maskedDotVal (residues of
  modexpProd g N m e) …` is ALREADY value-parametric in its residue SOURCE.  We factor that value
  slot (`truncReadoutForValue`, the reviewer's `truncStepsForValue`), so the truncated CRT readout can
  be aimed at ANY target value — in particular the two-register EH target — instead of duplicating the
  residue-accumulation arithmetic.

  Contents:
    • `truncReadoutForValue P numP N bits t V` — the truncated masked CRT readout of an ARBITRARY
      target value `V`  (`= maskedDotVal (residues of V) (N≫t) 0 truncSteps`).
    • `truncCleanReadout_eq_forValue` — the single-register readout is the special case
      `V = modexpProd g N m e`  (definitional: `truncCleanReadout = truncReadoutForValue ∘ modexpProd`).
    • `ehTruncReadout` — the value-readout aimed at `ehCfsTarget g h N x y`.
    • `truncReadoutForValue_lt` / `ehTruncReadout_lt` — the readout is `< N≫t`.

  HONEST: no new CIRCUIT here.  Just the value-parametric readout interface, glueing the CFS masked
  readout to the EH target; the two-register welded gate + its deviation are separate steps.  No
  `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.CoherentMaskedSelect
import FormalRV.Shor.CFS.EHCfsTarget

namespace FormalRV.CFS

open FormalRV.CFS.EHCfsTarget

/-- **Value-parametric truncated masked CRT readout.**  The truncated masked dot product over the
    residue bits of an ARBITRARY target value `V` (`(V % Pⱼ).testBit k`), modulus `Q = N≫t`, clean
    seed `0`, paper truncated step list.  This is the reviewer's `truncStepsForValue`: the value slot
    of the existing single-register readout, exposed so the readout can be aimed at any target. -/
noncomputable def truncReadoutForValue (P : Nat → Nat) (numP N bits t V : Nat) : Nat :=
  maskedDotVal (fun j k => (V % P j).testBit k) (N / 2 ^ t) 0 (truncSteps P numP N bits t)

/-- The single-register clean readout is the value-readout at `V = modexpProd g N m e` (definitional).
    Exhibits `truncCleanReadout` as the special case of the value-parametric readout, so everything
    proved about the value-readout specialises back. -/
theorem truncCleanReadout_eq_forValue (P : Nat → Nat) (numP g N m bits t e : Nat) :
    truncCleanReadout P numP g N m bits t e
      = truncReadoutForValue P numP N bits t (modexpProd g N m e) := rfl

/-- **The two-register EH truncated readout.**  The masked truncated CRT readout aimed at the
    Ekerå–Håstad target `ehCfsTarget g h N x y = (g^x·h^y) % N` — the value the two-register masked
    oracle must approximate.  This is the two-exponent analogue of `truncCleanReadout … e` (which
    targets the single-base `g^e`). -/
noncomputable def ehTruncReadout (P : Nat → Nat) (numP g h N bits t x y : Nat) : Nat :=
  truncReadoutForValue P numP N bits t (ehCfsTarget g h N x y)

theorem ehTruncReadout_def (P : Nat → Nat) (numP g h N bits t x y : Nat) :
    ehTruncReadout P numP g h N bits t x y
      = truncReadoutForValue P numP N bits t (ehCfsTarget g h N x y) := rfl

/-- The value-readout is a residue modulo `Q = N≫t` (given `0 < N≫t`). -/
theorem truncReadoutForValue_lt (P : Nat → Nat) (numP N bits t V : Nat) (hQ : 0 < N / 2 ^ t) :
    truncReadoutForValue P numP N bits t V < N / 2 ^ t :=
  maskedDotVal_lt (fun j k => (V % P j).testBit k) (N / 2 ^ t) hQ (truncSteps P numP N bits t) 0 hQ

/-- The EH truncated readout is a residue modulo `Q = N≫t`. -/
theorem ehTruncReadout_lt (P : Nat → Nat) (numP g h N bits t x y : Nat) (hQ : 0 < N / 2 ^ t) :
    ehTruncReadout P numP g h N bits t x y < N / 2 ^ t :=
  truncReadoutForValue_lt P numP N bits t (ehCfsTarget g h N x y) hQ

#verify_clean truncCleanReadout_eq_forValue
#verify_clean truncReadoutForValue_lt
#verify_clean ehTruncReadout_lt

end FormalRV.CFS

#verify_clean FormalRV.CFS.ehTruncReadout_def
