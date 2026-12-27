import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackChannel

/-!
# Add-back selected flag branch: sign and record

This module shows that the selected flag branch of the add-back has the sign and record value its source ket
must state: the `output` word with `output_flag`, `output_record`, `output_off` and `output_rail1`, and the
branch phase `phase_value`. These pointwise facts keep the retained record, since forgetting it would lose
the deferred phase.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackPoststate

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open ModAddBackRow (flagW)
open HoareModAddBackPlacement (Layout)
open HoareModAddBackLabels (InputFacts afterAdd)
open HoareModAddBackChain (wrap result)
open HoareXReadoutInstrument (branch phase)

def output (dim off bits cb rOff p b m : Nat) (f : BasisFn) : BasisFn :=
  branch (off + flagW bits) 1 (cb + rOff) 1 m (afterAdd dim off bits cb p b f)

theorem afterAdd_flag (dim off bits cb p b : Nat) (f : BasisFn) :
    afterAdd dim off bits cb p b f (off + flagW bits) = b.testBit bits := by
  unfold afterAdd
  rw [HoareConstAddCoherent.labOut_flag _ _ _ _ _ _ _ _ (by unfold flagW; omega)]
  exact HoareModAddBackLabels.wrap_bit bits b

theorem phase_value (dim off bits cb p b : Nat) (f : BasisFn) (m : Fin (2 ^ 1)) :
    phase (off + flagW bits) 1 1 m.val (afterAdd dim off bits cb p b f) =
      (-1 : ℂ) ^ (m.val * wrap bits b) := by
  have hm : m.val = 0 ∨ m.val = 1 := by have := m.isLt; omega
  rcases hm with hm | hm <;>
    simp [phase, afterAdd_flag, hm, wrap]

theorem output_flag (dim off bits cb rOff p b m : Nat) (f : BasisFn)
    (h : Layout dim off bits cb rOff) :
    output dim off bits cb rOff p b m f (off + flagW bits) = false := by
  have hd := h.records_after
  unfold output
  simpa only [Nat.mul_zero, Nat.add_zero] using!
    HoareXReadoutInstrument.branch_data (off + flagW bits) 1 (cb + rOff) 1 m
      (afterAdd dim off bits cb p b f) (by decide)
      (by intro i j hi hj; unfold flagW; omega) 0 (by decide)

theorem output_record (dim off bits cb rOff p b m : Nat) (f : BasisFn) :
    output dim off bits cb rOff p b m f (cb + rOff) = m.testBit 0 := by
  exact HoareXReadoutInstrument.branch_record (off + flagW bits) 1 (cb + rOff) 1 m
    (afterAdd dim off bits cb p b f) 0 (by decide)

theorem output_off (dim off bits cb rOff p b m q : Nat) (f : BasisFn)
    (hf : q ≠ off + flagW bits) (hr : q ≠ cb + rOff) :
    output dim off bits cb rOff p b m f q = afterAdd dim off bits cb p b f q := by
  exact HoareXReadoutInstrument.branch_off (off + flagW bits) 1 (cb + rOff) 1 m q
    (afterAdd dim off bits cb p b f) (by omega) (by omega)

theorem output_rail1 (dim off bits cb rOff p b m k : Nat) (f : BasisFn)
    (h : Layout dim off bits cb rOff) (hk : k < bits + 1) :
    output dim off bits cb rOff p b m f (off + (3 * k + 1)) =
      (result bits p b).testBit k := by
  have hd := h.records_after
  rw [output_off _ _ _ _ _ _ _ _ _ f (by unfold flagW; omega) (by omega)]
  unfold afterAdd
  rw [HoareConstAddCoherent.labOut_rail1 true _ _ _ _ _ _ _ _ k hk]
  rfl

#verify_clean afterAdd_flag
#verify_clean phase_value
#verify_clean output_flag
#verify_clean output_record
#verify_clean output_off
#verify_clean output_rail1

end FormalRV.Audit.Gidney2025.HoareModAddBackPoststate
