import FormalRV.QParamSpec.Hoare.Tactics
import FormalRV.QParamPPM.MeasureResetCore

/-!
# Measure and reset: the triple of the core command

The command `if measure q then X q else skip end` measures wire `q` and flips it on outcome 1.
`reset_lands_in_zero` is its triple in the density semantics: from every state it ends with wire
`q` in `|0⟩`. `set_lands_in_one` composes it with an `X` as a decorated program.

These are statements about the command of the density semantics, the program that `reset.prog`
writes with a record. The compiled stages of the example are checked by the theorems that
`README.md` lists.
-/

set_option autoImplicit false

namespace FormalRV.Examples.MeasureReset

open FormalRV.Framework FormalRV.QParamSpec.Hoare
open FormalRV.Framework.BaseUCom (X)
open FormalRV.QParamPPM.MeasureResetCore

variable {dim : Nat} {q : Nat}

/-- Measure wire `q` and flip it on outcome 1. -/
noncomputable def reset (dim q : Nat) : BaseCom dim := com{ if measure q then X q else skip end }

/-- `X` on wire `q` takes a state with the wire in `|1⟩` to one with the wire in `|0⟩`. -/
theorem flip_one (hq : q < dim) : {{ SuppAt dim q true }} X q {{ SuppAt dim q false }} := by
  hoare_gate
  intro ρ h
  rw [uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose]
  exact suppAt_flip_tf hq h

/-- `X` on wire `q` takes a state with the wire in `|0⟩` to one with the wire in `|1⟩`. -/
theorem flip_zero (hq : q < dim) : {{ SuppAt dim q false }} X q {{ SuppAt dim q true }} := by
  hoare_gate
  intro ρ h
  rw [uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose]
  exact suppAt_flip_ft hq h

/-- **Measure and reset ends in `|0⟩`**: from every state, measuring wire `q` and flipping it on
outcome 1 leaves the wire in `|0⟩`. -/
theorem reset_lands_in_zero (hq : q < dim) :
    {{ fun _ ↦ True }} if measure q then X q else skip end {{ SuppAt dim q false }} := by
  hoare_meas SuppAt dim q true, SuppAt dim q false, SuppAt dim q false, SuppAt dim q false
  case one => exact flip_one hq
  case zero => hoare_skip
  case pre =>
    intro ρ _
    rw [BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose]
    exact ⟨suppAt_of_proj dim q true ρ, suppAt_of_proj dim q false ρ⟩
  case post => exact fun _ _ ↦ suppAt_add

/-- **Reset, then `X`, ends in `|1⟩`**, written as a decorated program. -/
theorem set_lands_in_one (hq : q < dim) :
    {{ fun _ ↦ True }} if measure q then X q else skip end ;; X q {{ SuppAt dim q true }} :=
  decorated
    {{ fun _ ↦ True }}
    if measure q then X q else skip end by exact reset_lands_in_zero hq
    {{ SuppAt dim q false }}
    X q by exact flip_zero hq
    {{ SuppAt dim q true }}

example (hq : q < dim) : {{ fun _ ↦ True }} reset dim q {{ SuppAt dim q false }} :=
  reset_lands_in_zero hq

end FormalRV.Examples.MeasureReset
