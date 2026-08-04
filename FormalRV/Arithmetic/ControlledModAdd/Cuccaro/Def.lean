/-
  FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Def
  ────────────────────────────────────────────────
  THE Cuccaro/SQIR instance data — layout, implementation, workspace roles.

  **No proofs.**  This is the shared leaf that all four certificate modules
  (`Layout` / `Functional` / `Ancilla` / `Cost`) import, so that they can talk
  about the same object without importing each other.  That is what makes the
  certificates independent: `Cost.lean` and `Functional.lean` share only this
  file and `Contracts.lean`.

  The gate is the existing SQIR-faithful Cuccaro controlled modular adder
  `FormalRV.BQAlgo.sqir_style_controlledModAddConst_gate bits 2 N c controlIdx 1`
  (`Cuccaro/CuccaroSQIRDirtyFlag/CuccaroModularAddDefinitions.lean:70`) — the
  one the verified modular multiplier and hence `VerifiedShor.correct` actually
  run.  Nothing is redefined.

  The layout fields are chosen to be *definitionally* the fields of
  `VerifiedShor.ControlledModAdd.sqirCuccaroLayout`, so the compatibility file
  can rebuild the legacy object by `rfl`.
-/
import FormalRV.Arithmetic.ControlledModAdd.Contracts
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroModularAddDefinitions

namespace FormalRV.Arithmetic.ControlledModAdd.Cuccaro

open FormalRV.Framework (Gate)
open FormalRV.BQAlgo

/-- **The SQIR/Cuccaro register layout.**

* data/target register: the `2·bits`-wide Cuccaro block at `q_start = 2`;
* comparison flag: wire `1`;
* top carry: wire `2 + 2·bits`;
* total width: `sqir_modmult_rev_anc bits = 3·bits + 11` (the SQIR `ModMult.v`
  reverse workspace);
* an admissible caller control wire lives below the block (`< 2`) or above the
  cassette (`≥ 2 + 2·bits + 1`).

Field-for-field identical to `VerifiedShor.ControlledModAdd.sqirCuccaroLayout`. -/
noncomputable def cuccaroLayout : Layout where
  ancillaWidth := sqir_modmult_rev_anc
  flagPos := fun _ => 1
  topCarryPos := fun bits => 2 + 2 * bits
  workspaceUpperBound := fun bits => 2 + 2 * bits + 1
  inputEncode := fun _ acc => cuccaro_input_F 2 false 0 acc
  targetDecode := fun bits => cuccaro_target_val bits 2
  readDecode := fun bits => cuccaro_read_val bits 2
  controlAllowed := fun bits controlIdx =>
    controlIdx < 2 ∨ 2 + 2 * bits + 1 ≤ controlIdx

/-- **The SQIR/Cuccaro implementation** — the live controlled modular adder. -/
noncomputable def cuccaroImpl : Impl where
  layout := cuccaroLayout
  gate := fun bits N c controlIdx =>
    sqir_style_controlledModAddConst_gate bits 2 N c controlIdx 1

/-- **The workspace-role assignment (B2.1).**  Splitting the legacy
six-conjunct bundle by *role* rather than by conjunct index:

* `cleanWires`      = the flag (`1`) and the top carry (`2 + 2·bits`) —
                      legacy conjuncts 5 and 4;
* `cleanRegisters`  = the read register decoder — legacy conjunct 3;
* `borrowedWires`   = the caller's control wire — legacy conjunct 6
                      (the control bit is *not* an ancilla: it is owned by the
                      caller, may be `true` or `false`, and is restored, not
                      zeroed — exactly `RestoresBorrowed`, not `ReturnsZero`);
* `resetWires`      = `∅` — this gadget is fully reversible; there is no
                      measured/reset workspace.  The slot is deliberately kept
                      so the measured twin can populate it without changing the
                      contract. -/
noncomputable def cuccaroRoles : WorkspaceRoles where
  cleanWires := fun bits _ => {1, 2 + 2 * bits}
  cleanRegisters := fun bits _ => [cuccaro_read_val bits 2]
  borrowedWires := fun _ controlIdx => {controlIdx}
  resetWires := fun _ _ => ∅

/-! ## Convenience unfoldings

`simp` lemmas so the certificate modules never need to `unfold` the instance
data (and so the compatibility file's `rfl` obligations stay small). -/

@[simp] theorem cuccaroImpl_gate (bits N c controlIdx : Nat) :
    cuccaroImpl.gate bits N c controlIdx
      = sqir_style_controlledModAddConst_gate bits 2 N c controlIdx 1 := rfl

@[simp] theorem cuccaroImpl_ancillaWidth (bits : Nat) :
    cuccaroImpl.layout.ancillaWidth bits = sqir_modmult_rev_anc bits := rfl

@[simp] theorem cuccaroImpl_flagPos (bits : Nat) :
    cuccaroImpl.layout.flagPos bits = 1 := rfl

@[simp] theorem cuccaroImpl_topCarryPos (bits : Nat) :
    cuccaroImpl.layout.topCarryPos bits = 2 + 2 * bits := rfl

@[simp] theorem cuccaroImpl_controlAllowed (bits controlIdx : Nat) :
    cuccaroImpl.layout.controlAllowed bits controlIdx
      = (controlIdx < 2 ∨ 2 + 2 * bits + 1 ≤ controlIdx) := rfl

theorem cuccaroImpl_run (s : Spec) (x controlIdx : Nat) (control : Bool) :
    cuccaroImpl.run s x controlIdx control
      = FormalRV.BQAlgo.Gate.applyNat
          (sqir_style_controlledModAddConst_gate s.bits 2 s.modulus s.addend controlIdx 1)
          (FormalRV.Framework.update (cuccaro_input_F 2 false 0 x) controlIdx control) :=
  rfl

end FormalRV.Arithmetic.ControlledModAdd.Cuccaro
