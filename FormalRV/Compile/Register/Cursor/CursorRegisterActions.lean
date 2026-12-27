import FormalRV.Compile.Register.Cursor.CursorRegister
import FormalRV.Compile.Register.Partial.PartialLogicalActions

/-!
# Source Pauli actions on the cursor observation

This module derives canonical source Pauli actions for the generated cursor observation, at the actual
resolved address (`action`, `action_right`, `measurement`, `conjugation`, with `physical_hermitian`). No
observation-action equation is supplied by the caller. All three Pauli kinds and every valid logical slot of a
declared block are covered.
-/

namespace FormalRV.Compile.CursorRegisterActions

open CursorRegister AddressedPauliMatrix TranslationValidation
open FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.QParamQEC.Syntax (CodeBlock)

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat}
  {inventory : List GroundFactor} {ports : PreparationExecution.Ports} {place : Placement}

theorem action
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (wire : Fin sourceWidth)
    (port : PreparationOutput.Port)
    (bound : PreparationOutput.resolve code dataCapacity ports wire.val = some port)
    (kind : PKind) (branch : Fin (observation c h block).count) :
    (observation c h block).operator branch *
        PreparationOutput.physical code width place port kind =
      axisMat sourceWidth [⟨wire.val, kind⟩] * (observation c h block).operator branch := by
  cases hm : c.mapping wire with
  | none =>
      have hn := (c.unbound wire).mp hm
      simp [bound] at hn
  | some slot =>
      obtain ⟨actual, ha, hc⟩ := c.bound wire slot hm
      have heq : actual = port := Option.some.inj (ha.symm.trans bound)
      subst actual
      obtain ⟨hmem, hlocal, hval⟩ :=
        InventoryLogicalLayout.coordinate_exact code.k inventory port slot hc
      let blockIndex : Fin (addresses inventory).length :=
        ⟨(addresses inventory).idxOf (port.1, port.2.1), List.idxOf_lt_length_of_mem hmem⟩
      obtain ⟨p, hp, he⟩ := InventoryRegisterActions.declared_intertwines block width place
        inventory h blockIndex ⟨port.2.2, hlocal⟩ kind
      have hb : (addresses inventory)[blockIndex] = (port.1, port.2.1) :=
        List.getElem_idxOf _
      have hf : PreparationOutput.physical code width place port kind =
          SignedPauliMatrix.signedMatrix width
            (ambient width code.n (place (port.1, port.2.1)) p) :=
        AddressedExecution.model_factor_exact code width place (PreparationOutput.factor port kind)
          p hp
      have hh : (PreparationOutput.physical code width place port kind).conjTranspose =
          PreparationOutput.physical code width place port kind := by
        rw [hf]
        exact SignedPauliMatrix.signedMatrix_hermitian _ _
          (CodeInterpretation.checked_logical_real code block.checked kind _ hlocal p hp)
      apply PartialLogicalActions.bound_action (layout c) (full h block) _ wire
        (slot.castAdd (width - code.n * (addresses inventory).length))
        (by simp [mapping, hm]) kind _ hh branch
      rw [hf]
      change slot.val = code.k * blockIndex.val + port.2.2 at hval
      simpa only [hb, ← hval, Fin.val_castAdd] using! he

theorem physical_hermitian (block : CertifiedCodeBlock.Certificate code)
    (port : PreparationOutput.Port) (kind : PKind) (hl : port.2.2 < code.k) :
    (PreparationOutput.physical code width place port kind).conjTranspose =
      PreparationOutput.physical code width place port kind := by
  obtain ⟨p, hp, _⟩ := block.logical_action kind ⟨port.2.2, hl⟩
  have hf := AddressedExecution.model_factor_exact code width place
    (PreparationOutput.factor port kind) p hp
  unfold PreparationOutput.physical
  rw [hf]
  exact SignedPauliMatrix.signedMatrix_hermitian _ _
    (CodeInterpretation.checked_logical_real code block.checked kind _ hl p hp)

theorem action_right
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (wire : Fin sourceWidth)
    (port : PreparationOutput.Port)
    (bound : PreparationOutput.resolve code dataCapacity ports wire.val = some port)
    (kind : PKind) (branch : Fin (observation c h block).count) :
    PreparationOutput.physical code width place port kind *
        ((observation c h block).operator branch).conjTranspose =
      ((observation c h block).operator branch).conjTranspose *
        axisMat sourceWidth [⟨wire.val, kind⟩] := by
  have hl : port.2.2 < code.k := by
    cases hm : c.mapping wire with
    | none => have hn := (c.unbound wire).mp hm; simp [bound] at hn
    | some slot =>
      obtain ⟨actual, ha, hc⟩ := c.bound wire slot hm
      have he : actual = port := Option.some.inj (ha.symm.trans bound)
      subst actual
      exact (InventoryLogicalLayout.coordinate_exact code.k inventory port slot hc).2.1
  have ht := congrArg Matrix.conjTranspose (action c h block wire port bound kind branch)
  have hk : (axisMat sourceWidth [⟨wire.val, kind⟩]).conjTranspose =
      axisMat sourceWidth [⟨wire.val, kind⟩] := SignedPauliMatrix.opsMat_hermitian _ _
  simpa only [Matrix.conjTranspose_mul, physical_hermitian block port kind hl,
    hk] using! ht

theorem measurement
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (wire : Fin sourceWidth)
    (port : PreparationOutput.Port)
    (bound : PreparationOutput.resolve code dataCapacity ports wire.val = some port)
    (kind : PKind) (ρ : Density width) (outcome : Bool) :
    (observation c h block).run (projHalf (PreparationOutput.physical code width place port kind)
        outcome * ρ * projHalf (PreparationOutput.physical code width place port kind) outcome) =
      projHalf (axisMat sourceWidth [⟨wire.val, kind⟩]) outcome *
        (observation c h block).run ρ *
          projHalf (axisMat sourceWidth [⟨wire.val, kind⟩]) outcome :=
  (observation c h block).measurement _ _ (action c h block wire port bound kind)
    (action_right c h block wire port bound kind) ρ outcome

theorem conjugation
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (wire : Fin sourceWidth)
    (port : PreparationOutput.Port)
    (bound : PreparationOutput.resolve code dataCapacity ports wire.val = some port)
    (kind : PKind) (ρ : Density width) :
    (observation c h block).run (PreparationOutput.physical code width place port kind * ρ *
        (PreparationOutput.physical code width place port kind).conjTranspose) =
      axisMat sourceWidth [⟨wire.val, kind⟩] * (observation c h block).run ρ *
        (axisMat sourceWidth [⟨wire.val, kind⟩]).conjTranspose :=
  (observation c h block).conjugation _ _ (action c h block wire port bound kind) ρ

#verify_clean action
#verify_clean physical_hermitian
#verify_clean action_right
#verify_clean measurement
#verify_clean conjugation

end FormalRV.Compile.CursorRegisterActions
