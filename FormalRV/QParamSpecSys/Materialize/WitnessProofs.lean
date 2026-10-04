import FormalRV.QParamSpecSys.Materialize.ParameterScope

/-! Specialize a proved parameter family without expanding its trace. Recognition proposes
parameters; exact binding equality and the proved family's admission guard are checked before
any proof is returned. The proposition fixes the machine, source and all required contracts.
This instantiates existing universal proofs; it does not invent missing implementation lemmas.
-/
namespace FormalRV.QParamSpecSys.WitnessProofs
open Materialize
set_option autoImplicit false

structure Family (Claim : Bindings → Prop) where
  Parameters : Type
  bindings : Parameters → Bindings
  recognize : Bindings → Option Parameters
  admitted : Parameters → Bool
  proved : ∀ parameters, admitted parameters = true → Claim (bindings parameters)

variable {Claim : Bindings → Prop}

def Family.check (family : Family Claim) (actual : Bindings) : Bool :=
  match family.recognize actual with
  | none => false
  | some parameters => family.admitted parameters && decide (family.bindings parameters = actual)

theorem Family.sound (family : Family Claim) (actual : Bindings)
    (accepted : family.check actual = true) : Claim actual := by
  unfold Family.check at accepted
  split at accepted
  · contradiction
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    rw [← accepted.2]
    exact family.proved _ accepted.1

/-- The returned value carries the proof, not just a successful numeric test. -/
def Family.synthesize (family : Family Claim) (actual : Bindings) :
    Option (PLift (Claim actual)) :=
  if accepted : family.check actual = true then some ⟨family.sound actual accepted⟩ else none

theorem Family.synthesizes_iff (family : Family Claim) (actual : Bindings) :
    (family.synthesize actual).isSome = family.check actual := by
  simp only [Family.synthesize]
  split <;> simp_all

theorem Family.registered (family : Family Claim) (parameters : family.Parameters)
    (recognized : family.recognize (family.bindings parameters) = some parameters)
    (admitted : family.admitted parameters = true) :
    (family.synthesize (family.bindings parameters)).isSome = true := by
  rw [family.synthesizes_iff]
  simp [Family.check, recognized, admitted]

#verify_clean Family.sound
#verify_clean Family.synthesize
#verify_clean Family.synthesizes_iff
#verify_clean Family.registered
end FormalRV.QParamSpecSys.WitnessProofs
