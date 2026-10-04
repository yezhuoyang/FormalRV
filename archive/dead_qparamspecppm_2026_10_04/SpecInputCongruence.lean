import FormalRV.QParamSpecPPM.SpecErrorCongruence

/-! Input representation changes must preserve the actual canonical density, not merely
the names of its bands. In particular, an initial explicit zero writer is redundant under
the existing zero-background convention. This does not remove a nonzero initialization or
change any output assertion or approximation annotation. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SpecInputCongruence

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

theorem zero_fold (xs : List Nat) :
    xs.foldl (fun g w ↦ setAt g w false) (fun _ ↦ false) = (fun _ ↦ false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have he : setAt (fun _ ↦ false) x false = (fun _ ↦ false) := by
      funext q
      simp [setAt]
    simpa only [List.foldl_cons,he] using ih

theorem prepend_zero (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (band : Band) (writer : Writer) :
    Ket.toVec de fuel c dim (.w (.tensor (.ketConst false band) writer)) =
      Ket.toVec de fuel c dim (.w writer) := by
  simp [Ket.toVec,Ket.denote,Writer.denote,zero_fold]

/-- Reuse a source triple after proving equality of its input density at each original
binder valuation. The postcondition, including its approximation field, is retained. -/
theorem quantum_pre (source target : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (hb : target.binders = source.binders)
    (hp : target.ensures = source.ensures)
    (hi : underBinders de fuel source.binders c fun c' ↦
      match source.assumes,target.assumes with
      | some a,some b => ApproximateSpec.inputDensity de fuel c' dim a =
          ApproximateSpec.inputDensity de fuel c' dim b
      | _,_ => False)
    (hs : SpecErrorResolved.approxSpecTriple source de fuel c dim C) :
    SpecErrorResolved.approxSpecTriple target de fuel c dim C := by
  unfold SpecErrorResolved.approxSpecTriple at hs ⊢
  rw [hb,hp]
  refine underBinders_mp2 de fuel source.binders c _ _ _ ?_ hs hi
  intro c' hs hi
  cases ha : source.assumes <;> cases ht : target.assumes <;>
    cases hp : source.ensures <;> simp only [ha,ht,hp] at hs hi ⊢
  rw [← hi]
  exact hs

#verify_clean zero_fold
#verify_clean prepend_zero
#verify_clean quantum_pre

end FormalRV.QParamSpecPPM.SpecInputCongruence
