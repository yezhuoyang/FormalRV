import FormalRV.QParamSpecPPM.SpecErrorResolved

/-! Exact channel representation and separately interpreted metadata preserve the resolved
quantum column. These abstract lemmas avoid unfolding a concrete input density or definition
table when connecting the parser's instruction association to an allocated command. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SpecErrorCongruence

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

theorem quantum_channel {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {C D : BaseCom dim} (he : ∀ ρ, c_eval D ρ = c_eval C ρ)
    (hs : SpecErrorResolved.approxSpecTriple b de fuel c dim C) :
    SpecErrorResolved.approxSpecTriple b de fuel c dim D := by
  unfold SpecErrorResolved.approxSpecTriple at hs ⊢
  apply underBinders_mp1 de fuel b.binders c _ _ _ hs
  intro c' h
  cases ha : b.assumes <;> cases hp : b.ensures <;> simp only [ha, hp] at h ⊢
  rw [he]
  exact h

/-- Width and resource columns keep their own interpretation; this only changes their copy
inside the quantum SpecBlock view. No quantum assertion or approximation field is changed. -/
theorem quantum_metadata (b : SpecBlock) (resource : Resource) (qWidth : Option SExpr)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) :
    SpecErrorResolved.approxSpecTriple { b with resource, qWidth } de fuel c dim C ↔
      SpecErrorResolved.approxSpecTriple b de fuel c dim C := Iff.rfl

#verify_clean quantum_channel
#verify_clean quantum_metadata

end FormalRV.QParamSpecPPM.SpecErrorCongruence
