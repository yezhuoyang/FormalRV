import FormalRV.QParamSpecPPM.Certificates.PendingApproximation

/-!
# Exact composition of pending compiler certificates

Exact gadget composition needs cleanliness and resource commutation. It does not need an
arbitrary norm-amplification estimate whose contribution would be multiplied by zero.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PendingApproximation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Junk
open scoped Matrix.Norms.L2Operator

structure ExactSeqConditions {dim : Nat} (W W₁ W₂ : List Nat) (Cp₁ Cs₂ : BaseCom dim)
    (J₁ : DensityMat dim → DensityMat dim) : Prop where
  commutes : JunkCommutesWith J₁ Cs₂
  initial : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₁ ρ
  preserves : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₂ (c_eval Cp₁ ρ)

theorem exact_iff {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {off : Nat}
    {W : List Nat} {p₀ p₁ : PendingRun} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} :
    PendingBound dim env aenv off W p₀ p₁ Cp Cs J 0 ↔
      ∀ ρ, CleanOn dim W ρ → ideal dim env aenv off p₁ (c_eval Cp ρ) =
        J (c_eval Cs (ideal dim env aenv off p₀ ρ)) := by
  constructor
  · intro h ρ hρ
    have he := h ρ hρ
    rw [zero_mul] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  · intro h ρ hρ
    rw [h ρ hρ, sub_self, norm_zero, zero_mul]

theorem seq_exact {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {off : Nat}
    {W W₁ W₂ : List Nat} {p₀ p₁ p₂ : PendingRun}
    {Cp₁ Cp₂ Cs₁ Cs₂ : BaseCom dim} {J₁ J₂ : DensityMat dim → DensityMat dim}
    (h₁ : PendingBound dim env aenv off W₁ p₀ p₁ Cp₁ Cs₁ J₁ 0)
    (h₂ : PendingBound dim env aenv off W₂ p₁ p₂ Cp₂ Cs₂ J₂ 0)
    (hc : ExactSeqConditions W W₁ W₂ Cp₁ Cs₂ J₁) :
    PendingBound dim env aenv off W p₀ p₂ (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂)
      (J₂ ∘ J₁) 0 := by
  apply exact_iff.mpr
  intro ρ hρ
  change ideal dim env aenv off p₂ (c_eval Cp₂ (c_eval Cp₁ ρ)) =
    J₂ (J₁ (c_eval Cs₂ (c_eval Cs₁ (ideal dim env aenv off p₀ ρ))))
  rw [exact_iff.mp h₂ _ (hc.preserves ρ hρ), exact_iff.mp h₁ ρ (hc.initial ρ hρ),
    hc.commutes]

#verify_clean FormalRV.QParamSpecPPM.PendingApproximation.seq_exact

end FormalRV.QParamSpecPPM.PendingApproximation
