import FormalRV.QParamSpecPPM.CertifiedFuel
import FormalRV.QParamSpecPPM.AllocatedAssociation

/-! Reassociation derived from retained-call execution, with all allocation states preserved. -/
set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM ScopedCalls ContextualAllocation

theorem Runs.app_inv {gs ae dim fuel cfg env s0 s2 r0 r2 a b C}
    (h : Runs gs ae dim (fuel + 1) cfg env s0 s2 r0 r2 (.app a b) C) :
    ∃ (s1 : Scope) (r1 : Cursor) (A B : BaseCom dim),
      Runs gs ae dim fuel cfg env s0 s1 r0 r1 a A ∧
      Runs gs ae dim fuel cfg env s1 s2 r1 r2 b B ∧
      ∀ ρ, c_eval C ρ = c_eval (Com.useq A B) ρ := by
  cases h with
  | app left right => exact ⟨_, _, _, _, left, right, fun _ ↦ rfl⟩
  | region closed scope allocated =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp closed
    simp only [inlineAt, bind, Option.bind_eq_some_iff] at scope
    obtain ⟨⟨oa, next, names⟩, hsa, ⟨⟨ob, last, names'⟩, hsb, he⟩⟩ := scope
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, hn, ham⟩ := he
    rw [hn, ham] at hsb
    obtain ⟨r1, A, B, hA, hB, hc⟩ := allocated.app_inv
    exact ⟨⟨next, names⟩, r1, A, B,
      .region ha hsa hA, .region hb hsb hB, hc⟩

theorem Runs.app_assoc {gs ae dim fuel cfg env s0 s3 r0 r3 a b c C}
    (h : Runs gs ae dim (fuel + 2) cfg env s0 s3 r0 r3 (.app (.app a b) c) C) :
    ∃ D, Runs gs ae dim (fuel + 3) cfg env s0 s3 r0 r3 (.app a (.app b c)) D ∧
      ∀ ρ, c_eval C ρ = c_eval D ρ := by
  obtain ⟨s2, r2, AB, D, hab, hc, he⟩ := h.app_inv
  obtain ⟨s1, r1, A, B, ha, hb, heab⟩ := hab.app_inv
  refine ⟨_, (CertifiedFuel.runs_mono (by omega) ha).app
    ((CertifiedFuel.runs_succ hb).app hc), ?_⟩
  intro ρ
  rw [he, c_eval_useq, heab]
  rfl

#verify_clean Runs.app_inv
#verify_clean Runs.app_assoc
end FormalRV.QParamSpecPPM.CitedCallSemantics
