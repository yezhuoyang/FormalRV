import FormalRV.QParamSpecPPM.CitedAssociation

/-! Shallow association preserves the retained-call meaning and both allocation cursors. -/
set_option autoImplicit false
namespace FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM ScopedCalls ContextualAllocation CitedCallSemantics

def AllocatedAssociation.Shape.cost {a b} : AllocatedAssociation.Shape a b → Nat
  | .refl _ => 0
  | .app x y => max x.cost y.cost + 1
  | .assoc .. | .unassoc .. => 3
  | .dropLeft _ | .dropRight _ => 0
  | .addLeft _ | .addRight _ => 2
  | .trans x y => x.cost + y.cost

theorem CitedCallSemantics.Runs.nop_inv {gs ae dim fuel cfg env s0 s1 r0 r1 C}
    (h : Runs gs ae dim fuel cfg env s0 s1 r0 r1 .nop C) :
    s0 = s1 ∧ r0 = r1 ∧ ∀ ρ, c_eval C ρ = ρ := by
  obtain ⟨out, hs, ha⟩ := h.sound
  cases fuel with
  | zero => simp [inlineAt] at hs
  | succ fuel =>
    simp only [inlineAt, pure, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, hn, ham⟩ := hs
    obtain ⟨hr, he⟩ := ha.nop_inv
    refine ⟨?_, hr, he⟩
    cases s0
    cases s1
    simp_all

theorem AllocatedAssociation.Shape.runs {a b} (s : AllocatedAssociation.Shape a b)
    {gs ae dim fuel cfg env s0 s1 r0 r1 C}
    (h : Runs gs ae dim fuel cfg env s0 s1 r0 r1 a C) :
    ∃ D, Runs gs ae dim (fuel + s.cost) cfg env s0 s1 r0 r1 b D ∧
      ∀ ρ, c_eval C ρ = c_eval D ρ := by
  induction s generalizing fuel s0 s1 r0 r1 C with
  | refl => exact ⟨_, h, fun _ ↦ rfl⟩
  | @app a b x y sx sy ihx ihy =>
    obtain ⟨sm, rm, A, B, ha, hb, he⟩ := (CertifiedFuel.runs_succ h).app_inv
    obtain ⟨A', ha', heA⟩ := ihx ha
    obtain ⟨B', hb', heB⟩ := ihy hb
    have hA := CertifiedFuel.runs_mono
      (show fuel + sx.cost ≤ fuel + max sx.cost sy.cost by omega) ha'
    have hB := CertifiedFuel.runs_mono
      (show fuel + sy.cost ≤ fuel + max sx.cost sy.cost by omega) hb'
    refine ⟨Com.useq A' B', ?_, fun ρ ↦ ?_⟩
    · simpa only [cost, Nat.add_assoc] using hA.app hB
    · rw [he, c_eval_useq, heA, heB]
      rfl
  | assoc =>
    exact (CertifiedFuel.runs_mono (show fuel ≤ fuel + 2 by omega) h).app_assoc
  | unassoc a b c =>
    obtain ⟨sm, rm, A, BC, ha, hbc, he⟩ := (CertifiedFuel.runs_succ h).app_inv
    obtain ⟨sn, rn, B, D, hb, hc, heBC⟩ := (CertifiedFuel.runs_succ hbc).app_inv
    refine ⟨_, CertifiedFuel.runs_succ ((ha.app hb).app
      (CertifiedFuel.runs_succ hc)), fun ρ ↦ ?_⟩
    rw [he, c_eval_useq, heBC]
    rfl
  | dropLeft a =>
    obtain ⟨sm, rm, A, B, ha, hb, he⟩ := (CertifiedFuel.runs_succ h).app_inv
    obtain ⟨hs, hr, heA⟩ := ha.nop_inv
    subst sm
    subst rm
    exact ⟨_, hb, fun ρ ↦ by rw [he, c_eval_useq, heA]⟩
  | dropRight a =>
    obtain ⟨sm, rm, A, B, ha, hb, he⟩ := (CertifiedFuel.runs_succ h).app_inv
    obtain ⟨hs, hr, heB⟩ := hb.nop_inv
    subst s1
    subst r1
    exact ⟨_, ha, fun ρ ↦ by rw [he, c_eval_useq, heB]⟩
  | addLeft a =>
    have hn : Runs gs ae dim (fuel + 1) cfg env s0 s0 r0 r0 .nop Com.cskip :=
      .region rfl (by simp [inlineAt]) (AllocatedAs.nop cfg r0 ae dim env)
    exact ⟨_, hn.app (CertifiedFuel.runs_succ h), fun _ ↦ rfl⟩
  | addRight a =>
    have hn : Runs gs ae dim (fuel + 1) cfg env s1 s1 r1 r1 .nop Com.cskip :=
      .region rfl (by simp [inlineAt]) (AllocatedAs.nop cfg r1 ae dim env)
    exact ⟨_, (CertifiedFuel.runs_succ h).app hn, fun _ ↦ rfl⟩
  | trans x y ihx ihy =>
    obtain ⟨D, hd, he⟩ := ihx h
    obtain ⟨E, he', heq⟩ := ihy hd
    exact ⟨_, by simpa only [cost, Nat.add_assoc] using he',
      fun ρ ↦ (he ρ).trans (heq ρ)⟩

#verify_clean AllocatedAssociation.Shape.cost
#verify_clean CitedCallSemantics.Runs.nop_inv
#verify_clean AllocatedAssociation.Shape.runs
end FormalRV.QParamSpecPPM
