import FormalRV.QParamSpecPPM.Allocator.ContextualAllocation
import FormalRV.QParamSpecPPM.Capsules.HCompilerCertificate

/-!
# Allocator transport through sequence association

This module transports the allocator exactly through printed sequence association. The evolving record
map is recovered from the real allocator at each split and is preserved by each composition. The main
results are `AllocatedAs.unique`, `AllocatedAs.app_inv`, `AllocatedAs.app_assoc` and
`AllocatedAs.seqAll_append`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ContextualAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM.AllocatorStructure
open FormalRV.QParamPPM.QuarterRotEncapsulation

theorem AllocatedAs.unique {cfg : Placement} {before after₁ after₂ : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {p : QParamPPMAST} {C D : BaseCom dim}
    (hC : AllocatedAs cfg before after₁ ae dim env p C)
    (hD : AllocatedAs cfg before after₂ ae dim env p D) :
    after₁ = after₂ ∧ ∀ ρ, c_eval C ρ = c_eval D ρ := by
  obtain ⟨c, A, hc, hA, heA⟩ := hC
  obtain ⟨d, B, hd, hB, heB⟩ := hD
  have h := Option.some.inj (hc.symm.trans hd)
  have hcd : c = d := (Prod.mk.inj h).1
  subst d
  have hab : A = B := Option.some.inj (hA.symm.trans hB)
  subst B
  refine ⟨?_, fun ρ => (heA ρ).symm.trans (heB ρ)⟩
  cases after₁
  cases after₂
  have hs := (Prod.mk.inj h).2
  cases hs
  rfl

theorem AllocatedAs.app_inv {cfg : Placement} {s0 s2 : Cursor} {ae : ArrEnv}
    {dim : Nat} {env : VarEnv} {a b : QParamPPMAST} {C : BaseCom dim}
    (h : AllocatedAs cfg s0 s2 ae dim env (.app a b) C) :
    ∃ (s1 : Cursor) (A B : BaseCom dim),
      AllocatedAs cfg s0 s1 ae dim env a A ∧ AllocatedAs cfg s1 s2 ae dim env b B ∧
      ∀ ρ, c_eval C ρ = c_eval (Com.useq A B) ρ := by
  obtain ⟨c, actual, ha, hd, he⟩ := h
  obtain ⟨ca, base1, cm1, cb, hca, hcb, rfl⟩ := (alloc_app_some_iff _ _ _ _ _ _ _ _ _ _ _).mp ha
  cases ea : ca.toBaseCom ae dim env 0 with
  | none => simp only [Circ.toBaseCom, ea] at hd; cases hd
  | some A =>
    cases eb : cb.toBaseCom ae dim env 0 with
    | none => simp only [Circ.toBaseCom, ea, eb] at hd; cases hd
    | some B =>
      simp only [Circ.toBaseCom, ea, eb, Option.some.injEq] at hd
      subst actual
      exact ⟨⟨base1, cm1⟩, A, B, ⟨ca, A, hca, ea, fun _ ↦ rfl⟩,
        ⟨cb, B, hcb, eb, fun _ ↦ rfl⟩, fun ρ ↦ (he ρ).symm⟩

theorem AllocatedAs.app_assoc {cfg : Placement} {s0 s3 : Cursor} {ae : ArrEnv}
    {dim : Nat} {env : VarEnv} {a b c : QParamPPMAST} {C : BaseCom dim}
    (h : AllocatedAs cfg s0 s3 ae dim env (.app (.app a b) c) C) :
    AllocatedAs cfg s0 s3 ae dim env (.app a (.app b c)) C := by
  obtain ⟨s2, AB, D, hab, hc, he⟩ := h.app_inv
  obtain ⟨s1, A, B, ha, hb, heab⟩ := hab.app_inv
  apply (ha.app (hb.app hc)).congr
  intro ρ
  rw [he, c_eval_useq_rw, heab]
  exact (HCompilerCertificate.seq_assoc_eval A B D ρ).symm

/-- Concatenating printed instruction lists is compatible with the actual threaded allocator. -/
theorem AllocatedAs.seqAll_append {cfg : Placement} {s0 s1 s2 : Cursor} {ae : ArrEnv}
    {dim : Nat} {env : VarEnv} (as bs : List QParamPPMAST) {A B : BaseCom dim}
    (ha : AllocatedAs cfg s0 s1 ae dim env (QParamPPMAST.seqAll as) A)
    (hb : AllocatedAs cfg s1 s2 ae dim env (QParamPPMAST.seqAll bs) B) :
    AllocatedAs cfg s0 s2 ae dim env (QParamPPMAST.seqAll (as ++ bs)) (Com.useq A B) := by
  induction as generalizing s0 A with
  | nil =>
    obtain ⟨he, hA⟩ := ha.nop_inv
    subst s1
    exact hb.congr (fun ρ ↦ by rw [c_eval_useq_rw, hA])
  | cons a tail ih =>
    cases bs with
    | nil =>
      obtain ⟨he, hB⟩ := hb.nop_inv
      subst s2
      rw [List.append_nil]
      exact ha.congr (fun ρ ↦ by rw [c_eval_useq_rw, hB])
    | cons b rest =>
      cases tail with
      | nil => exact ha.app hb
      | cons a' tail =>
        obtain ⟨sm, H, T, hh, ht, he⟩ := ha.app_inv
        have hc := hh.app (ih ht)
        apply hc.congr
        intro ρ
        rw [c_eval_useq_rw, he, c_eval_useq_rw, c_eval_useq_rw, c_eval_useq_rw]

#verify_clean FormalRV.QParamSpecPPM.ContextualAllocation.AllocatedAs.app_inv
#verify_clean FormalRV.QParamSpecPPM.ContextualAllocation.AllocatedAs.app_assoc
#verify_clean FormalRV.QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append

end FormalRV.QParamSpecPPM.ContextualAllocation
