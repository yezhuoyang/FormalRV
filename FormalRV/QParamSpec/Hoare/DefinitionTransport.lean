import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Source contracts across agreeing reachable definitions

This module transports universal source contracts across define environments that agree on the
reachable definitions. Numeric guards and both assertion columns are checked separately: `guardApps`
and `guard_defEnv_congr` handle the guards, `assertionHolds_defEnv_congr` the assertions, and
`block_defEnv_fields_congr` combines them for a whole `SpecBlock`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.QParamSpec.CtxCongr

/-- Numeric definitions reachable from a guard, including its bounded quantifiers. -/
def guardApps : SProp' → List String
  | .tt | .ff => []
  | .cmp _ l r => SExpr.appsOf l ++ SExpr.appsOf r
  | .not p | .allAmp _ p => guardApps p
  | .and l r | .or l r | .imp l r | .iff l r => guardApps l ++ guardApps r
  | .allLt _ b p | .exLt _ b p => SExpr.appsOf b ++ guardApps p

/-- Reuse the expression interpreter congruence also for the source's numeric guard. -/
theorem guard_defEnv_congr (de₁ de₂ : DefEnv) (names : List String)
    (hag : DefAgreeOn de₁ de₂ names) (hcl : DefClosedOn de₁ names) (fuel : Nat)
    (p : SProp') (hp : ∀ x ∈ guardApps p, x ∈ names) (c : Ctx) :
    SProp'.holds de₁ fuel c p ↔ SProp'.holds de₂ fuel c p := by
  induction p generalizing c with
  | tt | ff => rfl
  | cmp op l r =>
    simp only [SProp'.holds,
      evalF_defEnv_congr de₁ de₂ names hag hcl fuel l
        (fun x hx ↦ hp x (List.mem_append_left _ hx)) c,
      evalF_defEnv_congr de₁ de₂ names hag hcl fuel r
        (fun x hx ↦ hp x (List.mem_append_right _ hx)) c]
  | not p ih | allAmp a p ih =>
    simp only [SProp'.holds, ih hp]
  | and l r ihl ihr | or l r ihl ihr | imp l r ihl ihr | iff l r ihl ihr =>
    simp only [SProp'.holds,
      ihl (fun x hx ↦ hp x (List.mem_append_left _ hx)),
      ihr (fun x hx ↦ hp x (List.mem_append_right _ hx))]
  | allLt v b p ih | exLt v b p ih =>
    simp only [SProp'.holds,
      evalF_defEnv_congr de₁ de₂ names hag hcl fuel b
        (fun x hx ↦ hp x (List.mem_append_left _ hx)) c,
      ih (fun x hx ↦ hp x (List.mem_append_right _ hx))]

theorem assertionHolds_defEnv_congr (de₁ de₂ : DefEnv) (names : List String)
    (hag : DefAgreeOn de₁ de₂ names) (hcl : DefClosedOn de₁ names)
    (fuel dim : Nat) (a : Option Assertion)
    (ha : ∀ p ∈ a.toList, ∀ x ∈ Assertion.appsOf p, x ∈ names)
    (c : Ctx) (ρ : DensityMat dim) :
    AssertionHolds de₁ fuel c dim a ρ ↔ AssertionHolds de₂ fuel c dim a ρ := by
  cases a with
  | none => rfl
  | some p =>
    have hp := ha p (by simp)
    unfold AssertionHolds postHolds
    dsimp only
    cases hw : Assertion.asWriter p with
    | none => exact satisfiesKetStab_defEnv_congr de₁ de₂ names hag hcl fuel dim p.ket hp c ρ
    | some w =>
      have he : p.ket = .w w := asWriter_spec hw
      exact satisfiesWriter_defEnv_congr de₁ de₂ names hag hcl fuel dim w
        (by simpa only [Assertion.appsOf, he, Ket.appsOf] using! hp) c ρ

/-- Universal contracts transport only when their guards also agree at every binder context.
This does not promote a prepared-input proof to a universal contract. -/
theorem block_defEnv_fields_congr (b₁ b₂ : SpecBlock) (de₁ de₂ : DefEnv)
    (names : List String) (hag : DefAgreeOn de₁ de₂ names) (hcl : DefClosedOn de₁ names)
    (fuel dim : Nat) (c : Ctx) (C : BaseCom dim)
    (hb : b₁.binders = b₂.binders) (ha : b₁.assumes = b₂.assumes)
    (he : b₁.ensures = b₂.ensures)
    (happs : ∀ x ∈ SpecBlock.appsOf b₁, x ∈ names)
    (hr : ∀ cc, SProp'.holds de₁ fuel cc b₁.requires ↔
      SProp'.holds de₂ fuel cc b₂.requires) :
    Block b₁ de₁ fuel c dim C ↔ Block b₂ de₂ fuel c dim C := by
  have hbapps : ∀ x ∈ bindersAppsOf b₁.binders, x ∈ names := by
    intro x hx
    exact happs x (by simp only [SpecBlock.appsOf, List.mem_append]; exact Or.inl hx)
  have hA : ∀ p ∈ b₁.assumes.toList, ∀ x ∈ Assertion.appsOf p, x ∈ names := by
    intro p hp x hx
    have hp' : b₁.assumes = some p := by simpa using! hp
    apply happs x
    simp only [SpecBlock.appsOf, List.mem_append]
    exact Or.inr (Or.inl (by simpa only [hp', Option.map_some, Option.getD_some] using! hx))
  have hE : ∀ p ∈ b₁.ensures.toList, ∀ x ∈ Assertion.appsOf p, x ∈ names := by
    intro p hp x hx
    have hp' : b₁.ensures = some p := by simpa using! hp
    apply happs x
    simp only [SpecBlock.appsOf, List.mem_append]
    exact Or.inr (Or.inr (by simpa only [hp', Option.map_some, Option.getD_some] using! hx))
  unfold Block
  rw [← hb]
  apply underBinders_defEnv_congr de₁ de₂ names hag hcl fuel _ hbapps
  intro cc
  apply imp_congr (hr cc)
  unfold BlockAt Triple
  apply forall_congr'
  intro ρ
  rw [← ha, ← he]
  exact imp_congr
    (assertionHolds_defEnv_congr de₁ de₂ names hag hcl fuel dim _ hA cc ρ)
    (assertionHolds_defEnv_congr de₁ de₂ names hag hcl fuel dim _ hE cc _)

#verify_clean block_defEnv_fields_congr

end FormalRV.QParamSpec.Hoare
