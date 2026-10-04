import FormalRV.Compile.FramedOperandNormalization
import FormalRV.Compile.TargetExecution

/-! Compare explicit decoded record selectors, retaining their order and multiplicity. -/
namespace FormalRV.Compile.SelectorSyntaxComparison

open FormalRV.QParamQEC.Syntax
open ValidationTraversal

def normal : List CSel → Option (List Band)
  | [] => some []
  | .bits .cRec band _ :: rest =>
      (FramedOperandNormalization.band band :: ·) <$> normal rest
  | _ => none

theorem decoded (ctx : TargetExecution.Context) (accepted : normal selectors = some bands) :
    selectors.mapM ctx.selector =
      .ok (bands.map (fun b ↦ (offsetBand ctx.frame.record b).at ctx.environment)) := by
  induction selectors generalizing bands with
  | nil => simp only [normal, Option.some.injEq] at accepted; subst bands; rfl
  | cons s rest ih =>
      cases s with
      | seam => simp [normal] at accepted
      | bits reg band depth =>
          cases reg with
          | cSyn => simp [normal] at accepted
          | cRec =>
              cases h : normal rest with
              | none => simp [normal, h] at accepted
              | some bs =>
                  simp [normal, h] at accepted
                  subst bands
                  simp [List.mapM_cons, TargetExecution.Context.selector, ih h,
                    FramedOperandNormalization.band_at]
                  rfl

structure Certificate (left right : List CSel) where
  bands : List Band
  first : normal left = some bands
  second : normal right = some bands

def generate (left right : List CSel) : Option (Certificate left right) := do
  match a : normal left, b : normal right with
  | some bands, some other =>
      if same : bands = other then some ⟨bands, a, same ▸ b⟩ else none
  | _, _ => none

#verify_clean decoded
#verify_clean generate

end FormalRV.Compile.SelectorSyntaxComparison
