import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringContext

/-!
# Matching of the local symbolic rotation constructor

This module gives source-derived metadata and matching for the local symbolic rotation constructor
(`rotation_shape`, `rotation_band_translation`, `rotation_match`). Workspace bands are translated by the
current compiler context; sign, exponent, service cost and the complete addressed axis remain independently
checked.
-/

namespace FormalRV.Compile.LocalLowering

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (PpmRotSpec)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

theorem rotation_shape
    (accepted : rotation cfg state negative source exponent magic ancLo ancHi bitLo bitHi =
      .ok op) :
    ∃ target e m al ah bl bh,
      factors cfg state source = .ok target ∧ SourceIndex.lower exponent = some e ∧
      SourceIndex.lower magic = some m ∧ SourceIndex.lower ancLo = some al ∧
      SourceIndex.lower ancHi = some ah ∧ SourceIndex.lower bitLo = some bl ∧
      SourceIndex.lower bitHi = some bh ∧
      op = .rotation ⟨negative, true, target, e, m, ⟨al, ah⟩, ⟨bl, bh⟩, .lit cfg.code.d⟩ := by
  cases ht : factors cfg state source with
  | error error => simp [rotation, ht, Except.bind, Bind.bind] at accepted
  | ok target =>
    cases he : SourceIndex.lower exponent with
    | none => simp [rotation, ht, he, Except.bind, Bind.bind] at accepted
    | some e =>
      cases hm : SourceIndex.lower magic with
      | none => simp [rotation, ht, he, hm, Except.bind, Bind.bind] at accepted
      | some m =>
        cases hal : SourceIndex.lower ancLo with
        | none => simp [rotation, ht, he, hm, hal, Except.bind, Bind.bind] at accepted
        | some al =>
          cases hah : SourceIndex.lower ancHi with
          | none => simp [rotation, ht, he, hm, hal, hah, Except.bind, Bind.bind] at accepted
          | some ah =>
            cases hbl : SourceIndex.lower bitLo with
            | none => simp [rotation, ht, he, hm, hal, hah, hbl, Except.bind, Bind.bind] at accepted
            | some bl =>
              cases hbh : SourceIndex.lower bitHi with
              | none =>
                simp [rotation, ht, he, hm, hal, hah, hbl, hbh, Except.bind, Bind.bind] at accepted
              | some bh =>
                exact ⟨target, e, m, al, ah, bl, bh, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
                  simpa [rotation, ht, he, hm, hal, hah, hbl, hbh, Except.bind, Bind.bind,
                    Except.pure, Pure.pure] using! accepted.symm⟩

theorem rotation_band_translation (env : Environment) (base : IdxExpr)
    (band : FormalRV.QParamQEC.Syntax.Band) (ordered : env.eval band.lo ≤ env.eval band.hi) :
    (rotationBand base band).at env =
      (env.eval base + env.eval band.lo, env.eval base + env.eval band.hi) := by
  change (env.eval base + env.eval band.lo,
    env.eval base + env.eval band.lo + (env.eval band.hi - env.eval band.lo)) = _
  congr 1
  omega

theorem rotation_match (valid : Invariant cfg env ctx state cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : rotation cfg state negative source exponent magic ancLo ancHi bitLo bitHi =
      .ok op) (conditions : LocalConditions cfg env decls op) :
    DynamicPreparationMatch.Matched cfg.code decls
      (.leaf ctx (.ppmRot negative source exponent magic ancLo ancHi bitLo bitHi))
      (action cfg env state op) cursor (update cfg env state op cursor) := by
  obtain ⟨target, e, m, al, ah, bl, bh, ht, he, hm, hal, hah, hbl, hbh, rfl⟩ :=
    rotation_shape accepted
  apply PreparationMatch.Atom.ordinary
  apply ExecutionMatch.Atom.rotation
  · exact valid.factors positive source target ht
  · change ExecutionMatch.RotationValid cfg.code ctx negative exponent magic ancLo ancHi bitLo
      bitHi (rotationAction env (rotationSpec cfg state _))
    obtain ⟨ancOrdered, bitOrdered, nonempty, commuting⟩ := conditions
    refine ⟨rfl, (valid.index exponent e he).symm, (valid.index magic m hm).symm,
      ?_, ?_, rfl, rounds, ?_, ?_, nonempty, commuting⟩
    · rw [valid.index ancLo al hal, valid.index ancHi ah hah]
      exact ⟨ancOrdered, Nat.le_add_left _ _, rfl⟩
    · rw [valid.index bitLo bl hbl, valid.index bitHi bh hbh]
      exact ⟨bitOrdered, Nat.le_add_left _ _, rfl⟩
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _

#verify_clean rotation_shape
#verify_clean rotation_band_translation
#verify_clean rotation_match

end FormalRV.Compile.LocalLowering
