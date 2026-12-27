import FormalRV.Compile.Lowering.Scoped.ScopedFrameReplay

/-!
# Rotation metadata and placed axis of scoped lowering

This module proves `matched`: symbolic rotation metadata and the full placed axis follow from accepted source
lowering under the local `Conditions`. Both workspace endpoints retain exact translated width under explicit
source-band ordering (`shape`).
-/

namespace FormalRV.Compile.ScopedRotationReplay

open FormalRV.QParamPPM
open LocalLowering (Config Op)
open TranslationValidation (Environment)
open ScopedCursorContext (Invariant update)

theorem shape (accepted : ScopedLeafLowering.rotation cfg ports negative source
    exponent magic ancLo ancHi bitLo bitHi = .ok op) :
    ∃ target e m al ah bl bh, ScopedLeafLowering.factors cfg ports source = .ok target ∧
      SourceIndex.lower exponent = some e ∧ SourceIndex.lower magic = some m ∧
      SourceIndex.lower ancLo = some al ∧ SourceIndex.lower ancHi = some ah ∧
      SourceIndex.lower bitLo = some bl ∧ SourceIndex.lower bitHi = some bh ∧
      op = .rotation ⟨negative, true, target, e, m, ⟨al, ah⟩, ⟨bl, bh⟩, .lit cfg.code.d⟩ := by
  cases ht : ScopedLeafLowering.factors cfg ports source with
  | error message => simp [ScopedLeafLowering.rotation, ht, Except.bind, Bind.bind] at accepted
  | ok target =>
    cases he : SourceIndex.lower exponent with
    | none => simp [ScopedLeafLowering.rotation, ht, he, Except.bind, Bind.bind] at accepted
    | some e =>
      cases hm : SourceIndex.lower magic with
      | none => simp [ScopedLeafLowering.rotation, ht, he, hm, Except.bind, Bind.bind] at accepted
      | some m =>
        cases hal : SourceIndex.lower ancLo with
        | none =>
            simp [ScopedLeafLowering.rotation, ht, he, hm, hal, Except.bind, Bind.bind] at accepted
        | some al =>
          cases hah : SourceIndex.lower ancHi with
          | none =>
            simp [ScopedLeafLowering.rotation, ht, he, hm, hal, hah,
              Except.bind, Bind.bind] at accepted
          | some ah =>
            cases hbl : SourceIndex.lower bitLo with
            | none =>
              simp [ScopedLeafLowering.rotation, ht, he, hm, hal, hah, hbl,
                Except.bind, Bind.bind] at accepted
            | some bl =>
              cases hbh : SourceIndex.lower bitHi with
              | none =>
                simp [ScopedLeafLowering.rotation, ht, he, hm, hal, hah, hbl, hbh,
                  Except.bind, Bind.bind] at accepted
              | some bh =>
                exact ⟨target, e, m, al, ah, bl, bh, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
                  simpa [ScopedLeafLowering.rotation, ht, he, hm, hal, hah, hbl, hbh,
                    Except.bind, Bind.bind, Except.pure, Pure.pure] using! accepted.symm⟩

def Conditions (cfg : Config) (env : Environment) (offset : ProgramRelocation.Offsets)
    (above : Nat) : Op → Prop
  | .rotation spec => LocalLowering.LocalConditions cfg env []
      (.rotation { spec with raxis := LogicalRelocation.target offset.logical above spec.raxis })
  | _ => True

theorem matched (result : ScopedLeafEmission.Result cfg before.position.bindings
    before.position.position (.ppmRot negative source exponent magic ancLo ancHi bitLo bitHi))
    (valid : Invariant cfg offset above env ctx before cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : Conditions cfg env offset above result.op) :
    DynamicPreparationMatch.Matched cfg.code decls
      (.leaf ctx (.ppmRot negative source exponent magic ancLo ancHi bitLo bitHi))
      (ScopedLeafSyntax.action cfg (ScopedResourceWindows.position before)
        offset above env result.op)
      cursor (update result offset above env cursor) := by
  obtain ⟨target, e, m, al, ah, bl, bh, ht, he, hm, hal, hah, hbl, hbh, operation⟩ :=
    shape result.accepted
  simp only [operation, Conditions, LocalLowering.LocalConditions] at conditions
  obtain ⟨ancOrdered, bitOrdered, nonempty, commuting⟩ := conditions
  simp only [operation, update, ScopedLeafSyntax.action]
  apply PreparationMatch.Atom.ordinary
  apply ExecutionMatch.Atom.rotation
  · exact ScopedFrameReplay.factors valid positive source target ht
  · refine ⟨rfl, (valid.scope.index env ctx cursor cfg.base _ exponent e he).symm,
      (valid.scope.index env ctx cursor cfg.base _ magic m hm).symm,
      ?_, ?_, rfl, rounds, ?_, ?_, nonempty, commuting⟩
    · rw [valid.scope.index env ctx cursor cfg.base _ ancLo al hal,
        valid.scope.index env ctx cursor cfg.base _ ancHi ah hah]
      change env.eval al ≤ env.eval ah ∧
        env.eval al ≤ env.eval offset.physical + (env.eval before.position.position.physical +
          env.eval al) ∧ _
      refine ⟨ancOrdered, by omega, ?_⟩
      simp [ScopedLeafSyntax.rotation, LocalLowering.rotationAction, LocalLowering.rotationSpec,
        LocalLowering.rotationBand, ProgramRelocation.band, FormalRV.QParamQEC.Syntax.Band.at,
        Environment.eval, nexpr_eval, Nat.add_assoc]
    · rw [valid.scope.index env ctx cursor cfg.base _ bitLo bl hbl,
        valid.scope.index env ctx cursor cfg.base _ bitHi bh hbh]
      change env.eval bl ≤ env.eval bh ∧
        env.eval bl ≤ env.eval offset.record + (env.eval before.position.position.record +
          env.eval bl) ∧ _
      refine ⟨bitOrdered, by omega, ?_⟩
      simp [ScopedLeafSyntax.rotation, LocalLowering.rotationAction, LocalLowering.rotationSpec,
        LocalLowering.rotationBand, ProgramRelocation.band, FormalRV.QParamQEC.Syntax.Band.at,
        Environment.eval, nexpr_eval, Nat.add_assoc]
    all_goals
      change _ + (_ + _) ≤ _ + (_ + _ + _)
      omega

#verify_clean shape
#verify_clean matched

end FormalRV.Compile.ScopedRotationReplay
