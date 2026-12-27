import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringContext
import FormalRV.Compile.Lowering.Walk.Local.LocalRotationMatch

/-!
# Soundness of local leaf lowering

Accepted local lowering constructs source composition and the final compiler invariant. This module proves the
leaf matching theorems `prepare_match`, `measP_match`, `meas_match` and `leaf_match`, with the protocol facts
`protocol_checked`, `framed_checked` and `pair_fresh`, and builds `leaf_derivation`. Only code and operand
conditions and the entry invariant are assumptions; the write histories, intermediate cursors, output
instructions and final invariant are derived by the source walk.
-/

namespace FormalRV.Compile.LocalLowering

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (LTarget Band)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)

def sourceAtom (ctx : Instrument.Context) : QParamPPMAST → SourceExecution.Action
  | .cond site inside => .guard ctx site (.leaf ctx inside)
  | program => .leaf ctx program

theorem measurement_shape (accepted : measurement cfg state source destination = .ok op) :
    ∃ target index, factors cfg state source = .ok target ∧
      SourceIndex.lower destination.idx = some index ∧
      op = .measure target destination.reg index := by
  cases hf : factors cfg state source with
  | error error => simp [measurement, Except.bind, Bind.bind, hf] at accepted
  | ok target =>
      cases hi : SourceIndex.lower destination.idx with
      | none => simp [measurement, Except.bind, Bind.bind, hf, hi] at accepted
      | some index =>
          exact ⟨target, index, rfl, rfl, by
            simpa [measurement, Except.bind, Bind.bind, Except.pure, Pure.pure, hf, hi]
              using! accepted.symm⟩

theorem protocol_checked (valid : Invariant cfg env ctx state cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : LocalConditions cfg env decls (.measure target reg index)) :
    (protocol cfg state target).check cfg.code decls env = true :=
  SurgeryComposition.checked cfg.code target (typeName target)
    (cfg.dataFamily ++ "Merged" ++ toString state.serial) state.physical state.syndrome state.record
    env decls positive rounds conditions.1 conditions.2.1 conditions.2.2.1 conditions.2.2.2
    valid.physicalFloor valid.recordFloor valid.syndromeFloor

theorem framed_checked (valid : Invariant cfg env ctx state cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : LocalConditions cfg env decls (.measure target reg index)) :
    (({} : ValidationTraversal.CallFrame).protocol cfg.ancillaFamily
      (protocol cfg state target)).check cfg.code decls env = true := by
  apply (TranslationValidation.Protocol.check_iff _ _ _ _).mpr
  apply ZeroFrame.valid env cfg.ancillaFamily _ cfg.code decls (valid.names state.serial)
  exact (TranslationValidation.Protocol.check_iff _ _ _ _).mp
    (protocol_checked valid positive rounds conditions)

theorem framed_final_pair (env : Environment) (family : String)
    (p : TranslationValidation.Protocol) :
    ExecutionMatch.finalPair env (({} : ValidationTraversal.CallFrame).protocol family p) =
      ExecutionMatch.finalPair env p := by
  simp only [ExecutionMatch.finalPair, ValidationTraversal.CallFrame.protocol, ZeroFrame.band]

theorem pair_fresh (valid : Invariant cfg env ctx state cursor) (rounds : 0 < cfg.code.d)
    (target : LTarget) : ExecutionMatch.finalPair env
      (({} : ValidationTraversal.CallFrame).protocol cfg.ancillaFamily
        (protocol cfg state target)) ∉ cursor.records.used := by
  rw [framed_final_pair]
  exact SurgeryEmission.fresh_pair cfg.code target (typeName target)
    (cfg.dataFamily ++ "Merged" ++ toString state.serial) state.physical state.syndrome state.record
    (SurgeryComposition.width cfg.code target) env cursor.records rounds valid.recordCeiling

theorem prepare_match (valid : Invariant cfg env ctx state cursor) (positive : 0 < cfg.code.k)
    (species : MagicSpecies) (source : FormalRV.Shor.Program.GateLang.GExpr) (index : IdxExpr)
    (accepted : SourceIndex.lower source = some index) :
    DynamicPreparationMatch.Matched cfg.code decls (.leaf ctx (.prepMagic species source))
      (action cfg env state (.prepare species index)) cursor
      (update cfg env state (.prepare species index) cursor) := by
  have indexed := valid.index source index accepted
  have emitted : action cfg env state (.prepare species index) =
      .preparation species cursor.family (cursor.band species) := by
    change TargetExecution.Action.preparation species cfg.ancillaFamily
      (env.eval state.bindings.next,
        env.eval state.bindings.next + PreparationExecution.arity species) = _
    rw [valid.bindings.reserved, valid.family]
    rfl
  rw [emitted]
  simpa only [update, indexed] using!
    GuardedPreparationCursor.true_matches cursor cfg.code decls ctx species source positive

theorem measP_match (valid : Invariant cfg env ctx state cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (source : List PFactorS) (destination : CSite)
    (lowered : factors cfg state source = .ok target)
    (indexed : SourceIndex.lower destination.idx = some index)
    (conditions : LocalConditions cfg env decls (.measure target destination.reg index)) :
    DynamicPreparationMatch.Matched cfg.code decls (.leaf ctx (.measP source destination))
      (action cfg env state (.measure target destination.reg index)) cursor
      (update cfg env state (.measure target destination.reg index) cursor) := by
  have matched := PreparationMatch.Atom.ordinary (before := cursor.matching)
    (ExecutionMatch.Atom.measP (destination := destination)
      (framed_checked valid positive rounds conditions)
      (by simpa only [ValidationTraversal.CallFrame.protocol, ZeroFrame.target] using!
        valid.factors positive source target lowered) (pair_fresh valid rounds target))
  change DynamicPreparationMatch.Matched cfg.code decls (.leaf ctx (.measP source destination))
    (.measurement env (({} : ValidationTraversal.CallFrame).protocol cfg.ancillaFamily
      (protocol cfg state target))) cursor
    (cursor.write true destination.reg (ctx.index destination.idx)
      (ExecutionMatch.finalPair env (({} : ValidationTraversal.CallFrame).protocol cfg.ancillaFamily
        (protocol cfg state target)))) at matched
  simpa only [action, update, valid.index destination.idx index indexed, framed_final_pair,
    final_pair] using! matched

theorem meas_match (valid : Invariant cfg env ctx state cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (qubit destination : FormalRV.Shor.Program.GateLang.GExpr)
    (lowered : factors cfg state (ExecutionMatch.ordinaryFactors qubit) = .ok target)
    (indexed : SourceIndex.lower destination = some index)
    (conditions : LocalConditions cfg env decls (.measure target .c index)) :
    DynamicPreparationMatch.Matched cfg.code decls (.leaf ctx (.meas qubit destination))
      (action cfg env state (.measure target .c index)) cursor
      (update cfg env state (.measure target .c index) cursor) := by
  have matched := PreparationMatch.Atom.ordinary (before := cursor.matching)
    (ExecutionMatch.Atom.meas (destination := destination)
      (framed_checked valid positive rounds conditions)
      (by simpa only [ValidationTraversal.CallFrame.protocol, ZeroFrame.target] using!
        valid.factors positive _ target lowered) (pair_fresh valid rounds target))
  change DynamicPreparationMatch.Matched cfg.code decls (.leaf ctx (.meas qubit destination))
    (.measurement env (({} : ValidationTraversal.CallFrame).protocol cfg.ancillaFamily
      (protocol cfg state target))) cursor
    (cursor.write true .c (ctx.index destination)
      (ExecutionMatch.finalPair env (({} : ValidationTraversal.CallFrame).protocol cfg.ancillaFamily
        (protocol cfg state target)))) at matched
  simpa only [action, update, valid.index destination index indexed, framed_final_pair,
    final_pair] using! matched

theorem leaf_match (valid : Invariant cfg env ctx state cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : leaf cfg state program = .ok op) (conditions : LocalConditions cfg env decls op) :
    DynamicPreparationMatch.Matched cfg.code decls (sourceAtom ctx program)
      (action cfg env state op) cursor (update cfg env state op cursor) := by
  cases program with
  | prepMagic species source =>
      cases hi : SourceIndex.lower source with
      | none => simp [leaf, hi] at accepted
      | some index =>
          have eq : Op.prepare species index = op := by
            simpa [leaf, Except.pure, Pure.pure, hi] using! accepted
          subst op
          exact prepare_match valid positive species source index hi
  | measP source destination =>
      obtain ⟨target, index, lowered, indexed, rfl⟩ := measurement_shape accepted
      exact measP_match valid positive rounds source destination lowered indexed conditions
  | meas qubit destination =>
      obtain ⟨target, index, lowered, indexed, rfl⟩ := measurement_shape accepted
      exact meas_match valid positive rounds qubit destination lowered indexed conditions
  | frameP source =>
      cases hf : factors cfg state source with
      | error error => simp [leaf, Except.bind, Bind.bind, hf] at accepted
      | ok target =>
          have eq : Op.frame target = op := by
            simpa [leaf, Except.bind, Bind.bind, Except.pure, Pure.pure, hf] using! accepted
          subst op
          exact PreparationMatch.Atom.ordinary (.frame (valid.factors positive source target hf))
  | ppmRot negative source exponent magic ancLo ancHi bitLo bitHi =>
      exact rotation_match valid positive rounds accepted conditions
  | cond destination inside =>
      cases inside <;> try { simp [leaf] at accepted }
      case frameP source =>
        cases hi : SourceIndex.lower destination.idx with
        | none => simp [leaf, hi] at accepted
        | some index =>
            cases hr : SymbolicRecordLookup.resolve destination.reg index
                state.bindings.records with
            | error error => simp [leaf, Except.bind, Bind.bind, hi, hr] at accepted
            | ok band =>
                cases band with
                | none => simp [leaf, Except.bind, Bind.bind, hi, hr] at accepted
                | some band =>
                    cases hf : factors cfg state source with
                    | error error => simp [leaf, Except.bind, Bind.bind, hi, hr, hf] at accepted
                    | ok target =>
                        have eq : Op.conditional band target = op := by
                          simpa [leaf, Except.bind, Bind.bind, Except.pure, Pure.pure, hi, hr, hf]
                            using! accepted
                        subst op
                        apply PreparationMatch.Atom.ordinary
                        apply ExecutionMatch.Atom.conditional
                        · change cursor.records.lookup destination.reg
                            (ctx.index destination.idx) = _
                          rw [valid.index destination.idx index hi]
                          exact valid.selector destination.reg index band hr
                        · exact valid.factors positive source target hf
  | nop | app _ _ | gate _ | rot _ | frameC _ | call _ _ _ | embed _ _ | ite _ _ _
  | forRange _ _ _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ | parityC _ _ _ _ _
  | prepAutoCcz _ | condNot _ _ =>
      simp [leaf] at accepted

def leaf_derivation (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (state : State) (program : QParamPPMAST) (op : Op)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : leaf cfg state program = .ok op) (conditions : LocalConditions cfg env decls op)
    (before : List Cursor) (valid : ∀ c ∈ before, Invariant cfg env ctx state c) :
    SourceComposition.Derivation cfg.code decls gadgets fuel ctx program before
      [.atom (action cfg env state op)] (before.map (update cfg env state op)) := by
  have paired : List.Forall₂
      (DynamicPreparationMatch.Matched cfg.code decls (sourceAtom ctx program)
        (action cfg env state op)) before (before.map (update cfg env state op)) := by
    induction before with
    | nil => exact .nil
    | cons cursor rest ih =>
        exact .cons (leaf_match (valid cursor (by simp)) positive rounds accepted conditions)
          (ih (fun c hc ↦ valid c (by simp [hc])))
  cases program <;> try { exact .leaf (by trivial) paired } <;>
    try { simp [leaf] at accepted }
  case cond site inside =>
    cases inside <;> try { simp [leaf] at accepted }
    exact .conditionalFrame paired

#verify_clean measurement_shape
#verify_clean protocol_checked
#verify_clean framed_checked
#verify_clean framed_final_pair
#verify_clean pair_fresh
#verify_clean prepare_match
#verify_clean measP_match
#verify_clean meas_match
#verify_clean leaf_match
#verify_clean leaf_derivation

end FormalRV.Compile.LocalLowering
