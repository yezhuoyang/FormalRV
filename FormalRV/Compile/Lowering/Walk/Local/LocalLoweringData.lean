import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringSequence

/-!
# Source data bounds of local lowering

This module derives source data bounds for accepted local lowering from the source operands:
`operands` lists them and `DataWithin` bounds them by the data width, with `leaf_data`,
`single_data` and `source_data` for accepted leaves and programs. The target output cannot erase an
out-of-bounds data operand to make this check pass.
-/

namespace FormalRV.Compile.LocalLowering

open FormalRV.QParamPPM

def embeddedFactor (offset : FormalRV.Shor.Program.GateLang.GExpr) (factor : PFactorS) :
    PFactorS :=
  { factor with qubit := if factor.reg = .q then .add offset factor.qubit else factor.qubit }

def operands : QParamPPMAST → List PFactorS
  | .app first second => operands first ++ operands second
  | .cond _ body => operands body
  | .condNot _ body => operands body
  | .embed offset body => (operands body).map (embeddedFactor offset)
  | .meas qubit _ => ExecutionMatch.ordinaryFactors qubit
  | .measP factors _ | .frameP factors | .ppmRot _ factors _ _ _ _ _ _ => factors
  | _ => []

def DataWithin (width : Nat) (ctx : Instrument.Context) (program : QParamPPMAST) : Prop :=
  ∀ f ∈ operands program, f.reg = .q → ∃ i, ctx.site .q f.qubit = .ok i ∧ i < width

theorem DataWithin.embedded (bounded : DataWithin width ctx (.embed offset body)) :
    DataWithin width (ctx.embedded offset) body := by
  intro factor member isData
  have known := bounded (embeddedFactor offset factor)
    (List.mem_map.mpr ⟨factor, member, rfl⟩) isData
  obtain ⟨i, placed, bound⟩ := known
  refine ⟨i, ?_, bound⟩
  cases address : ctx.place (ctx.index offset + ctx.index factor.qubit) <;>
    simp_all [embeddedFactor, Instrument.Context.site, Instrument.Context.embedded,
      Instrument.Context.index, nexpr_eval]

theorem factor_bound (ctx : Instrument.Context) (width : Nat) (f : PFactorS)
    (bounded : f.reg = .q → ∃ i, ctx.site .q f.qubit = .ok i ∧ i < width) :
    DynamicFileScope.dataFactor width ctx f = true := by
  cases reg : f.reg with
  | anc => simp [DynamicFileScope.dataFactor, reg]
  | q =>
      obtain ⟨i, site, bound⟩ := bounded reg
      simp [DynamicFileScope.dataFactor, reg, site, bound]

theorem leaf_data (accepted : leaf cfg state program = .ok op)
    (bounded : DataWithin width ctx program) :
    DynamicFileScope.sourceBounds width (sourceAtom ctx program) = true := by
  cases program with
  | prepMagic species index => rfl
  | meas qubit destination =>
      exact factor_bound ctx width _
        (bounded _ (by simp [operands, ExecutionMatch.ordinaryFactors]))
  | measP factors destination | frameP factors | ppmRot _ factors _ _ _ _ _ _ =>
      exact List.all_eq_true.mpr (fun f hf ↦ factor_bound ctx width f (bounded f hf))
  | cond destination inside =>
      cases inside <;> try { simp [leaf] at accepted }
      case frameP factors =>
        exact List.all_eq_true.mpr (fun f hf ↦ factor_bound ctx width f (bounded f hf))
  | nop | app _ _ | gate _ | rot _ | frameC _ | call _ _ _ | embed _ _ | ite _ _ _
  | forRange _ _ _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ | parityC _ _ _ _ _
  | prepAutoCcz _ | condNot _ _ =>
      simp [leaf] at accepted

theorem leaf_expands (accepted : leaf cfg state program = .ok op) :
    SourceExecution.expand gadgets fuel ctx program = sourceAtom ctx program := by
  rw [SourceComposition.expansion]
  cases program <;> try { rfl } <;> try { simp [leaf] at accepted }
  case cond site inside =>
    cases inside <;> try { rfl } <;> simp [leaf] at accepted

theorem single_data (cfg : Config) (state : State) (program : QParamPPMAST) (result : Result)
    (accepted : (do
      let op ← leaf cfg state program
      pure (Result.mk (next cfg state op) [⟨state, op⟩])) = .ok result)
    (bounded : DataWithin width ctx program) :
    DynamicFileScope.sourceBounds width (SourceExecution.expand gadgets fuel ctx program) =
      true := by
  cases ho : leaf cfg state program with
  | error error => simp [ho, Except.bind, Bind.bind] at accepted
  | ok op => rw [leaf_expands ho]; exact leaf_data ho bounded

theorem source_data (cfg : Config) (state : State) (program : QParamPPMAST) (result : Result)
    (accepted : lower cfg state program = .ok result) (bounded : DataWithin width ctx program) :
    DynamicFileScope.sourceBounds width (SourceExecution.expand gadgets fuel ctx program) =
      true := by
  induction program generalizing state result
  case nop => rw [SourceComposition.expansion]; rfl
  case app first second firstIH secondIH =>
    cases hl : lower cfg state first with
    | error error => simp [lower, hl, Except.bind, Bind.bind] at accepted
    | ok left =>
        cases hr : lower cfg left.after second with
        | error error => simp [lower, hl, hr, Except.bind, Bind.bind] at accepted
        | ok right =>
            have leftBound : DataWithin width ctx first := by
              intro f member
              exact bounded f (List.mem_append_left _ member)
            have rightBound : DataWithin width ctx second := by
              intro f member
              exact bounded f (List.mem_append_right _ member)
            have firstChecked := firstIH state left hl leftBound
            have secondChecked := secondIH left.after right hr rightBound
            simpa only [SourceComposition.expansion] using!
              Bool.and_eq_true_iff.mpr ⟨firstChecked, secondChecked⟩
  all_goals
    exact single_data cfg state _ result (by simpa only [lower] using! accepted) bounded

#verify_clean factor_bound
#verify_clean DataWithin.embedded
#verify_clean leaf_data
#verify_clean leaf_expands
#verify_clean single_data
#verify_clean source_data

end FormalRV.Compile.LocalLowering
