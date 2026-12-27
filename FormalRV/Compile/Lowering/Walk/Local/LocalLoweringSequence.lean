import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringSound

/-!
# Source derivation of local sequence lowering

Successful local lowering constructs a source derivation and its final invariant, returned as a `Receipt` by
`single_correct` and `lower_correct`. The induction threads the actual generated state through arbitrary
sequence nesting. It requires the entry invariant and local code and operand conditions, but no supplied
histories or intermediate cursors.
-/

namespace FormalRV.Compile.LocalLowering

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)

structure Receipt (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (program : QParamPPMAST) (before : List Cursor) (result : Result) where
  after : List Cursor
  derivation : SourceComposition.Derivation cfg.code decls gadgets fuel ctx program before
    (result.actions cfg env) after
  invariant : ∀ c ∈ after, Invariant cfg env ctx result.after c

def single_correct (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (program : QParamPPMAST) (before : List Cursor) (result : Result)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : (do
      let op ← leaf cfg state program
      pure (Result.mk (next cfg state op) [⟨state, op⟩])) = .ok result)
    (conditions : result.Conditions cfg env decls)
    (valid : ∀ c ∈ before, Invariant cfg env ctx state c) :
    Receipt cfg env ctx decls gadgets fuel program before result := by
  cases ho : leaf cfg state program with
  | error error => simp [ho, Except.bind, Bind.bind] at accepted
  | ok op =>
      have eq : result = ⟨next cfg state op, [⟨state, op⟩]⟩ := by
        simpa [ho, Except.bind, Bind.bind, Except.pure, Pure.pure] using! accepted.symm
      subst result
      refine ⟨before.map (update cfg env state op),
        leaf_derivation cfg env ctx gadgets fuel state program op positive rounds ho
          (conditions ⟨state, op⟩ (by simp)) before valid, ?_⟩
      intro c hc
      obtain ⟨original, member, rfl⟩ := List.mem_map.mp hc
      exact (valid original member).next op

/-- The entry invariant and local code conditions suffice for every successful reference walk. -/
noncomputable def lower_correct (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (program : QParamPPMAST) (before : List Cursor) (result : Result)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : lower cfg state program = .ok result)
    (conditions : result.Conditions cfg env decls)
    (valid : ∀ c ∈ before, Invariant cfg env ctx state c) :
    Receipt cfg env ctx decls gadgets fuel program before result := by
  induction program generalizing state before result
  case nop =>
    have eq : result = ⟨state, []⟩ := Except.ok.inj accepted.symm
    subst result
    exact ⟨before, .nop, valid⟩
  case app first second firstIH secondIH =>
    cases hl : lower cfg state first with
    | error error => simp [lower, hl, Except.bind, Bind.bind] at accepted
    | ok left =>
        cases hr : lower cfg left.after second with
        | error error => simp [lower, hl, hr, Except.bind, Bind.bind] at accepted
        | ok right =>
            have eq : result = ⟨right.after, left.items ++ right.items⟩ := by
              simpa [lower, hl, hr, Except.bind, Bind.bind, Except.pure, Pure.pure]
                using! accepted.symm
            subst result
            have leftConditions : left.Conditions cfg env decls := by
              intro item member
              exact conditions item (List.mem_append_left _ member)
            have rightConditions : right.Conditions cfg env decls := by
              intro item member
              exact conditions item (List.mem_append_right _ member)
            let leftReceipt := firstIH state before left hl leftConditions valid
            let rightReceipt := secondIH left.after leftReceipt.after right hr rightConditions
              leftReceipt.invariant
            refine ⟨rightReceipt.after, ?_, rightReceipt.invariant⟩
            simpa only [Result.actions, List.map_append] using!
              SourceComposition.Derivation.seq leftReceipt.derivation rightReceipt.derivation
  all_goals
    exact single_correct cfg env ctx decls gadgets fuel state _ before result positive rounds
      (by simpa only [lower] using! accepted) conditions valid

#verify_clean single_correct
#verify_clean lower_correct

end FormalRV.Compile.LocalLowering
