import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalSafety

/-!
# Correctness of hierarchical lowering

Successful recursive lowering constructs source correspondence and every branch invariant. `Lowered.correct`
and `correct` build a `Receipt` for every successful recursive sequence or guard lowering, and `compilation`
packages it. No intermediate history, branch join or target decoding is a theorem input.
-/

namespace FormalRV.Compile.HierarchicalLowering

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Gadget)
open TranslationValidation (Environment)
open LocalLowering (Config State Invariant)
open GuardedPreparationCursor (Cursor)

structure Receipt (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (program : QParamPPMAST) (before : List Cursor) (result : Result) where
  after : List Cursor
  sourceProof : SourceComposition.Derivation cfg.code decls gadgets fuel ctx program before
    (DynamicPreparationMatch.spine (result.output.tree cfg env)) after
  invariant : ∀ c ∈ after, Invariant cfg env ctx result.after c

noncomputable def Lowered.correct (d : Lowered cfg state program result)
    (env : Environment) (ctx : Instrument.Context) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (before : List Cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.summary.Conditions cfg env decls)
    (valid : ∀ c ∈ before, Invariant cfg env ctx state c) :
    Receipt cfg env ctx decls gadgets fuel program before result := by
  induction d generalizing ctx before with
  | @«local» cfg state program result accepted =>
      let receipt := LocalLowering.lower_correct cfg env ctx decls gadgets fuel _ _ before _
        positive rounds accepted conditions valid
      refine ⟨receipt.after, ?_, receipt.invariant⟩
      simpa only [Output.tree, LocalLowering.action_spine] using! receipt.derivation
  | seq left right firstIH secondIH =>
      have leftConditions : _ := fun item member ↦
        conditions item (List.mem_append_left _ member)
      have rightConditions : _ := fun item member ↦
        conditions item (List.mem_append_right _ member)
      let first := firstIH (ctx := ctx) (before := before) positive rounds leftConditions valid
      let second := secondIH (ctx := ctx) (before := first.after) positive rounds
        rightConditions first.invariant
      exact ⟨second.after, TargetContinuation.source_sequence first.sourceProof second.sourceProof,
        second.invariant⟩
  | @guard index band cfg state body result site indexed selected inside insideIH =>
      let receipt := insideIH (ctx := ctx) (before := before) positive rounds conditions valid
      have safe := inside.safety env
      refine ⟨receipt.after ++ before.map (fun c ↦ DynamicPreparationMatch.reserve c
        (GuardedExecutionSimulation.reservations (result.output.tree cfg env))), ?_, ?_⟩
      · change SourceComposition.Derivation _ _ _ _ _ _ _
          [.guard [band.at env] (result.output.tree cfg env)] _
        apply SourceComposition.Derivation.guard receipt.sourceProof
        intro c member
        rw [(valid c member).index site.idx index indexed]
        exact (valid c member).selector site.reg index band selected
      · intro c member
        rcases List.mem_append.mp member with member | member
        · exact (receipt.invariant c member).close_taken safe.growth
        · obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
          simpa only [Output.reservations] using!
            (valid original originalMember).close_skipped safe.growth safe.windows.ordered
  | @embed offset index state body result cfg indexed inside insideIH =>
      let receipt := insideIH (ctx := ctx.embedded offset) (before := before)
        positive rounds conditions (fun c member ↦ (valid c member).embedded indexed)
      refine ⟨receipt.after, ?_, ?_⟩
      · simpa only [Output.tree_embedded] using!
          (SourceComposition.Derivation.embed (ctx := ctx) (off := offset) receipt.sourceProof)
      · intro c member
        obtain ⟨original, entryMember⟩ := receipt.sourceProof.plan.origin member
        exact (receipt.invariant c member).unembedded
          (valid original entryMember).bindings.scope.placement

/-- Uniform construction for every successful recursive sequence/guard lowering. -/
noncomputable def correct (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (state : State) (program : QParamPPMAST) (before : List Cursor) (result : Result)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : lower cfg state program = .ok result)
    (conditions : result.summary.Conditions cfg env decls)
    (valid : ∀ c ∈ before, Invariant cfg env ctx state c) :
    Receipt cfg env ctx decls gadgets fuel program before result :=
  (derive cfg state program result accepted).correct env ctx decls gadgets fuel before
    positive rounds conditions valid

noncomputable def compilation (cfg : Config) (env : Environment) (ctx : Instrument.Context)
    (decls : List (String × String × Nat)) (sourceGadgets : PPMGadgetEnv)
    (targetGadgets : List Gadget) (fuel : Nat) (state : State) (program : QParamPPMAST)
    (before : List Cursor) (result : Result) (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : lower cfg state program = .ok result)
    (conditions : result.summary.Conditions cfg env decls)
    (valid : ∀ c ∈ before, Invariant cfg env ctx state c) :
    Receipt cfg env ctx decls sourceGadgets fuel program before result ×
      TargetComposition.Derivation targetGadgets result.output.budget fuel
        (LocalLowering.targetContext cfg env) (result.output.program cfg).spine
        (result.output.tree cfg env) :=
  ⟨correct cfg env ctx decls sourceGadgets fuel state program before result positive rounds
    accepted conditions valid, result.output.decoding cfg env targetGadgets fuel⟩

#verify_clean Lowered.correct
#verify_clean correct
#verify_clean compilation

end FormalRV.Compile.HierarchicalLowering
