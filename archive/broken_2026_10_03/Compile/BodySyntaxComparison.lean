import FormalRV.Compile.FlatBodyComparison
import FormalRV.Compile.SelectorSyntaxComparison
import FormalRV.Compile.CallRangeFraming
import FormalRV.Compile.NestedReplayEquivalence

/-! Structural comparison of parametric bodies with retained loops and runtime guards.
The matcher compares symbolic bounds and selectors before constructing both decodings for
every environment. Loop trips never contribute to the syntax budget. -/
namespace FormalRV.Compile.BodySyntaxComparison

open FormalRV.QParamQEC.Syntax
open GuardedTargetExecution (Action)
open DynamicPreparationMatch (spine)
open FramedOperandNormalization (index index_eval)

inductive Compared : List Prog → List Prog → Type where
  | flat (body : FlatBodyComparison.Compared left right) : Compared left right
  | append (body : FlatBodyComparison.Compared a b) (tail : Compared left right) :
      Compared (a ++ left) (b ++ right)
  | guard (selected : SelectorSyntaxComparison.Certificate a b)
      (body : Compared p.spine q.spine) (tail : Compared left right) :
      Compared (.guard a p :: left) (.guard b q :: right)
  | range (binder : String) (lower : index lo = index otherLo)
      (upper : index hi = index otherHi)
      (body : Compared p.spine q.spine) (tail : Compared left right) :
      Compared (.forRange binder lo hi p :: left) (.forRange binder otherLo otherHi q :: right)

def chunk : List Prog → Nat
  | .stmt (.alloc .phys _) :: _ => 8
  | .stmt (.alloc .logical _) :: _ => 2
  | _ => 1

def nodes : Prog → Nat
  | .skip => 1
  | .seq a b => nodes a + nodes b + 1
  | .guard _ body | .forRange _ _ _ body => nodes body + 1
  | .stmt _ | .call _ _ => 1

def budget (left right : List Prog) : Nat :=
  (left.map nodes).sum + (right.map nodes).sum + 1

def generate : (fuel : Nat) → (left right : List Prog) → Option (Compared left right)
  | 0, _, _ => none
  | fuel + 1, left, right => do
      match FlatBodyComparison.generate (fuel + 1) left right with
      | some body => return .flat body
      | none =>
          match left, right with
          | .guard a p :: rest, .guard b q :: other =>
              let selected ← SelectorSyntaxComparison.generate a b
              let body ← generate fuel p.spine q.spine
              let tail ← generate fuel rest other
              return .guard selected body tail
          | .forRange binder lo hi p :: rest, .forRange name otherLo otherHi q :: other =>
              if names : binder = name then
                if lower : index lo = index otherLo then
                  if upper : index hi = index otherHi then
                    let body ← generate fuel p.spine q.spine
                    let tail ← generate fuel rest other
                    return (by subst name; exact .range binder lower upper body tail)
                  else none
                else none
              else none
          | .stmt sa :: rest, .stmt sb :: other =>
              let left := .stmt sa :: rest
              let right := .stmt sb :: other
              let a := chunk left
              let b := chunk right
              let body ← FlatBodyComparison.generate 10 (left.take a) (right.take b)
              let tail ← generate fuel (left.drop a) (right.drop b)
              return (by
                simpa only [List.take_append_drop] using Compared.append body tail)
          | _, _ => none

def Compared.budget : Compared left right → Nat
  | .flat body => body.budget
  | .append body tail => body.budget + tail.budget
  | .guard _ body tail | .range _ _ _ body tail => body.budget + tail.budget + 1

structure Certificate (d : Compared left right) (code : CodeBlock)
    (decls : List (String × String × Nat)) (gadgets : List Gadget) (fuel : Nat)
    (ctx : TargetExecution.Context) where
  first : Action
  second : Action
  firstDecoding : TargetComposition.Derivation gadgets d.budget fuel ctx left first
  secondDecoding : TargetComposition.Derivation gadgets d.budget fuel ctx right second
  compatible : List.Forall₂ (TargetReplayTransport.Relates code decls) (spine first) (spine second)

theorem bound_equal (same : index a = index b) (env : TranslationValidation.Environment) :
    env.eval a = env.eval b :=
  (index_eval env a).symm.trans ((congrArg env.eval same).trans (index_eval env b))

noncomputable def Compared.construct (d : Compared left right) (code : CodeBlock)
    (decls : List (String × String × Nat)) (gadgets : List Gadget) (fuel : Nat)
    (ctx : TargetExecution.Context) : Certificate d code decls gadgets fuel ctx := by
  induction d generalizing ctx with
  | flat body =>
      let c := body.construct code decls gadgets fuel ctx
      exact ⟨c.first, c.second, c.firstDecoding, c.secondDecoding, c.compatible⟩
  | append body tail ih =>
      let a := body.construct code decls gadgets fuel ctx
      let b := ih ctx
      refine ⟨TargetContinuation.attach a.first b.first,
        TargetContinuation.attach a.second b.second,
        TargetContinuation.append a.firstDecoding b.firstDecoding,
        TargetContinuation.append a.secondDecoding b.secondDecoding, ?_⟩
      simpa only [TargetContinuation.spine_attach] using List.rel_append a.compatible b.compatible
  | guard selected body tail ib it =>
      let a := ib ctx
      let b := it ctx
      let pairs := selected.bands.map
        (fun band ↦ (ValidationTraversal.offsetBand ctx.frame.record band).at ctx.environment)
      refine ⟨.seq (.guard pairs a.first) b.first, .seq (.guard pairs a.second) b.second,
        .guard (SelectorSyntaxComparison.decoded ctx selected.first)
          (TargetContinuation.budget a.firstDecoding tail.budget) ?_,
        .guard (SelectorSyntaxComparison.decoded ctx selected.second)
          (TargetContinuation.budget a.secondDecoding tail.budget) ?_,
        .cons (.guard a.compatible (ScopedControlFraming.ceiling a.compatible)) b.compatible⟩
      · simpa only [Nat.add_comm] using TargetContinuation.budget b.firstDecoding body.budget
      · simpa only [Nat.add_comm] using TargetContinuation.budget b.secondDecoding body.budget
  | @range lo otherLo hi otherHi left right p q binder lower upper body tail ib it =>
      let iteration := fun i ↦ { ctx with environment := { ctx.environment with
        vars := (binder, ctx.environment.eval lo + i) :: ctx.environment.vars } }
      let a := fun i ↦ ib (iteration i)
      let b := it ctx
      have lows := bound_equal lower ctx.environment
      have highs := bound_equal upper ctx.environment
      refine ⟨.seq (GuardedTargetExecution.sequence
        ((List.range (ctx.environment.eval hi - ctx.environment.eval lo)).map
          (fun i ↦ (a i).first))) b.first,
        .seq (GuardedTargetExecution.sequence
        ((List.range (ctx.environment.eval hi - ctx.environment.eval lo)).map
          (fun i ↦ (a i).second))) b.second, ?_, ?_, ?_⟩
      · exact .range _ (fun i _ ↦ TargetContinuation.budget (a i).firstDecoding tail.budget)
          (by simpa only [Nat.add_comm] using
            TargetContinuation.budget b.firstDecoding body.budget)
      · rw [lows, highs]
        apply TargetComposition.Derivation.range
        · intro i bound
          have decoded := TargetContinuation.budget (a i).secondDecoding tail.budget
          simpa only [a, iteration, lows] using decoded
        · simpa only [Nat.add_comm] using
            TargetContinuation.budget b.secondDecoding body.budget
      · exact List.rel_append (CallRangeFraming.sequence_related _
          (fun i _ ↦ (a i).compatible)) b.compatible

#verify_clean generate
#verify_clean bound_equal
#verify_clean Compared.construct

end FormalRV.Compile.BodySyntaxComparison
