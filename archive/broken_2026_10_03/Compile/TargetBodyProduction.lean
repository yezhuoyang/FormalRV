import FormalRV.Compile.FlatBodyComparison
import FormalRV.Compile.SelectorSyntaxComparison
import FormalRV.Compile.ResourcePitch

/-! Construct independent target decoding with sufficient syntax budgets. Loop budgets are
finite maxima over their actual trips; no prior successful expansion is assumed. -/
namespace FormalRV.Compile.TargetBodyProduction

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open GuardedTargetExecution (Action)
open TargetComposition (Derivation)

structure Result (gadgets : List Gadget) (fuel : Nat) (ctx : TargetExecution.Context)
    (input : List Prog) where
  budget : Nat
  tree : Action
  decoded : Derivation gadgets budget fuel ctx input tree

noncomputable def Result.at (r : Result gadgets fuel ctx input) (budget : Nat)
    (enough : r.budget ≤ budget) : Derivation gadgets budget fuel ctx input r.tree := by
  simpa only [Nat.add_sub_of_le enough] using
    TargetContinuation.budget r.decoded (budget - r.budget)

def nil : Result gadgets fuel ctx [] := ⟨1, .skip, .nil⟩

def protocol (p : TranslationValidation.Protocol) (tail : Result gadgets fuel ctx rest) :
    Result gadgets fuel ctx (p.instructions ++ rest) :=
  ⟨_, _, .protocol p tail.decoded⟩

def primitive (d : PrimitiveSyntaxComparison.Data) (tail : Result gadgets fuel ctx rest) :
    Result gadgets fuel ctx (.stmt d.statement :: rest) :=
  ⟨_, _, .primitive d.kind (d.decoded ctx) tail.decoded⟩

def preparation (species : FormalRV.QParamPPM.MagicSpecies) (band : Band)
    (tail : Result gadgets fuel ctx rest) : Result gadgets fuel ctx
      (.stmt (.alloc .logical band) :: .stmt (LocalLowering.delivery species band) :: rest) := by
  have decoded : GuardedTargetExecution.atomic ctx
      [.stmt (.alloc .logical band), .stmt (LocalLowering.delivery species band)] =
      .ok (.atom (.preparation species ctx.logicalFamily
        ((ValidationTraversal.offsetBand ctx.frame.logical band).at ctx.environment))) := by
    exact FlatBodyComparison.delivery ctx species band
  exact ⟨_, _, .preparation decoded tail.decoded⟩

noncomputable def append (a : Result gadgets fuel ctx first) (b : Result gadgets fuel ctx second) :
    Result gadgets fuel ctx (first ++ second) :=
  ⟨_, _, TargetContinuation.append a.decoded b.decoded⟩

noncomputable def guard (selectors : SelectorSyntaxComparison.Certificate ss ss)
    (body : Result gadgets fuel ctx p.spine) (tail : Result gadgets fuel ctx rest) :
    Result gadgets fuel ctx (.guard ss p :: rest) :=
  ⟨body.budget + tail.budget + 1, _, .guard (SelectorSyntaxComparison.decoded ctx selectors.first)
    (body.at _ (Nat.le_add_right _ _)) (tail.at _ (Nat.le_add_left _ _))⟩

def bind (ctx : TargetExecution.Context) (name : String) (value : Nat) : TargetExecution.Context :=
  { ctx with environment := { ctx.environment with vars := (name, value) :: ctx.environment.vars } }

noncomputable def range (ctx : TargetExecution.Context) (name : String) (lo hi : IdxExpr)
    (body : ∀ i < ctx.environment.eval hi - ctx.environment.eval lo,
      Result gadgets fuel (bind ctx name (ctx.environment.eval lo + i)) p.spine)
    (tail : Result gadgets fuel ctx rest) :
    Result gadgets fuel ctx (.forRange name lo hi p :: rest) := by
  let trips := ctx.environment.eval hi - ctx.environment.eval lo
  let budgets := fun i ↦ if h : i < trips then (body i h).budget else 0
  let trees := fun i ↦ if h : i < trips then (body i h).tree else .skip
  let total := ResourcePitch.envelope trips budgets + tail.budget
  refine ⟨total + 1, _, .range trees ?_ (tail.at total (Nat.le_add_left _ _))⟩
  intro i inside
  have insideTrips : i < trips := inside
  have enough : (body i inside).budget ≤ total := by
    have bounded := ResourcePitch.demand_le (demand := budgets) inside
    simp only [budgets, dif_pos insideTrips] at bounded
    exact bounded.trans (Nat.le_add_right _ _)
  simpa only [trees, dif_pos insideTrips, bind] using (body i inside).at total enough

noncomputable def call (resolved : TargetExecution.called gadgets ctx name args =
    .ok (inside, gadget)) (body : Result gadgets fuel inside gadget.gbody.spine) :
    Result gadgets (fuel + 1) ctx [.call name args] :=
  ⟨body.budget + 2, _, .call resolved (body.at _ (Nat.le_add_right _ _)) .nil⟩

theorem Result.expands (r : Result gadgets fuel ctx input) :
    GuardedTargetExecution.expand gadgets r.budget fuel ctx input = .ok r.tree := r.decoded.expands

#verify_clean Result.at
#verify_clean preparation
#verify_clean range
#verify_clean call
#verify_clean Result.expands

end FormalRV.Compile.TargetBodyProduction
