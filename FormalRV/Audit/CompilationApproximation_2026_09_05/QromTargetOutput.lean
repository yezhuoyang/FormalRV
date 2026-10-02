import FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetParameters
import FormalRV.QParamSpecPPM.ScopedContinuationWrites

/-! The exact scoped output context around the two saved recursive calls. Allocation,
record support and later semantic proofs can reuse this one construction. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetOutput

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ClosedScopeSpine QromTargetSpine QromTargetParameters

structure Context (σ : List (String × GExpr)) (base n1 : GExpr) where
  fs : List QParamPPMAST
  ms : List QParamPPMAST
  front_pin : (prefixResult σ base).1 = plug fs .nop
  middle_pin : (middleResult σ n1).1 = plug ms .nop

def Context.fill {σ : List (String × GExpr)} {base n1 : GExpr}
    (ctx : Context σ base n1) (out1 out2 : QParamPPMAST) (n2 : GExpr) : QParamPPMAST :=
  plug ctx.fs (.app out1 (plug ctx.ms (.app out2 (suffixResult σ n2).1)))

theorem node_output (gs : PPMGadgetEnv) (f : Nat) (hf : 256 ≤ f)
    (σ : List (String × GExpr)) (base n1 n2 : GExpr) (out1 out2 : QParamPPMAST)
    (h1 : ClosedBranchScoping.inlineAt gs (f+18) (advance base 21) []
      (parts.first.substEWithAvoid [] σ) = some (out1,n1,[]))
    (h2 : ClosedBranchScoping.inlineAt gs f (advance n1 3) []
      (parts.second.substEWithAvoid [] σ) = some (out2,n2,[])) :
    ∃ ctx : Context σ base n1, ClosedBranchScoping.inlineAt gs (f+93) base [] (node σ) =
      some (ctx.fill out1 out2 n2,advance n2 15,[]) := by
  obtain ⟨extra, rfl⟩ : ∃ extra, f = extra+256 := ⟨f-256, by omega⟩
  have hs := suffix_pin gs extra σ n2
  have hsc : suffixResult σ n2 = ((suffixResult σ n2).1,advance n2 15,[]) :=
    Prod.ext rfl (suffix_cursor σ n2)
  rw [hsc] at hs
  have htwo := ClosedBranchScoping.app gs (extra+256) (advance n1 3) n2 (advance n2 15)
    [] [] [] _ _ _ _ h2 hs
  have hm := QromTargetSpine.middle_pin gs (extra+18) σ n1
  have hmc : middleResult σ n1 = ((middleResult σ n1).1,advance n1 3,[]) :=
    Prod.ext rfl (middle_cursor σ n1)
  rw [hmc] at hm
  have hm' : ClosedBranchScoping.inlineAt gs ((extra+256+1)+(middle σ).length) n1 []
      (plug (middle σ) .nop) = some ((middleResult σ n1).1,advance n1 3,[]) := by
    simpa only [middle_length, Nat.add_assoc] using hm
  obtain ⟨ms,hmEq,hmid⟩ := ClosedScopeContinuation.shape gs (extra+256+1) (middle σ)
    n1 (advance n1 3) (advance n2 15) [] [] [] _ _ _ hm' htwo
  have hmid' : ClosedBranchScoping.inlineAt gs (extra+256+18) n1 []
      (plug (middle σ) (.app (parts.second.substEWithAvoid [] σ) (suffix σ))) =
      some (plug ms (.app out2 (suffixResult σ n2).1),advance n2 15,[]) := by
    simpa only [middle_length, Nat.add_assoc] using hmid
  have hone := ClosedBranchScoping.app gs (extra+256+18) (advance base 21) n1
    (advance n2 15) [] [] [] _ _ _ _ h1 hmid'
  have hp := prefix_pin gs (extra+93) σ base
  have hpc : prefixResult σ base = ((prefixResult σ base).1,advance base 21,[]) :=
    Prod.ext rfl (prefix_cursor σ base)
  rw [hpc] at hp
  have hp' : ClosedBranchScoping.inlineAt gs ((extra+256+18+1)+(front σ).length) base []
      (plug (front σ) .nop) = some ((prefixResult σ base).1,advance base 21,[]) := by
    simpa only [front_length, Nat.add_assoc] using hp
  obtain ⟨fs,hpEq,ho⟩ := ClosedScopeContinuation.shape gs (extra+256+18+1) (front σ) base
    (advance base 21) (advance n2 15) [] [] [] _ _ _ hp' hone
  exact ⟨⟨fs,ms,hpEq,hmEq⟩, by simpa only [node, Context.fill, front_length,
    Nat.add_assoc] using ho⟩

theorem fill_writes {σ : List (String × GExpr)} {base n1 : GExpr}
    (ctx : Context σ base n1) (out1 out2 : QParamPPMAST) (n2 : GExpr)
    (r : SSAReservation.Register) (env : VarEnv) (ae : ArrEnv) :
    SSAReservation.writes r env ae (ctx.fill out1 out2 n2) =
      SSAReservation.writes r env ae (prefixResult σ base).1 ++
      SSAReservation.writes r env ae out1 ++
      SSAReservation.writes r env ae (middleResult σ n1).1 ++
      SSAReservation.writes r env ae out2 ++
      SSAReservation.writes r env ae (suffixResult σ n2).1 := by
  simp only [Context.fill, ScopedContinuationWrites.plug_writes, SSAReservation.writes,
    ← ctx.front_pin, ← ctx.middle_pin, List.append_assoc]

def leafInside (base : GExpr) : GExpr := ScopedCalls.addIndex base
  (ScopedCalls.mulIndex (loopOrdinal "j" (.lit 0)) (.lit 3))

def leafOutput (p : Parameters) (base : GExpr) : QParamPPMAST :=
  .forRange "j" (.lit 0) p.width.1 (leafResult p (leafInside base)).1

theorem leaf_output (gs : PPMGadgetEnv) (extra : Nat) (p : Parameters) (base : GExpr)
    (hb : closedE base = true) :
    ClosedBranchScoping.inlineAt gs (extra+257) base []
      (parts.leaf.substEWithAvoid [] p.sigma) = some (leafOutput p base,leafEnd p base,[]) := by
  rw [leaf_binding]
  have size := leaf_pin gs extra p (.lit 0)
  have he : leafResult p (.lit 0) = ((leafResult p (.lit 0)).1,.lit 3,[]) :=
    Prod.ext rfl (leaf_cursor p (.lit 0))
  rw [he] at size
  rw [ClosedBranchScoping.inlineAt]
  simp only [size, bind, Option.bind_some]
  simp only [loopFootprint, FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars,
    List.not_mem_nil]
  simp only [loopLayoutOK, closed_free base hb, FormalRV.Symbolic.NExpr.freeVars, not_false_eq_true, ↓reduceIte]
  change (do
    let (b',_,_) ← ClosedBranchScoping.inlineAt gs (extra+256) (leafInside base) [] (leafBody p)
    pure (QParamPPMAST.forRange "j" (.lit 0) p.width.1 b',leafEnd p base,
      ([] : ScopedCalls.AMap))) = _
  rw [leaf_pin]
  rfl

#verify_clean node_output
#verify_clean fill_writes
#verify_clean leaf_output

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetOutput
