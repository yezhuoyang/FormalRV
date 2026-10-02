import FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetSpine

/-! Closed argument expressions for the actual target's decreasing recursion. Arithmetic
expressions are retained, not replaced by their value. Every natural parameter instance is
included; array contents remain arbitrary and their guards are not selected by the scoper. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetParameters

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ClosedScopeSpine ClosedQromData QromTargetSpine

abbrev Index := {e : GExpr // closedE e = true}

def Index.lit (n : Nat) : Index := ⟨.lit n,rfl⟩
def Index.add (a b : Index) : Index := ⟨.add a.1 b.1, by simp [closedE, a.2, b.2]⟩
def Index.sub (a b : Index) : Index := ⟨.sub a.1 b.1, by simp [closedE, a.2, b.2]⟩
def Index.pow (a b : Index) : Index := ⟨.pow a.1 b.1, by simp [closedE, a.2, b.2]⟩

@[simp] theorem Index.free (a : Index) : a.1.freeVars [] = [] := closed_free _ a.2

structure Parameters where
  depth : Index
  width : Index
  addr : Index
  anc : Index
  pos : Index
  stride : Index
  segLen : Index
  segStride : Index
  ctl : Index
  tableBase : Index
  tableOff : Index
  cb : Index

def Parameters.args (p : Parameters) : List GExpr :=
  [p.depth.1,p.width.1,p.addr.1,p.anc.1,p.pos.1,p.stride.1,p.segLen.1,p.segStride.1,
    p.ctl.1,p.tableBase.1,p.tableOff.1,p.cb.1]

def Parameters.sigma (p : Parameters) : List (String × GExpr) :=
  lookup_target.params.zip p.args

def Parameters.high (p : Parameters) : Parameters :=
  {p with
    depth := p.depth.sub (.lit 1)
    ctl := p.anc.add (p.depth.sub (.lit 1))
    tableBase := p.tableBase.add ((Index.lit 2).pow (p.depth.sub (.lit 1)))}

def Parameters.low (p : Parameters) : Parameters :=
  {p with
    depth := p.depth.sub (.lit 1)
    ctl := p.anc.add (p.depth.sub (.lit 1))
    cb := (p.cb.add ((Index.lit 2).pow (p.depth.sub (.lit 1)))).sub (.lit 1)}

theorem first_binding (p : Parameters) : parts.first.substEWithAvoid [] p.sigma =
    .call lookup_target.name p.high.args MapExpr.idM := by qppm_kernel_rfl

theorem second_binding (p : Parameters) : parts.second.substEWithAvoid [] p.sigma =
    .call lookup_target.name p.low.args MapExpr.idM := by qppm_kernel_rfl

theorem guard_binding (p : Parameters) : parts.guard.subst p.sigma =
    .nonzero p.depth.1 := by qppm_kernel_rfl

theorem binder_binding (p : Parameters) (body : QParamPPMAST) :
    QParamPPMAST.underBinder p.sigma "j" body [] = ("j",p.sigma) := by
  simp [Parameters.sigma, Parameters.args, lookup_target, QParamPPMAST.underBinder]

def rawLeafBody : QParamPPMAST := match parts.leaf with
  | .forRange _ _ _ b => b
  | _ => .nop

def leafBody (p : Parameters) : QParamPPMAST := rawLeafBody.substEWithAvoid [] p.sigma

theorem leaf_binding (p : Parameters) : parts.leaf.substEWithAvoid [] p.sigma =
    .forRange "j" (.lit 0) p.width.1 (leafBody p) := by
  change (let (v,σ) := QParamPPMAST.underBinder p.sigma "j" rawLeafBody []
    QParamPPMAST.forRange v (.lit 0) p.width.1 (rawLeafBody.substEWithAvoid [] σ)) = _
  rw [binder_binding]
  rfl

def leafResult (p : Parameters) (base : GExpr) : Result :=
  (ClosedBranchScoping.inlineAt [] 256 base [] (leafBody p)).get (by qppm_kernel_rfl)

theorem leaf_pin (gs : PPMGadgetEnv) (extra : Nat) (p : Parameters) (base : GExpr) :
    ClosedBranchScoping.inlineAt gs (extra+256) base [] (leafBody p) =
      some (leafResult p base) := by qppm_kernel_rfl

theorem leaf_cursor (p : Parameters) (base : GExpr) :
    (leafResult p base).2 = (advance base 3,[]) := by qppm_kernel_rfl

def leafEnd (p : Parameters) (base : GExpr) : GExpr :=
  addIndex base (mulIndex (.sub p.width.1 (.lit 0)) (.lit 3))

theorem loop_scope (gs : PPMGadgetEnv) (extra : Nat) (p : Parameters) (base : GExpr)
    (hb : closedE base = true) :
    ∃ out, ClosedBranchScoping.inlineAt gs (extra+257) base []
      (parts.leaf.substEWithAvoid [] p.sigma) = some (out,leafEnd p base,[]) := by
  rw [leaf_binding]
  have size := leaf_pin gs extra p (.lit 0)
  have he : leafResult p (.lit 0) = ((leafResult p (.lit 0)).1,.lit 3,[]) :=
    Prod.ext rfl (leaf_cursor p (.lit 0))
  rw [he] at size
  let inside := addIndex base (mulIndex (loopOrdinal "j" (.lit 0)) (.lit 3))
  have inner := leaf_pin gs extra p inside
  refine ⟨.forRange "j" (.lit 0) p.width.1 (leafResult p inside).1, ?_⟩
  rw [ClosedBranchScoping.inlineAt]
  simp only [size, bind, Option.bind_some]
  simp only [loopFootprint, FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars,
    List.not_mem_nil]
  simp only [loopLayoutOK, closed_free base hb, FormalRV.Symbolic.NExpr.freeVars, not_false_eq_true,
    ↓reduceIte]
  change (do
    let (b',_,_) ← ClosedBranchScoping.inlineAt gs (extra+256) inside [] (leafBody p)
    pure (QParamPPMAST.forRange "j" (.lit 0) p.width.1 b',leafEnd p base,([] : AMap))) = _
  rw [inner]
  rfl

theorem leafEnd_closed (p : Parameters) (base : GExpr) (hb : closedE base = true) :
    closedE (leafEnd p base) = true :=
  add_closed _ _ hb (mul_closed _ _ (by simp [closedE, p.width.2]) rfl)

theorem leafEnd_eval (p : Parameters) (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    (leafEnd p base).eval env ae = base.eval env ae + 3*p.width.1.eval [] [] := by
  simp only [leafEnd, addIndex_eval, mulIndex_eval, nexpr_eval, Nat.sub_zero,
    closedE_eval _ p.width.2 env ae, Nat.mul_comm]

#verify_clean first_binding
#verify_clean second_binding
#verify_clean guard_binding
#verify_clean binder_binding
#verify_clean leaf_binding
#verify_clean leaf_pin
#verify_clean leaf_cursor
#verify_clean loop_scope
#verify_clean leafEnd_closed
#verify_clean leafEnd_eval

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetParameters
