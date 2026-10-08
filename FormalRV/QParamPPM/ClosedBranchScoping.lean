import FormalRV.QParamPPM.ScopedCalls
import FormalRV.Verifier.ProofGate

/-! Resource scoping with proved closed parameter choices. This adapter reuses the existing
primitive allocator, capture-avoiding substitution, loop pitches and private call scopes.
Only environment-independent parameter guards are selected. Arrays, free variables and
record bands stay unresolved; measurement conditions always retain their bodies. The emitted
program is unchanged: selection is part of its checked interpretation after specialization. -/

set_option autoImplicit false

namespace FormalRV.QParamPPM.ClosedBranchScoping

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM.ToCirc
open ScopedCalls

def closedP : GPred → Bool
  | .isZero e | .nonzero e => closedE e
  | .testBit a b => closedE a && closedE b

theorem closedP_eval (p : GPred) (closed : closedP p = true) (env : VarEnv) (ae : ArrEnv) :
    p.eval env ae = p.eval [] [] := by
  cases p with
  | isZero e | nonzero e => simp only [GPred.eval, closedE_eval e closed env ae]
  | testBit a b =>
    simp only [closedP, Bool.and_eq_true] at closed
    simp only [GPred.eval, closedE_eval a closed.1 env ae, closedE_eval b closed.2 env ae]

def decision (p : GPred) : Option Bool := if closedP p then some (p.eval [] []) else none

theorem decision_sound (p : GPred) (b : Bool) (h : decision p = some b)
    (env : VarEnv) (ae : ArrEnv) : p.eval env ae = b := by
  unfold decision at h
  split at h
  · cases h
    exact closedP_eval p ‹closedP p = true› env ae
  · contradiction

def inlineAt (genv : PPMGadgetEnv) : Nat → GExpr → AMap → QParamPPMAST → Option Result
  | 0, _, _, _ => none
  | fuel + 1, base, am, p => do
    match p with
    | .app a b =>
      let (a', next, am') ← inlineAt genv fuel base am a
      let (b', last, am'') ← inlineAt genv fuel next am' b
      pure (.app a' b', last, am'')
    | .cond c b =>
      let (b', next, _) ← inlineAt genv fuel base am b
      pure (.cond c b', next, [])
    | .condNot c b =>
      let (b', next, _) ← inlineAt genv fuel base am b
      pure (.condNot c b', next, [])
    | .embed off b =>
      let (b', next, am') ← inlineAt genv fuel base am
        (b.substEWithAvoid (off.freeVars []) [])
      pure (.embed off b', next, am')
    | .ite c a b =>
      match decision c with
      | some true =>
        let (a', next, _) ← inlineAt genv fuel base am a
        pure (.ite c a' .nop, next, [])
      | some false =>
        let (b', next, _) ← inlineAt genv fuel base am b
        pure (.ite c .nop b', next, [])
      | none =>
        let (a', next, _) ← inlineAt genv fuel base am a
        let (b', last, _) ← inlineAt genv fuel next am b
        pure (.ite c a' b', last, [])
    | .forRange v lo hi b | .forRangeH v lo hi b =>
      let (_, width, _) ← inlineAt genv fuel (.lit 0) [] b
      let pitch ← loopFootprint v hi width
      if !loopLayoutOK v lo base pitch then none else do
      let inside := addIndex base (mulIndex (loopOrdinal v lo) pitch)
      let (b', _, _) ← inlineAt genv fuel inside [] b
      let out := match p with
        | .forRange .. => QParamPPMAST.forRange v lo hi b'
        | _ => .forRangeH v lo hi b'
      pure (out, addIndex base (mulIndex (.sub hi lo) pitch), [])
    | .forRangeDown v hi b =>
      let (_, width, _) ← inlineAt genv fuel (.lit 0) [] b
      let pitch ← loopFootprint v hi width
      if !loopLayoutOK v (.lit 0) base pitch then none else do
      let inside := addIndex base (mulIndex (.var v) pitch)
      let (b', _, _) ← inlineAt genv fuel inside [] b
      pure (.forRangeDown v hi b', addIndex base (mulIndex hi pitch), [])
    | .call name args place =>
      let g ← genv.find? (fun g ↦ g.name == name)
      if g.params.length != args.length then none else do
      let protect := base.freeVars [] ++ place.freeVars []
      let b := g.body.substEWithAvoid protect (g.params.zip args)
      let (b', next, _) ← inlineAt genv fuel base [] b
      match place with
      | .gen (.var v) => if v == idxVar then pure (b', next, []) else none
      | .gen (.add a b) =>
        if a == .var idxVar then pure (.embedHygienic b b', next, [])
        else if b == .var idxVar then pure (.embedHygienic a b', next, []) else none
      | _ => none
    | _ => ScopedCalls.inlineAt genv (fuel + 1) base am p

def inlineCallsScoped (genv : PPMGadgetEnv) (fuel : Nat) (p : QParamPPMAST) :
    Option (QParamPPMAST × GExpr) :=
  (inlineAt genv fuel (.lit 0) [] p).map (fun r ↦ (r.1, r.2.1))

theorem selected_true (gs : PPMGadgetEnv) (fuel : Nat) (base next : GExpr) (am am' : AMap)
    (guard : GPred) (a b out : QParamPPMAST) (selected : decision guard = some true)
    (body : inlineAt gs fuel base am a = some (out, next, am')) :
    inlineAt gs (fuel+1) base am (.ite guard a b) = some (.ite guard out .nop, next, []) := by
  simp [inlineAt, selected, body]

theorem selected_false (gs : PPMGadgetEnv) (fuel : Nat) (base next : GExpr) (am am' : AMap)
    (guard : GPred) (a b out : QParamPPMAST) (selected : decision guard = some false)
    (body : inlineAt gs fuel base am b = some (out, next, am')) :
    inlineAt gs (fuel+1) base am (.ite guard a b) = some (.ite guard .nop out, next, []) := by
  simp [inlineAt, selected, body]

theorem call_id (gs : PPMGadgetEnv) (fuel : Nat) (base next : GExpr) (am am' : AMap)
    (name : String) (args : List GExpr) (g : PPMGadget) (out : QParamPPMAST)
    (found : gs.find? (fun g ↦ g.name == name) = some g)
    (arity : g.params.length = args.length)
    (body : inlineAt gs fuel base []
      (g.body.substEWithAvoid (base.freeVars [] ++ MapExpr.idM.freeVars [])
        (g.params.zip args)) = some (out, next, am')) :
    inlineAt gs (fuel+1) base am (.call name args MapExpr.idM) = some (out, next, []) := by
  simp only [MapExpr.idM] at body
  simp [inlineAt, found, arity, body, MapExpr.idM]

theorem app (gs : PPMGadgetEnv) (fuel : Nat) (base next last : GExpr)
    (am am' am'' : AMap) (a b a' b' : QParamPPMAST)
    (left : inlineAt gs fuel base am a = some (a', next, am'))
    (right : inlineAt gs fuel next am' b = some (b', last, am'')) :
    inlineAt gs (fuel+1) base am (.app a b) = some (.app a' b', last, am'') := by
  simp [inlineAt, left, right]

#verify_clean closedP_eval
#verify_clean decision_sound
#verify_clean selected_true
#verify_clean selected_false
#verify_clean call_id
#verify_clean app

end FormalRV.QParamPPM.ClosedBranchScoping
