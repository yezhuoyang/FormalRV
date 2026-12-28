import FormalRV.QParamPPM.ToCirc

/-!
# Private resource scopes for PPM gadget calls

The VM gives each preparation a fresh resource. `ToCirc.inlineCalls` predates that
discipline: it substitutes a callee's local `anc[0]` without allocating a new wire.
This checked adapter performs the allocation before the existing circuit interpreter.
It leaves data placement and the record allocator to their existing implementations.

The supported interface has no ancilla return ports. A call, parameter branch, or
loop cannot export an ancilla handle; a subsequent use must have its own preparation.
Unsupported uses fail, including missing/ill-formed calls and a varying loop pitch.
The returned circuit still contains its parametric loops and outcome conditions.
The number returned with it is a symbolic resource width, starting at zero.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.ScopedCalls

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc

/-- The two neutral-element simplifications are checked below; no parameter is evaluated. -/
def addIndex : GExpr → GExpr → GExpr
  | .lit 0, b => b
  | a, .lit 0 => a
  | .lit a, .lit b => .lit (a + b)
  | a, b => .add a b

def mulIndex : GExpr → GExpr → GExpr
  | .lit 0, _ | _, .lit 0 => .lit 0
  | .lit 1, b => b
  | a, .lit 1 => a
  | .lit a, .lit b => .lit (a * b)
  | a, b => .mul a b

theorem addIndex_eval (a b : GExpr) (env : VarEnv) (ae : ArrEnv) :
    (addIndex a b).eval env ae = a.eval env ae + b.eval env ae := by
  unfold addIndex
  split <;> simp_all [nexpr_eval]

/-- A positive offset never returns the same address: the guard rule `next == base` sees it. -/
theorem addIndex_lit_beq (e : GExpr) {k : Nat} (hk : k ≠ 0) :
    (addIndex e (.lit k) == e) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun g : GExpr ↦ g.eval [] []) h
  simp only [addIndex_eval, nexpr_eval] at this
  omega

theorem mulIndex_eval (a b : GExpr) (env : VarEnv) (ae : ArrEnv) :
    (mulIndex a b).eval env ae = a.eval env ae * b.eval env ae := by
  unfold mulIndex
  split <;> simp_all [nexpr_eval]

/-- A source-local ancilla handle and its current freshly allocated address. -/
abbrev AMap := List (GExpr × GExpr)

def factor (am : AMap) (f : PFactorS) : Option PFactorS :=
  match f.reg with
  | .q => some f
  | .anc => do
      let (_, a) ← am.find? (fun e => e.1 == f.qubit)
      pure { f with qubit := a }

def axis (am : AMap) (p : List PFactorS) : Option (List PFactorS) := p.mapM (factor am)

/-- Does a body read an ancilla site?  A guard whose body prepares nothing and reads one keeps
the bindings made before it (the other branch may read the same sites). -/
def readsAnc : QParamPPMAST → Bool
  | .measP ps _ | .frameP ps => ps.any (fun f => f.reg == .anc)
  | .app a b => readsAnc a || readsAnc b
  | .cond _ b | .condNot _ b | .embed _ b => readsAnc b
  | _ => false

theorem readsAnc_frameP_data {P : List PFactorS} (hq : ∀ f ∈ P, f.reg = .q) :
    readsAnc (.frameP P) = false := by
  simp only [readsAnc, List.any_eq_false]
  intro f hf h
  rw [hq f hf] at h
  exact absurd h (by decide)

/-- Output syntax, next unused ancilla, and the still-local preparation bindings. -/
abbrev Result := QParamPPMAST × GExpr × AMap

/-- Allocate a body at `base`. Fuel bounds syntax depth, just as in the existing inliner.
Calls use the exact declared name and arity. Caller variables are protected by the
existing capture-avoiding substitution before a callee receives an allocation base. -/
def inlineAt (genv : PPMGadgetEnv) : Nat → GExpr → AMap → QParamPPMAST → Option Result
  | 0, _, _, _ => none
  | fuel + 1, base, am, p => do
      match p with
      | .nop => pure (.nop, base, am)
      | .meas q c => pure (.meas q c, base, am)
      | .measP ps c => pure (.measP (← axis am ps) c, base, am)
      | .frameP ps => pure (.frameP (← axis am ps), base, am)
      | .prepMagic sp a =>
          if sp == .cczState then
            -- three sites: the source's `a, a+1, a+2` bind to `base, base+1, base+2`
            pure (.prepMagic sp base, addIndex base (.lit 3),
              (addIndex a (.lit 2), addIndex base (.lit 2)) ::
                (addIndex a (.lit 1), addIndex base (.lit 1)) :: (a, base) :: am)
          else
          pure (.prepMagic sp base, addIndex base (.lit 1), (a, base) :: am)
      | .prepAutoCcz a =>
          -- nine sites: the source's `a, …, a+8` bind to `base, …, base+8`
          pure (.prepAutoCcz base, addIndex base (.lit 9),
            (addIndex a (.lit 8), addIndex base (.lit 8)) ::
              (addIndex a (.lit 7), addIndex base (.lit 7)) ::
              (addIndex a (.lit 6), addIndex base (.lit 6)) ::
              (addIndex a (.lit 5), addIndex base (.lit 5)) ::
              (addIndex a (.lit 4), addIndex base (.lit 4)) ::
              (addIndex a (.lit 3), addIndex base (.lit 3)) ::
              (addIndex a (.lit 2), addIndex base (.lit 2)) ::
              (addIndex a (.lit 1), addIndex base (.lit 1)) :: (a, base) :: am)
      | .app a b =>
          let (a', next, am') ← inlineAt genv fuel base am a
          let (b', last, am'') ← inlineAt genv fuel next am' b
          pure (.app a' b', last, am'')
      | .cond c b =>
          let (b', next, _) ← inlineAt genv fuel base am b
          -- A conditional preparation has no unconditional return binding; a guard whose body
          -- prepares nothing and reads an ancilla keeps the bindings made before it.
          pure (.cond c b', next, if next == base && readsAnc b then am else [])
      | .condNot c b =>
          let (b', next, _) ← inlineAt genv fuel base am b
          pure (.condNot c b', next, if next == base && readsAnc b then am else [])
      | .embed off b =>
          let (b', next, am') ← inlineAt genv fuel base am
            (b.substEWithAvoid (off.freeVars []) [])
          pure (.embed off b', next, am')
      | .ite c a b =>
          let (a', next, _) ← inlineAt genv fuel base am a
          let (b', last, _) ← inlineAt genv fuel next am b
          pure (.ite c a' b', last, [])
      | .forRange v lo hi b =>
          let (_, width, _) ← inlineAt genv fuel (.lit 0) [] b
          let pitch ← loopFootprint v hi width
          if !loopLayoutOK v lo base pitch then none else do
          let inside := addIndex base (mulIndex (loopOrdinal v lo) pitch)
          let (b', _, _) ← inlineAt genv fuel inside [] b
          pure (.forRange v lo hi b', addIndex base (mulIndex (.sub hi lo) pitch), [])
      | .forRangeH v lo hi b =>
          let (_, width, _) ← inlineAt genv fuel (.lit 0) [] b
          let pitch ← loopFootprint v hi width
          if !loopLayoutOK v lo base pitch then none else do
          let inside := addIndex base (mulIndex (loopOrdinal v lo) pitch)
          let (b', _, _) ← inlineAt genv fuel inside [] b
          pure (.forRangeH v lo hi b', addIndex base (mulIndex (.sub hi lo) pitch), [])
      | .forRangeDown v hi b =>
          let (_, width, _) ← inlineAt genv fuel (.lit 0) [] b
          let pitch ← loopFootprint v hi width
          if !loopLayoutOK v (.lit 0) base pitch then none else do
          let inside := addIndex base (mulIndex (.var v) pitch)
          let (b', _, _) ← inlineAt genv fuel inside [] b
          pure (.forRangeDown v hi b', addIndex base (mulIndex hi pitch), [])
      | .call name args place =>
          let g ← genv.find? (fun g => g.name == name)
          if g.params.length != args.length then none else do
          let protect := base.freeVars [] ++ place.freeVars []
          let b := g.body.substEWithAvoid protect (g.params.zip args)
          let (b', next, _) ← inlineAt genv fuel base [] b
          match place with
          | .gen (.var v) =>
              if v == idxVar then pure (b', next, []) else none
          | .gen (.add a b) =>
              if a == .var idxVar then pure (.embedHygienic b b', next, [])
              else if b == .var idxVar then pure (.embedHygienic a b', next, [])
              else none
          | _ => none
      -- a record parity prepares nothing and binds no preparation
      | .parityC v n s q d => pure (.parityC v n s q d, base, am)
      | .gate _ | .rot _ | .frameC _ | .ppmRot .. => none

/-- The scoped allocation of the actual target AST. No operation is silently removed. -/
def inlineCallsScoped (genv : PPMGadgetEnv) (fuel : Nat) (p : QParamPPMAST) :
    Option (QParamPPMAST × GExpr) :=
  (inlineAt genv fuel (.lit 0) [] p).map (fun r => (r.1, r.2.1))

/-- Exact compiler provenance, separate from the quantum-channel certificate. -/
def Derives (genv : PPMGadgetEnv) (fuel : Nat) (base : GExpr) (am : AMap)
    (p : QParamPPMAST) (r : Result) : Prop := inlineAt genv fuel base am p = some r

theorem derives_iff (genv : PPMGadgetEnv) (fuel : Nat) (base : GExpr) (am : AMap)
    (p : QParamPPMAST) (r : Result) :
    Derives genv fuel base am p r ↔ inlineAt genv fuel base am p = some r := Iff.rfl

theorem derives_nop (genv : PPMGadgetEnv) (fuel : Nat) (base : GExpr) (am : AMap) :
    Derives genv (fuel + 1) base am .nop (.nop, base, am) := rfl

theorem derives_app (genv : PPMGadgetEnv) (fuel : Nat) (base next last : GExpr)
    (am am' am'' : AMap) (a b a' b' : QParamPPMAST)
    (ha : Derives genv fuel base am a (a', next, am'))
    (hb : Derives genv fuel next am' b (b', last, am'')) :
    Derives genv (fuel + 1) base am (.app a b) (.app a' b', last, am'') := by
  simp only [Derives] at *
  simp [inlineAt, ha, hb]

theorem root_derives (genv : PPMGadgetEnv) (fuel : Nat) (p out : QParamPPMAST)
    (width : GExpr) (am : AMap)
    (h : Derives genv fuel (.lit 0) [] p (out, width, am)) :
    inlineCallsScoped genv fuel p = some (out, width) := by
  simp only [inlineCallsScoped, Derives] at *
  rw [h]
  rfl

end FormalRV.QParamPPM.ScopedCalls
