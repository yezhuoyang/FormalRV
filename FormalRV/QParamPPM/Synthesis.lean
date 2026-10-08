import FormalRV.QParamSpecPPM.Semantics.Obligation

/-!
# Supplying a realization for an opaque synthesis request

The existing `ppmDenote` correctly refuses unresolved `ppmRot` instructions. This adapter
supplies their implementation as PPM syntax and then uses that same interpreter, allocator,
frame interpretation, and call machinery. It does not replace any of those semantics.

A policy receives every field of the actual request, including its sign, operands, and resource
bands. Returning an implementation is not a correctness certificate: the corresponding local
approximation and resource obligations must still be proved against that implementation.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.Synthesis

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-- All fields of a request remain visible to the policy and its local proof obligation. -/
structure Request where
  neg : Bool
  axis : List PFactorS
  exp : GExpr
  magic : GExpr
  ancLo : GExpr
  ancHi : GExpr
  cLo : GExpr
  cHi : GExpr
  deriving Repr, DecidableEq

def Request.ast (r : Request) : QParamPPMAST :=
  .ppmRot r.neg r.axis r.exp r.magic r.ancLo r.ancHi r.cLo r.cHi

/-- A finite PPM realization, or explicit refusal. Semantic and resource proofs are separate. -/
abbrev Policy := Request → Option QParamPPMAST

/-- Resolve only synthesis leaves. All enclosing binders, bounds, conditions, and calls survive. -/
def resolve (policy : Policy) : QParamPPMAST → Option QParamPPMAST
  | .ppmRot neg axis exp magic al ah cl ch => policy ⟨neg, axis, exp, magic, al, ah, cl, ch⟩
  | .app a b => return .app (← resolve policy a) (← resolve policy b)
  | .cond c b => return .cond c (← resolve policy b)
  | .condNot c b => return .condNot c (← resolve policy b)
  | .embed o b => return .embed o (← resolve policy b)
  | .ite p a b => return .ite p (← resolve policy a) (← resolve policy b)
  | .forRange v lo hi b => return .forRange v lo hi (← resolve policy b)
  | .forRangeH v lo hi b => return .forRangeH v lo hi (← resolve policy b)
  | .forRangeDown v hi b => return .forRangeDown v hi (← resolve policy b)
  | p => some p

/-- Resolve each named definition once; do not inline its call sites. -/
def resolveGadgets (policy : Policy) (gs : PPMGadgetEnv) : Option PPMGadgetEnv :=
  gs.mapM fun g ↦ do
    let body ← resolve policy g.body
    pure { g with body := body }

/-- Policy-relative interpretation through the existing PPM semantics. A refused policy or
refused resulting program has no denotation, so it cannot satisfy a successful-lowering claim. -/
noncomputable def denote (policy : Policy) (genv : PPMGadgetEnv) (ifuel : Nat)
    (aenv : ArrEnv) (dim : Nat) (ancBase mBase measAnc : GExpr) (env : VarEnv)
    (p : QParamPPMAST) : Option (BaseCom dim) := do
  let gs ← resolveGadgets policy genv
  let body ← resolve policy p
  FormalRV.QParamSpecPPM.Obligation.ppmDenote gs ifuel aenv dim ancBase mBase measAnc env body

@[simp] theorem resolve_request (policy : Policy) (r : Request) :
    resolve policy r.ast = policy r := rfl

@[simp] theorem resolve_call (policy : Policy) (name : String) (args : List GExpr)
    (place : MapExpr) :
    resolve policy (.call name args place) = some (.call name args place) := rfl

theorem resolve_forRange (policy : Policy) (v : String) (lo hi : GExpr)
    (body result : QParamPPMAST) (h : resolve policy body = some result) :
    resolve policy (.forRange v lo hi body) = some (.forRange v lo hi result) := by
  simp [resolve, h]

theorem resolve_forRangeH (policy : Policy) (v : String) (lo hi : GExpr)
    (body result : QParamPPMAST) (h : resolve policy body = some result) :
    resolve policy (.forRangeH v lo hi body) = some (.forRangeH v lo hi result) := by
  simp [resolve, h]

theorem resolve_forRangeDown (policy : Policy) (v : String) (hi : GExpr)
    (body result : QParamPPMAST) (h : resolve policy body = some result) :
    resolve policy (.forRangeDown v hi body) = some (.forRangeDown v hi result) := by
  simp [resolve, h]

/-- Leaving requests unresolved cannot silently interpret them as exact rotations. -/
theorem unresolved_request (r : Request) : resolve (fun _ ↦ none) r.ast = none := rfl

/-- A concrete admissible syntax policy for later proofs: omit the requested rotation. Its
nonzero semantic error must be bounded; this definition alone proves no approximation claim. -/
def truncate : Policy := fun _ ↦ some .nop

end FormalRV.QParamPPM.Synthesis
