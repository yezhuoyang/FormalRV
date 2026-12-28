import FormalRV.QParamSpecPPM.Source.SourceCallSubstitution
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedGuardedPacket

/-!
# Call provenance for the compiler and resource scoper

This module records call provenance for the actual compiler and resource scoper. Lookup, exact
arity, formal parameters and the compiled definition are explicit syntax checks (`Linked`,
`sourceBody`, `targetBody`, `Compatible`, `compile_call`, `inline_id`). The child enters with a
fresh ancilla-name map, and no callee-local preparation binding escapes on return. Both packet
adapters, `packet` and `guarded_packet`, preserve the child's error and already-applied local frame.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedCallBoundary

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamSpecPPM.ContextualAllocation

structure Linked (gs : GadgetEnv) (pgs : PPMGadgetEnv) (name : String)
    (args : List GExpr) (g : GadgetDef) (pg : PPMGadget) : Prop where
  source_lookup : gs.find name = some g
  target_lookup : pgs.find? (fun d ↦ d.name == name) = some pg
  forward : isRev name = false
  parameters : pg.params = g.params
  arity : g.params.length = args.length
  compilation : Circ.toQParamPPMAST g.body = some pg.body

def sourceBody (g : GadgetDef) (args : List GExpr) : Circ :=
  g.body.substE (g.params.zip args)

def targetBody (pg : PPMGadget) (args : List GExpr) (base : GExpr) : QParamPPMAST :=
  pg.body.substEWithAvoid (base.freeVars [] ++ MapExpr.idM.freeVars []) (pg.params.zip args)

/-- This is a translation-validation check on syntax, not an assumed universal commutation
law: substitution can change rotation merging. Failure leaves the call uncertified. -/
def Compatible (g : GadgetDef) (pg : PPMGadget) (args : List GExpr) (base : GExpr) : Prop :=
  Circ.toQParamPPMAST (sourceBody g args) = some (targetBody pg args base)

theorem compile_call (name : String) (args : List GExpr) (place : MapExpr) :
    Circ.toQParamPPMAST (.call name args place) = some (.call name args place) := rfl

theorem inline_id (pgs : PPMGadgetEnv) (tf : Nat) (base next : GExpr) (am childMap : AMap)
    (name : String) (args : List GExpr) (pg : PPMGadget) (out : QParamPPMAST)
    (hg : pgs.find? (fun d ↦ d.name == name) = some pg)
    (ha : pg.params.length = args.length)
    (h : inlineAt pgs tf base [] (targetBody pg args base) = some (out, next, childMap)) :
    inlineAt pgs (tf + 1) base am (.call name args MapExpr.idM) = some (out, next, []) := by
  simp only [targetBody, MapExpr.idM] at h
  simp [inlineAt, hg, ha, MapExpr.idM]
  rw [h]
  rfl

theorem packet {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 s1 : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M lo hi : Nat}
    {name : String} {g : GadgetDef} {target : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ} (args : List GExpr)
    (hg : gs.find name = some g) (hfwd : isRev name = false)
    (hshape : SourceCallSubstitution.binderFree g.body = true) (hf : depth g.body ≤ sf)
    (h : ScopedProgramComposition.Packet gs sf cfg s0 s1 ae dim env off D M lo hi
      (sourceBody g args) target Cp Cs J ε K L B) :
    ScopedProgramComposition.Packet gs (sf + 1) cfg s0 s1 ae dim env off D M lo hi
      (.call name args MapExpr.idM) target Cp Cs J ε K L B :=
  ⟨SourceCallSubstitution.call_id args hg hfwd hshape hf h.source, h.allocated, h.region⟩

/-- Retained classical guards cross a call without changing their read obligations or the
approximation allowance. The call adds no quantum operation or resource-map amplification. -/
theorem guarded_packet {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 s1 : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M lo hi : Nat} {guards : List Nat}
    {name : String} {g : GadgetDef} {target : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ} (args : List GExpr)
    (hg : gs.find name = some g) (hfwd : isRev name = false)
    (hshape : SourceCallSubstitution.binderFree g.body = true) (hf : depth g.body ≤ sf)
    (h : ScopedGuardedPacket.Packet gs sf cfg s0 s1 ae dim env off D M lo hi guards
      (sourceBody g args) target Cp Cs J ε K L B) :
    ScopedGuardedPacket.Packet gs (sf + 1) cfg s0 s1 ae dim env off D M lo hi guards
      (.call name args MapExpr.idM) target Cp Cs J ε K L B :=
  ⟨SourceCallSubstitution.call_id args hg hfwd hshape hf h.source, h.allocated, h.region⟩

#verify_clean compile_call
#verify_clean inline_id
#verify_clean packet
#verify_clean guarded_packet

end FormalRV.QParamSpecPPM.ScopedCallBoundary
