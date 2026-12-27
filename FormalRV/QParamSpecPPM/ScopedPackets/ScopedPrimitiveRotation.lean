import FormalRV.QParamSpecPPM.ScopedPackets.ScopedPrimitiveSyntax
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRotation
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRelocation

/-!
# Local production certificates after resource scoping

This module gives local production certificates after actual resource scoping. Syntax scoping (`output`,
`nextBase`, `nextMap`, `preparationCount`, `inline`) and physical allocation (`allocated`) are proved
separately and joined in `certified`. The chosen model site is related to the fresh scoping base only by
its evaluated address.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedPrimitiveRotation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.TInjectionPin
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedPrimitiveSyntax

def output (base : GExpr) (r : RotSym) : QParamPPMAST :=
  match PrimitiveRotation.depth r with
  | 1 => .frameP r.axis
  | 2 => quarterRot base 0 1 r
  | 3 => injectTRot base (next base) (next (next base)) r
  | _ => .nop

def nextBase (base : GExpr) (r : RotSym) : GExpr :=
  match PrimitiveRotation.depth r with
  | 2 => next base
  | 3 => if r.neg then next (next (next base)) else next (next base)
  | _ => base

def nextMap (am : AMap) (r : RotSym) : AMap :=
  match PrimitiveRotation.depth r with
  | 2 | 3 => []
  | _ => am

def preparationCount (r : RotSym) : Nat :=
  match PrimitiveRotation.depth r with
  | 2 => 1
  | 3 => if r.neg then 3 else 2
  | _ => 0

theorem nextBase_eval (base : GExpr) (r : RotSym) (env : VarEnv) (ae : ArrEnv) :
    (nextBase base r).eval env ae = base.eval env ae + preparationCount r := by
  unfold nextBase preparationCount
  split
  · exact next_eval base env ae
  · cases r.neg <;> simp only [Bool.false_eq_true, ite_false, ite_true, next_eval]
  · exact (Nat.add_zero _).symm

/-- The raw conservative reservation and the scoper's preparation count are
both retained. A positive T consumes two sites in this actual scoping pass. -/
theorem inline (gs : PPMGadgetEnv) (fuel : Nat) (base rawSite : GExpr) (am : AMap)
    (r : RotSym) (hc : closedE r.exp = true) (he : PrimitiveRotation.depth r ≤ 3)
    (hq : ∀ f ∈ r.axis, f.reg = .q) :
    inlineAt gs (fuel + 16) base am (rotToPPM rawSite r) =
      some (output base r, nextBase base r, nextMap am r) := by
  have hd : PrimitiveRotation.depth r = 0 ∨ PrimitiveRotation.depth r = 1 ∨
      PrimitiveRotation.depth r = 2 ∨ PrimitiveRotation.depth r = 3 := by omega
  rcases hd with hd | hd | hd | hd
  · simp only [rotToPPM, hc, ite_true, show r.exp.eval [] [] = 0 from hd,
      output, nextBase, nextMap, hd, inlineAt, Option.pure_def]
  · simpa only [rotToPPM, hc, ite_true, show r.exp.eval [] [] = 1 from hd,
      output, nextBase, nextMap, hd] using! frame_inline gs (fuel + 15) base am r.axis hq
  · simpa only [rotToPPM, hc, ite_true, show r.exp.eval [] [] = 2 from hd,
      output, nextBase, nextMap, hd] using! quarter_inline gs fuel base rawSite am 0 1 r hq
  · simpa only [rotToPPM, hc, ite_true, show r.exp.eval [] [] = 3 from hd,
      output, nextBase, nextMap, hd] using! injection_inline gs fuel base rawSite
        (.add rawSite (.lit 1)) (.add rawSite (.lit 2)) am r hq

/-- The allocation model uses only the actual fresh physical site. The third
site equation is used solely by the negative T branch. -/
theorem allocated (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (base site : GExpr) (r : RotSym)
    (hc : closedE r.exp = true) (he : PrimitiveRotation.depth r ≤ 3)
    (hbase : base.eval env ae = site.eval env ae) :
    AllocatedAs cfg st (PrimitiveRotation.after cfg st r) ae dim env (output base r)
      (PrimitiveRotation.command cfg st env ae site dim r) := by
  have hd : PrimitiveRotation.depth r = 0 ∨ PrimitiveRotation.depth r = 1 ∨
      PrimitiveRotation.depth r = 2 ∨ PrimitiveRotation.depth r = 3 := by omega
  rcases hd with hd | hd | hd | hd
  · simpa only [output, PrimitiveRotation.command, PrimitiveRotation.after, hd] using!
      AllocatedAs.nop cfg st ae dim env
  · have ha := GenericFrameCapsule.depth_one_allocated cfg st ae dim env site r hc hd
    simpa only [output, PrimitiveRotation.command, PrimitiveRotation.after, hd,
      rotToPPM, hc, ite_true, show r.exp.eval [] [] = 1 from hd] using! ha
  · have ha := GenericRotationAllocation.quarter_signed_allocated cfg st ae dim env base 0 1 r
      (by decide)
    have hq := PrimitiveRelocation.quarter cfg cfg st st ae ae dim env env base site r r
      rfl rfl (by rw [hbase]) rfl rfl
    have hh := ha.congr (fun ρ ↦ congrArg (fun C : BaseCom dim ↦ c_eval C ρ) hq.symm)
    simpa only [output, PrimitiveRotation.command, PrimitiveRotation.after, hd,
      GenericQuarterCapsule.signedQuarter] using! hh
  · have ha := GenericTAllocation.injection_allocated cfg st ae dim env base (next base)
      (next (next base)) r
    have hh := ha.congr (fun ρ ↦ (PrimitiveRelocation.injection cfg cfg st st ae ae dim env env
      base (next base) (next (next base)) site (.add site (.lit 1)) (.add site (.lit 2))
      r r rfl rfl (by rw [hbase])
      (by simp only [next_eval, nexpr_eval, hbase])
      (fun _ ↦ by simp only [next_eval, nexpr_eval, hbase]) rfl rfl ρ).symm)
    simpa only [output, PrimitiveRotation.command, PrimitiveRotation.after, hd] using! hh

/-- The actual scoped leaf and its complete applied-frame certificate. Every
quantum identity is supplied by the existing generic primitive rule library. -/
theorem certified (gs : PPMGadgetEnv) (fuel : Nat) (cfg : Placement) (st : Cursor)
    (env : VarEnv) (ae : ArrEnv) (dim : Nat) (base rawSite site : GExpr) (am : AMap)
    (r : RotSym) (hc : closedE r.exp = true) (he : PrimitiveRotation.depth r ≤ 3)
    (hbase : base.eval env ae = site.eval env ae)
    (hd : PrimitiveRotation.DataValid cfg env ae dim r)
    (hr : PrimitiveRotation.ResourcesReady cfg st env ae site dim r) :
    inlineAt gs (fuel + 16) base am (rotToPPM rawSite r) =
        some (output base r, nextBase base r, nextMap am r) ∧
      AllocatedAs cfg st (PrimitiveRotation.after cfg st r) ae dim env (output base r)
        (PrimitiveRotation.command cfg st env ae site dim r) ∧
      FlushCertificate.Certificate dim env ae (cfg.dataOff.eval env ae) [r]
        (PrimitiveRotation.clean cfg st env ae r)
        (PrimitiveRotation.command cfg st env ae site dim r)
        (PrimitiveRotation.junk cfg st env ae site dim r) 0 :=
  ⟨inline gs fuel base rawSite am r hc he hd.quantum,
    allocated cfg st env ae dim base site r hc he hbase,
    PrimitiveRotation.certificate cfg st env ae site dim r hc he hd hr⟩

#verify_clean nextBase_eval
#verify_clean inline
#verify_clean allocated
#verify_clean certified

end FormalRV.QParamSpecPPM.ScopedPrimitiveRotation
