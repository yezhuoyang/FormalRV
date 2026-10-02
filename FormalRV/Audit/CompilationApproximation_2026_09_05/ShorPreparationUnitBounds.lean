import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceCall
import FormalRV.QParamSpecPPM.CitedUnitBounds

/-! All four quantitative bounds of Shor's instantiated preparation calls are exact.
The result is uniform in caller operands, offsets, loop lengths and allocation entries. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore ScopedCalls

namespace ShorMaskedInstance

theorem run_bounds_exact (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (run cap op dim D R M off site record).bounds env = Bounds.exact := rfl

theorem skip_bounds_exact (cap : Capacity) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (skip cap dim D R M off site record).bounds env = Bounds.exact := rfl

theorem branch_bounds_exact (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (branch cap op dim D R M off site record).bounds env = Bounds.exact := by
  simp only [branch, CitedCallDraft.ite, run_bounds_exact, skip_bounds_exact, ite_self]

theorem loop_bounds_exact (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 21) = true) (env : VarEnv) :
    (loop cap op dim D R M off site record hygiene).bounds env = Bounds.exact := by
  rw [loop, CitedLoopDraft.assembleChecked_bounds]
  exact Bounds.loop_exact _ _ (fun _ ↦ branch_bounds_exact cap op dim D R M _ _ _ _)

theorem called_bounds_exact (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 21) = true)
    (h : Hygiene op) (hs : "b" ∉ site.freeVars []) (env : VarEnv) :
    (called cap op dim D R M off site record hygiene h hs).bounds env = Bounds.exact :=
  loop_bounds_exact cap op dim D R M off site record hygiene env

#verify_clean run_bounds_exact
#verify_clean skip_bounds_exact
#verify_clean branch_bounds_exact
#verify_clean loop_bounds_exact
#verify_clean called_bounds_exact

end ShorMaskedInstance

namespace ShorConstantInstance

theorem run_bounds_exact (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (run cap op dim D R M off site record).bounds env = Bounds.exact := rfl

theorem skip_bounds_exact (cap : Capacity) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (skip cap dim D R M off site record).bounds env = Bounds.exact := rfl

theorem branch_bounds_exact (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (branch cap op dim D R M off site record).bounds env = Bounds.exact := by
  simp only [branch, CitedCallDraft.ite, run_bounds_exact, skip_bounds_exact, ite_self]

theorem loop_bounds_exact (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true) (env : VarEnv) :
    (loop cap op dim D R M off site record hygiene).bounds env = Bounds.exact := by
  rw [loop, CitedLoopDraft.assembleChecked_bounds]
  exact Bounds.loop_exact _ _ (fun _ ↦ branch_bounds_exact cap op dim D R M _ _ _ _)

theorem called_bounds_exact (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true)
    (h : Hygiene op) (hs : "b" ∉ site.freeVars []) (env : VarEnv) :
    (called cap op dim D R M off site record hygiene h hs).bounds env = Bounds.exact :=
  loop_bounds_exact cap op dim D R M off site record hygiene env

#verify_clean run_bounds_exact
#verify_clean skip_bounds_exact
#verify_clean branch_bounds_exact
#verify_clean loop_bounds_exact
#verify_clean called_bounds_exact

end ShorConstantInstance

end FormalRV.Audit.CompilationApproximation_2026_09_05
