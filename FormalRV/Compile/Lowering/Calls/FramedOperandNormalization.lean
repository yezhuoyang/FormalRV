import FormalRV.Compile.Lowering.Records.SymbolicLoopAffine
import FormalRV.Compile.Validation.CallFrame

/-!
# Operand normalization under call-frame interpretation

This module proves that arithmetic normalization and erasure of lexical depth preserve operands
after call-frame interpretation: `index`, `band`, `factor` and `target` normalize the operands, and
`index_eval`, `band_at`, `ground_factor`, `ground_target`, `parent_target` and `logical_bounds` show
the framed interpretation is unchanged. The statements concern framed interpretation, not scoped
relocation.
-/

namespace FormalRV.Compile.FramedOperandNormalization

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation ValidationTraversal

def index := SymbolicLoopAffine.normal

theorem index_eval (env : Environment) (e : IdxExpr) : env.eval (index e) = env.eval e :=
  SymbolicLoopAffine.normal_eval e _ _

def band (b : Band) : Band := ⟨index b.lo, index b.hi⟩

def factor (f : LFactor) : LFactor :=
  { f with patch := index f.patch, logical := index f.logical, boundDepth := 0 }

def target (fs : LTarget) : LTarget := fs.map factor

theorem band_at (env : Environment) (base : Nat) (b : Band) :
    (offsetBand base (band b)).at env = (offsetBand base b).at env := by
  simp [offsetBand, band, Band.at, Environment.eval, nexpr_eval, index,
    SymbolicLoopAffine.normal_eval]

theorem ground_factor (env : Environment) (frame : CallFrame) (family : String) (f : LFactor) :
    groundFactor env (frame.factor family (factor f)) = groundFactor env (frame.factor family f) :=
  by
    by_cases same : f.lfam = family <;>
      simp [CallFrame.factor, factor, groundFactor, same, Environment.eval, nexpr_eval, index,
      SymbolicLoopAffine.normal_eval]

theorem ground_target (env : Environment) (frame : CallFrame) (family : String) (fs : LTarget) :
    groundTarget env (frame.target family (target fs)) =
      groundTarget env (frame.target family fs) :=
  by
    simp only [groundTarget, CallFrame.target, target, List.map_map]
    exact List.map_congr_left fun f _ ↦ ground_factor env frame family f

theorem parent_target (env : Environment) (frame : CallFrame) (family : String) (fs : LTarget) :
    parents env (frame.target family (target fs)) = parents env (frame.target family fs) := by
  unfold parents
  congr 1
  simp only [CallFrame.target, target, List.map_map]
  apply List.map_congr_left
  intro f _
  have same := ground_factor env frame family f
  exact congrArg (fun g : GroundFactor ↦ (g.1, g.2.1)) same

theorem logical_bounds (env : Environment) (frame : CallFrame) (family : String) (fs : LTarget)
    (width : Nat) :
    (∀ f ∈ frame.target family (target fs), env.eval f.logical < width) ↔
      ∀ f ∈ frame.target family fs, env.eval f.logical < width := by
  have logical (f : LFactor) :
      env.eval (frame.factor family (factor f)).logical =
        env.eval (frame.factor family f).logical :=
    congrArg (fun g : GroundFactor ↦ g.2.2.1) (ground_factor env frame family f)
  simp only [CallFrame.target, target, List.forall_mem_map, logical]

#verify_clean index_eval
#verify_clean band_at
#verify_clean ground_factor
#verify_clean ground_target
#verify_clean parent_target
#verify_clean logical_bounds

end FormalRV.Compile.FramedOperandNormalization
