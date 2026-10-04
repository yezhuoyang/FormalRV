import FormalRV.Examples.Grover.CZLocal
import FormalRV.QParamSpecPPM.AllocatorTransport.AllocatedSequences

/-! The actual merged CZ run with its finite resource obligations discharged. Named printed
quarters are represented by this same command; their source gate is certified locally. -/

set_option autoImplicit false

namespace FormalRV.Examples.Grover.CZCompiled

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.Descent FormalRV.QParamPPM FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation
open FormalRV.QParamSpecPPM.ExactRunComposition FormalRV.QParamSpecPPM.PrimitiveRunAllocation
open FormalRV.Examples.Grover.CZLocal

noncomputable def steps (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) : List (Step dim) :=
  PrimitiveRunCompiler.stageList cfg st env ae dim site (CZCompilerCertificate.rotations a b) []

noncomputable def command (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) : BaseCom dim := commandFrom (steps cfg st env ae dim site a b) Com.cskip

noncomputable def junk (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) : DensityMat dim → DensityMat dim :=
  junkFrom (steps cfg st env ae dim site a b) id

noncomputable def clean (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) : List Nat := cleanPool (steps cfg st env ae dim site a b)

noncomputable def threeCommand (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) : BaseCom dim :=
  Com.useq (Com.useq (CXCompilerCertificate.leafCommand cfg st env ae dim site 0 (r0 a))
    (CXCompilerCertificate.leafCommand cfg st env ae dim site 1 (r1 b)))
    (CXCompilerCertificate.leafCommand cfg st env ae dim site 2 (r2 a b))

theorem closed (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) (h : CXCompilerCertificate.Valid cfg st env ae dim site a b) :
    PendingCertificate.Certificate dim ae (.closed site ⟨CZCompilerCertificate.rotations a b, [], site⟩)
      env (cfg.dataOff.eval env ae) (.ctrl a (.Rz b (.lit 0)))
      (PendingRun.flush ⟨CZCompilerCertificate.rotations a b, [], site⟩)
      (clean cfg st env ae dim site a b) (command cfg st env ae dim site a b)
      (CZCompilerCertificate.source dim env ae (cfg.dataOff.eval env ae) a b)
      (junk cfg st env ae dim site a b) 0 := by
  have hab : a ≠ b := fun he => h.distinct (congrArg (GExpr.eval env ae) he)
  apply CZCompilerCertificate.closed cfg st env ae dim site a b _ h.control_lt h.target_lt h.distinct
  rw [merge_eq a b hab]
  exact ready cfg st env ae dim site a b h

theorem clean_model (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) (hab : a ≠ b) :
    clean cfg st env ae dim site a b = CXCompilerCertificate.clean cfg st env ae := by
  simp only [clean, steps, PrimitiveRunCompiler.stageList, merge_eq a b hab, items_eq,
    stages, List.map_cons, List.map_nil, PrimitiveRotation.step, cleanPool,
    List.flatMap_cons, List.flatMap_nil]
  rw [clean_eq cfg st env ae a b 0 (r0 a) (by simp [rotations_eq]),
    clean_eq cfg st env ae a b 1 (r1 b) (by simp [rotations_eq]),
    clean_eq cfg st env ae a b 2 (r2 a b) (by simp [rotations_eq])]
  simp only [CXCompilerCertificate.clean, List.append_nil, List.append_assoc]

theorem command_model (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) (hab : a ≠ b) (ρ : DensityMat dim) :
    c_eval (command cfg st env ae dim site a b) ρ =
      c_eval (threeCommand cfg st env ae dim site a b) ρ := by
  simp only [command, steps, PrimitiveRunCompiler.stageList, merge_eq a b hab, items_eq,
    stages, List.map_cons, List.map_nil, PrimitiveRotation.step, commandFrom,
    List.foldl_cons, List.foldl_nil, threeCommand, CXCompilerCertificate.leafCommand,
    PrimitiveRotation.command, PrimitiveRotation.depth, r0, r1, r2, nexpr_eval,
    c_eval_useq_rw, c_eval_skip]

theorem junk_model (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) (hab : a ≠ b) :
    junk cfg st env ae dim site a b = CXCompilerCertificate.junk cfg st env ae dim site := by
  simp only [junk, steps, PrimitiveRunCompiler.stageList, merge_eq a b hab, items_eq,
    stages, List.map_cons, List.map_nil, PrimitiveRotation.step, junkFrom,
    List.foldl_cons, List.foldl_nil, PrimitiveRotation.junk, PrimitiveRotation.depth,
    r0, r1, r2, nexpr_eval, PrimitiveRotation.ancilla, PrimitiveRotation.slot,
    CXCompilerCertificate.stage_base, CXCompilerCertificate.junk, CXCompilerCertificate.leafJunk,
    CXCompilerCertificate.ancilla, CXCompilerCertificate.record_value,
    Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, Function.comp_id, Nat.add_assoc]

theorem lowering (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) (h : CXCompilerCertificate.Valid cfg st env ae dim site a b) :
    LowersUpToJunkOn (CXCompilerCertificate.clean cfg st env ae)
      (threeCommand cfg st env ae dim site a b)
      (CZCompilerCertificate.source dim env ae (cfg.dataOff.eval env ae) a b)
      (CXCompilerCertificate.junk cfg st env ae dim site) := by
  have hab : a ≠ b := fun he => h.distinct (congrArg (GExpr.eval env ae) he)
  have hc := approxLowersUpToJunkOn_zero_iff.mp (closed cfg st env ae dim site a b h).sound
  rw [clean_model cfg st env ae dim site a b hab, junk_model cfg st env ae dim site a b hab] at hc
  intro ρ hρ
  rw [← command_model cfg st env ae dim site a b hab]
  exact hc ρ hρ

#verify_clean FormalRV.Examples.Grover.CZCompiled.closed
#verify_clean FormalRV.Examples.Grover.CZCompiled.clean_model
#verify_clean FormalRV.Examples.Grover.CZCompiled.command_model
#verify_clean FormalRV.Examples.Grover.CZCompiled.junk_model
#verify_clean FormalRV.Examples.Grover.CZCompiled.lowering

end FormalRV.Examples.Grover.CZCompiled
