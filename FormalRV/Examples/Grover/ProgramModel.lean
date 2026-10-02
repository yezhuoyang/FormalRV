import FormalRV.Examples.Grover.MCZModelBridge
import FormalRV.Examples.Grover.OuterModel

/-! The complete actual scoped Grover command matches the numerical model whose local
resource capsules have been assembled. All cursor invariance premises are discharged
here using the actual allocator's symbolic cursor equations. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FormalRV.Examples.Grover.ProgramModel

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.Examples.Grover.OuterAllocated FormalRV.Examples.Grover.ProgramAllocated
open FormalRV.Examples.Grover.ProgramSites FormalRV.Examples.Grover.ProgramRecords

def mczCursor (AB MB M : Nat) (d : Bool) : Cursor :=
  if d then afterX2 (placement AB MB M) (iterateBefore afterFirst)
    else afterX0 (iterateBefore afterFirst)

theorem mcz_cursor (AB MB M : Nat) (env : VarEnv) (ae : ArrEnv) (d : Bool) :
    (mczCursor AB MB M d).base.eval env ae = 3*mczBase env ae d :=
  mcz_start AB MB M env ae d

theorem mcz (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) (d : Bool)
    (hn : 2≤value env ae "n") (ρ : DensityMat dim) :
    c_eval (mczCommand (placement AB MB M) (mczCursor AB MB M d) ae dim env d) ρ =
      c_eval (MCZModel.command dim (value env ae "n") (value env ae "anc")
        (AB+mczBase env ae d) (MB+3*mczBase env ae d) M) ρ := by
  have h := MCZModelBridge.mcz_model AB MB M dim (mczCursor AB MB M d) env ae d hn
    (fun j => by
      rw [mcz_cursor, mcz_cursor]
      simp [mczBase, iterateBase, value, MCZModelBridge.jenv, nexpr_eval]) ρ
  rwa [mcz_cursor] at h

theorem first_h (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) :
    hCommand (placement AB MB M) start ae dim env 0 =
      HLoopRegion.command dim (value env ae "n") 0 AB MB M := by
  simpa only [OuterModel.hStart, Nat.add_zero] using
    OuterModel.h start env ae dim AB MB M 0 0 (fun _ => rfl)

theorem h1_cursor (env : VarEnv) (ae : ArrEnv) (AB MB M i : Nat) :
    (afterX1 (placement AB MB M) (iterateBefore afterFirst)).base.eval (envAt env i) ae =
      3*iterateBase env ae+3*width (value env ae "n") := by
  simp only [afterX1, afterOracle, afterX0, x_after_base, mcz_after, iterate_before]
  simp [iterateBase, value, envAt, nexpr_eval]
  ring

theorem h2_cursor (env : VarEnv) (ae : ArrEnv) (AB MB M i : Nat) :
    (afterX3 (placement AB MB M) (iterateBefore afterFirst)).base.eval (envAt env i) ae =
      3*iterateBase env ae+6*width (value env ae "n")+9*value env ae "n" := by
  simp only [afterX3, afterDiffuser, afterX2, afterH1, afterX1, afterOracle,
    afterX0, x_after_base, h_after_base, mcz_after, iterate_before]
  simp [iterateBase, value, envAt, nexpr_eval, nval]
  ring

theorem h1 (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) :
    hCommand (placement AB MB M) (afterX1 (placement AB MB M) (iterateBefore afterFirst))
      ae dim env 1 =
      HLoopRegion.command dim (value env ae "n") 0
        (AB+iterateBase env ae+MCZModel.width (value env ae "n"))
        (MB+3*iterateBase env ae+3*MCZModel.width (value env ae "n")) M := by
  simpa only [OuterModel.hStart, Nat.add_assoc, width, MCZModel.width] using
    OuterModel.h _ env ae dim AB MB M _ 1 (h1_cursor env ae AB MB M)

theorem h2 (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) :
    hCommand (placement AB MB M) (afterX3 (placement AB MB M) (iterateBefore afterFirst))
      ae dim env 2 =
      HLoopRegion.command dim (value env ae "n") 0
        (AB+iterateBase env ae+2*MCZModel.width (value env ae "n")+3*value env ae "n")
        (MB+3*iterateBase env ae+6*MCZModel.width (value env ae "n")+9*value env ae "n") M := by
  simpa only [OuterModel.hStart, Nat.add_assoc, width, MCZModel.width] using
    OuterModel.h _ env ae dim AB MB M _ 2 (h2_cursor env ae AB MB M)

theorem mcz_oracle (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (hn : 2≤value env ae "n") (ρ : DensityMat dim) :
    c_eval (mczCommand (placement AB MB M) (afterX0 (iterateBefore afterFirst))
      ae dim env false) ρ =
      c_eval (MCZModel.command dim (value env ae "n") (value env ae "anc")
        (AB+iterateBase env ae) (MB+3*iterateBase env ae) M) ρ := by
  simpa only [mczCursor, mczBase, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using
    mcz env ae dim AB MB M false hn ρ

theorem mcz_diffuser (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (hn : 2≤value env ae "n") (ρ : DensityMat dim) :
    c_eval (mczCommand (placement AB MB M)
      (afterX2 (placement AB MB M) (iterateBefore afterFirst)) ae dim env true) ρ =
      c_eval (MCZModel.command dim (value env ae "n") (value env ae "anc")
        (AB+iterateBase env ae+MCZModel.width (value env ae "n")+3*value env ae "n")
        (MB+3*iterateBase env ae+3*MCZModel.width (value env ae "n")+9*value env ae "n") M) ρ := by
  have h := mcz env ae dim AB MB M true hn ρ
  have he : MB+3*(iterateBase env ae+(width (value env ae "n")+3*value env ae "n")) =
      MB+3*iterateBase env ae+3*MCZModel.width (value env ae "n")+9*value env ae "n" := by
    change MB+3*(iterateBase env ae+(MCZModel.width (value env ae "n")+3*value env ae "n")) = _
    ring
  simp only [mczCursor, mczBase, ↓reduceIte] at h
  rw [he] at h
  simpa only [Nat.add_assoc, width, MCZModel.width] using h

theorem iterate_model (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (hn : 2≤value env ae "n") (ρ : DensityMat dim) :
    c_eval (iterateCommand (placement AB MB M) (iterateBefore afterFirst) ae dim env) ρ =
      c_eval (ProgramNumeric.iterate dim (value env ae "n") (value env ae "s")
        (value env ae "anc") (AB+iterateBase env ae) (MB+3*iterateBase env ae) M) ρ := by
  dsimp only [iterateCommand, ProgramNumeric.iterate]
  rw [h1, h2]
  have x0 := OuterModel.x env ae dim AB MB M 0
  have x1 := OuterModel.x env ae dim AB MB M 1
  have x2 := OuterModel.x env ae dim AB MB M 2
  have x3 := OuterModel.x env ae dim AB MB M 3
  norm_num only at x0 x1 x2 x3
  exact congrFun (c_useq_congr _ _ _ _ (funext x0)
    (c_useq_congr _ _ _ _ (funext (mcz_oracle env ae dim AB MB M hn))
      (c_useq_congr _ _ _ _ (funext x1)
        (c_useq_congr _ _ _ _ rfl
          (c_useq_congr _ _ _ _ (funext x2)
            (c_useq_congr _ _ _ _ (funext (mcz_diffuser env ae dim AB MB M hn))
              (c_useq_congr _ _ _ _ (funext x3) rfl))))))) ρ

theorem iterations_model (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (hn : 2≤value env ae "n") (ρ : DensityMat dim) :
    c_eval (iterationsCommand (placement AB MB M) afterFirst ae dim env) ρ =
      c_eval ((List.range (value env ae "k")).foldl (fun C r => Com.useq C
        (ProgramNumeric.iterate dim (value env ae "n") (value env ae "s") (value env ae "anc")
          (AB+3*value env ae "n"+r*ProgramNumeric.width (value env ae "n"))
          (MB+9*value env ae "n"+3*(r*ProgramNumeric.width (value env ae "n"))) M)) Com.cskip) ρ := by
  unfold iterationsCommand
  refine eval_foldl_congr (List.range (value env ae "k"))
    (fun r => iterateCommand (placement AB MB M) (iterateBefore afterFirst)
      ae dim (("r",r)::env))
    (fun r => ProgramNumeric.iterate dim (value env ae "n") (value env ae "s")
      (value env ae "anc")
      (AB+3*value env ae "n"+r*ProgramNumeric.width (value env ae "n"))
      (MB+9*value env ae "n"+3*(r*ProgramNumeric.width (value env ae "n"))) M)
    ?_ Com.cskip Com.cskip (fun _ => rfl) ρ
  intro r _ σ
  have h := iterate_model (("r",r)::env) ae dim AB MB M
    (by simpa [value, nexpr_eval] using hn) σ
  have hmul : MB+3*(3*value env ae "n"+r*pitch (value env ae "n")) =
      MB+9*value env ae "n"+3*(r*pitch (value env ae "n")) := by ring
  have hnv : value (("r",r)::env) ae "n" = value env ae "n" := by simp [value, nexpr_eval]
  have hsv : value (("r",r)::env) ae "s" = value env ae "s" := by simp [value, nexpr_eval]
  have hav : value (("r",r)::env) ae "anc" = value env ae "anc" := by simp [value, nexpr_eval]
  have hrv : value (("r",r)::env) ae "r" = r := by simp [value, nexpr_eval]
  have hw : ProgramNumeric.width (value env ae "n") = pitch (value env ae "n") :=
    ProgramNumeric.width_eq _
  simpa only [iterateBase, hnv, hsv, hav, hrv, hw, hmul, Nat.add_assoc] using h

theorem channel (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (hn : 2≤(GExpr.var "n").eval env ae) (ρ : DensityMat dim) :
    c_eval (ProgramAllocated.command env ae dim AB MB M) ρ =
      c_eval (ProgramNumeric.command dim ((GExpr.var "n").eval env ae)
        ((GExpr.var "k").eval env ae) ((GExpr.var "s").eval env ae)
        ((GExpr.var "anc").eval env ae) ((GExpr.var "rec").eval env ae) AB MB M) ρ := by
  dsimp only [ProgramAllocated.command, ProgramNumeric.command]
  rw [first_h, OuterModel.readout]
  exact congrFun (c_useq_congr _ _ _ _ rfl
    (c_useq_congr _ _ _ _ (funext (iterations_model env ae dim AB MB M hn)) rfl)) ρ

#verify_clean mcz
#verify_clean h1
#verify_clean h2
#verify_clean iterate_model
#verify_clean iterations_model
#verify_clean channel

end FormalRV.Examples.Grover.ProgramModel
