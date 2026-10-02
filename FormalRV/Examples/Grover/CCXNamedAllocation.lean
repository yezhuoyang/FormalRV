import FormalRV.Examples.Grover.NamedRotationRows

set_option autoImplicit false

namespace FormalRV.Examples.Grover.CCXAllocated

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation FormalRV.QParamSpecPPM.ExactRunComposition
open FormalRV.QParamPPM.QuarterRotEncapsulation

def after (cfg : Placement) (st : Cursor) (R : Nat → GExpr) : Cursor :=
  NamedRotationRows.after cfg st R (CCXCompact.layout (.lit 0) (.lit 0) (.lit 0))

theorem after_model (cfg : Placement) (st : Cursor) (R : Nat → GExpr) (a b t : GExpr) :
    NamedRotationRows.after cfg st R (CCXCompact.layout a b t) = after cfg st R := rfl

theorem layout_ready (a b t : GExpr) :
    ∀ x ∈ CCXCompact.layout a b t, NamedRotationRows.Ready x := by
  intro x hx
  simp only [CCXCompact.layout, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [NamedRotationRows.Ready,PrimitiveRotation.depth,CCXCompact.qz,CCXCompact.qx,
      CCXCompact.fz,CCXCompact.tz,nexpr_eval]

theorem layout_aligned (a b t : GExpr) : NamedRotationRows.Aligned 0 (CCXCompact.layout a b t) := by
  simp [NamedRotationRows.Aligned,NamedRotationRows.width,CCXCompact.layout,
    PrimitiveRotation.depth,CCXCompact.qz,CCXCompact.qx,CCXCompact.fz,CCXCompact.tz,nexpr_eval]

theorem after_rows_base (cfg : Placement) (st : Cursor) (R : Nat → GExpr)
    (xs : List CCXNamedSyntax.Row) (env : VarEnv) (ae : ArrEnv) :
    (NamedRotationRows.after cfg st R xs).base.eval env ae = st.base.eval env ae+
      (xs.map (fun x => NamedRotationRows.width x.1)).sum := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    change (NamedRotationRows.after cfg (NamedRotationRows.rowAfter cfg st R x) R xs).base.eval env ae = _
    rw [ih,NamedRotationRows.rowAfter_base]
    simp only [List.map_cons,List.sum_cons,Nat.add_assoc]

theorem after_base (cfg : Placement) (st : Cursor) (R : Nat → GExpr) (env : VarEnv) (ae : ArrEnv) :
    (after cfg st R).base.eval env ae = st.base.eval env ae+63 := by
  unfold after
  rw [after_rows_base]
  rfl

theorem commandFrom_foldr {dim : Nat} (ss : List (Step dim)) (C : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (commandFrom ss C) ρ =
      c_eval (ss.foldr (fun s T => Com.useq s.command T) Com.cskip) (c_eval C ρ) := by
  induction ss generalizing C ρ with
  | nil => simp only [commandFrom,List.foldl_nil,List.foldr_nil,c_eval_skip]
  | cons s ss ih =>
    simp only [commandFrom,List.foldl_cons]
    rw [show ss.foldl (fun C s => Com.useq C s.command) (Com.useq C s.command) =
      commandFrom ss (Com.useq C s.command) from rfl, ih]
    simp only [List.foldr_cons,c_eval_useq_rw]

theorem command_model (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b t : GExpr) (ρ : DensityMat dim) :
    c_eval (CCXCompact.command cfg st env ae dim site a b t) ρ =
      c_eval (NamedRotationRows.command cfg st env ae dim site (CCXCompact.layout a b t)) ρ := by
  rw [CCXCompact.command,commandFrom_foldr]
  simp only [c_eval_skip,CCXCompact.items,stages,List.foldr_map,PrimitiveRotation.step,
    CCXCompact.item,NamedRotationRows.command]

theorem named_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (base a b t : GExpr) (S R : Nat → GExpr)
    (hS : ∀ i < 21, (S i).eval env ae = base.eval env ae+i)
    (hR : ∀ i < 42, ∀ j < 42, i ≠ j → R i ≠ R j) :
    AllocatedAs cfg st (after cfg st R) ae dim env
      (.seqAll (CCXNamedSyntax.instructions S R a b t))
      (CCXCompact.command cfg st env ae dim base a b t) := by
  have h := NamedRotationRows.allocated cfg st st ae dim env base S R (CCXCompact.layout a b t) 0
    (by omega) hS hR (layout_ready a b t) (layout_aligned a b t)
  rw [after_model] at h
  exact h.congr (command_model cfg st env ae dim base a b t)

#verify_clean FormalRV.Examples.Grover.CCXAllocated.named_allocated
#verify_clean FormalRV.Examples.Grover.CCXAllocated.after_base

end FormalRV.Examples.Grover.CCXAllocated
