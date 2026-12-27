import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRotation

/-!
# Allocation of a run of primitive rotations

This module lays out a run of primitive rotations as allocation items (`Item`, `items`), their PPM blocks
(`blocks`), the final cursor (`after`) and the ancilla slot count (`slots`). `emitted` proves that this
layout is exactly the emitter's fold `rotsToPPMFrom`, ancilla pitch included, and `allocated` proves that
the emitted PPM is allocated as the command built from the per-leaf rotation stages (`stages`), which
agrees with the left-fold command used by the certificate induction (`commandFrom_channel`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveRunAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.ExactRunComposition

structure Item where
  rotation : RotSym
  site : GExpr
  before : Cursor

def items (cfg : Placement) (base : GExpr) : Nat → Cursor → List RotSym → List Item
  | _, _, [] => []
  | used, st, r :: rs =>
    ⟨r, .add base (.lit used), st⟩ ::
      items cfg base (used + rotAncSlots r) (PrimitiveRotation.after cfg st r) rs

def after (cfg : Placement) : Cursor → List RotSym → Cursor
  | st, [] => st
  | st, r :: rs => after cfg (PrimitiveRotation.after cfg st r) rs

def blocks (base : GExpr) : Nat → List RotSym → List QParamPPMAST
  | _, [] => []
  | used, r :: rs => rotToPPM (.add base (.lit used)) r :: blocks base (used + rotAncSlots r) rs

def slots (rs : List RotSym) : Nat := (rs.map rotAncSlots).sum

theorem rotations_items (cfg : Placement) (base : GExpr) (used : Nat) (st : Cursor)
    (rs : List RotSym) : (items cfg base used st rs).map Item.rotation = rs := by
  induction rs generalizing used st with
  | nil => rfl
  | cons r rs ih => simp only [items, List.map_cons, ih]

theorem blocks_items (cfg : Placement) (base : GExpr) (used : Nat) (st : Cursor)
    (rs : List RotSym) :
    (items cfg base used st rs).map (fun x ↦ rotToPPM x.site x.rotation) = blocks base used rs := by
  induction rs generalizing used st with
  | nil => rfl
  | cons r rs ih => simp only [items, blocks, List.map_cons, ih]

theorem emit_fold (base : GExpr) (rs : List RotSym) (ps : List QParamPPMAST) (used : Nat) :
    rs.foldl (fun (acc : List QParamPPMAST × Nat) r ↦
      (acc.1 ++ [rotToPPM (.add base (.lit acc.2)) r], acc.2 + rotAncSlots r)) (ps, used) =
      (ps ++ blocks base used rs, used + slots rs) := by
  induction rs generalizing ps used with
  | nil => simp [blocks, slots]
  | cons r rs ih => simp [List.foldl_cons, ih, blocks, slots, List.append_assoc, Nat.add_assoc]

/-- The recursive layout is exactly the existing emitter's fold, including its ancilla pitch. -/
theorem emitted (base : GExpr) (rs : List RotSym) :
    rotsToPPMFrom base rs = (QParamPPMAST.seqAll (blocks base 0 rs), slots rs) := by
  simp only [rotsToPPMFrom, emit_fold, List.nil_append, Nat.zero_add]

noncomputable def stages (cfg : Placement) (env : VarEnv) (aenv : ArrEnv) (dim : Nat)
    (is : List Item) : List (Step dim) :=
  is.map (fun i ↦ PrimitiveRotation.step cfg i.before env aenv i.site dim i.rotation)

def rightCommand {dim : Nat} : List (Step dim) → BaseCom dim
  | [] => Com.cskip
  | [s] => s.command
  | s :: ss => Com.useq s.command (rightCommand ss)

theorem commandFrom_channel {dim : Nat} (ss : List (Step dim)) (C : BaseCom dim)
    (ρ : DensityMat dim) : c_eval (commandFrom ss C) ρ = c_eval (rightCommand ss) (c_eval C ρ) := by
  induction ss generalizing C ρ with
  | nil => rfl
  | cons s ss ih =>
    cases ss with
    | nil => rfl
    | cons t ts =>
      simpa only [commandFrom, List.foldl_cons, rightCommand, c_eval_useq] using!
        ih (Com.useq C s.command) ρ

theorem allocated_right (cfg : Placement) (env : VarEnv) (aenv : ArrEnv) (dim : Nat)
    (base : GExpr) (rs : List RotSym)
    (hprim : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) :
    ∀ used st, AllocatedAs cfg st (after cfg st rs) aenv dim env
      (QParamPPMAST.seqAll (blocks base used rs))
      (rightCommand (stages cfg env aenv dim (items cfg base used st rs))) := by
  induction rs with
  | nil => intro used st; exact AllocatedAs.nop cfg st aenv dim env
  | cons r rs ih =>
    intro used st
    have hr := hprim r (by simp)
    have ht := ih (fun x hx ↦ hprim x (by simp [hx]))
      (used + rotAncSlots r) (PrimitiveRotation.after cfg st r)
    have hh := PrimitiveRotation.allocated cfg st env aenv (.add base (.lit used)) dim r hr.1 hr.2
    cases rs with
    | nil => exact hh
    | cons s ss => exact hh.app ht

/-- The represented command is built from the actual symbolic rotation allocator at each
leaf and agrees with the exact left-fold command used by the certificate induction. -/
theorem allocated (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (base : GExpr) (rs : List RotSym)
    (hprim : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) :
    AllocatedAs cfg st (after cfg st rs) aenv dim env (rotsToPPMFrom base rs).1
      (commandFrom (stages cfg env aenv dim (items cfg base 0 st rs)) Com.cskip) := by
  rw [emitted]
  apply (allocated_right cfg env aenv dim base rs hprim 0 st).congr
  intro ρ
  exact commandFrom_channel _ Com.cskip ρ

#verify_clean FormalRV.QParamSpecPPM.PrimitiveRunAllocation.emitted
#verify_clean FormalRV.QParamSpecPPM.PrimitiveRunAllocation.allocated

end FormalRV.QParamSpecPPM.PrimitiveRunAllocation
