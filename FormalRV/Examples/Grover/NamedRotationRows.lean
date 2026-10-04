import FormalRV.Examples.Grover.CCXNamedRows
import FormalRV.QParamSpecPPM.AllocatorTransport.NamedCXAllocation

/-! Allocate a finite rotation schedule with its actual printed SSA names. Only
local production allocators and scalar placement equalities enter this adapter. -/

set_option autoImplicit false

namespace FormalRV.Examples.Grover.NamedRotationRows

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.Examples.Grover.CCXNamedSyntax

def width (r : RotSym) : Nat := match PrimitiveRotation.depth r with
  | 2 => 3
  | 3 => if r.neg then 9 else 6
  | _ => 0

def rowAfter (cfg : Placement) (st : Cursor) (R : Nat → GExpr) (x : Row) : Cursor :=
  let m := 2 * (x.2.2 / 3)
  match PrimitiveRotation.depth x.1 with
  | 2 => NamedQuarterAllocation.after cfg st (R m) (R (m+1))
  | 3 => NamedTAllocation.after cfg st (R m) (R (m+1)) (R (m+2)) (R (m+3))
      (R (m+4)) (R (m+5)) x.1.neg
  | _ => st

def after (cfg : Placement) (st : Cursor) (R : Nat → GExpr) (xs : List Row) : Cursor :=
  xs.foldl (fun s x => rowAfter cfg s R x) st

def Ready (x : Row) : Prop :=
  (PrimitiveRotation.depth x.1 = 1 ∨ PrimitiveRotation.depth x.1 = 2 ∨ PrimitiveRotation.depth x.1 = 3) ∧
    (if PrimitiveRotation.depth x.1 = 2 then x.2.1 < 21 ∧ 2*(x.2.2/3)+1 < 42
     else if PrimitiveRotation.depth x.1 = 3 then x.2.1+2 < 21 ∧ 2*(x.2.2/3)+5 < 42
     else True)

def Aligned : Nat → List Row → Prop
  | _, [] => True
  | used, x::xs => x.2.2 = used ∧ Aligned (used+width x.1) xs

noncomputable def command (cfg : Placement) (initial : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (base : GExpr) (xs : List Row) : BaseCom dim :=
  xs.foldr (fun x C => Com.useq
    (PrimitiveRotation.command cfg (CCXCompact.cursor initial x.2.2) env ae
      (.add base (.lit x.2.1)) dim x.1) C) Com.cskip

theorem rowAfter_base (cfg : Placement) (st : Cursor) (R : Nat → GExpr) (x : Row)
    (env : VarEnv) (ae : ArrEnv) :
    (rowAfter cfg st R x).base.eval env ae = st.base.eval env ae+width x.1 := by
  unfold rowAfter width
  split
  · exact NamedCXAllocation.named_base cfg st ae env _ _
  · exact NamedTAllocation.after_base cfg st ae env _ _ _ _ _ _ _
  · simp

theorem row_allocated (cfg : Placement) (st initial : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (base : GExpr) (S R : Nat → GExpr) (x : Row)
    (hs : st.base.eval env ae = initial.base.eval env ae+x.2.2)
    (hS : ∀ i < 21, (S i).eval env ae = base.eval env ae+i)
    (hR : ∀ i < 42, ∀ j < 42, i ≠ j → R i ≠ R j) (hx : Ready x) :
    AllocatedAs cfg st (rowAfter cfg st R x) ae dim env (.seqAll (row S R x))
      (PrimitiveRotation.command cfg (CCXCompact.cursor initial x.2.2) env ae
        (.add base (.lit x.2.1)) dim x.1) := by
  have hbase : (CCXCompact.cursor initial x.2.2).base.eval env ae = st.base.eval env ae := by
    simpa only [CCXCompact.cursor, nexpr_eval] using hs.symm
  rcases hx.1 with hd | hd | hd
  · simpa only [row, rowAfter, PrimitiveRotation.command, hd, QParamPPMAST.seqAll] using
      GenericRotationAllocation.frame_allocated cfg st ae dim env x.1.axis
  · have hb := hx.2
    simp only [hd, if_true] at hb
    have hm := hR (2*(x.2.2/3)) (by omega) (2*(x.2.2/3)+1) hb.2 (by omega)
    have h := NamedQuarterAllocation.allocated cfg st ae dim env (S x.2.1)
      (R (2*(x.2.2/3))) (R (2*(x.2.2/3)+1)) hm x.1
    have he := NamedCXAllocation.quarter_model cfg (CCXCompact.cursor initial x.2.2)
      st ae dim env (.add base (.lit x.2.1)) (S x.2.1) x.1 hbase
      (by simpa only [nexpr_eval] using (hS _ hb.1).symm)
    simpa only [row, rowAfter, PrimitiveRotation.command, hd] using
      h.congr (fun ρ => congrArg (fun C => c_eval C ρ) he)
  · have hb := hx.2
    simp only [hd, show (3:Nat) ≠ 2 from by decide, if_false, if_true] at hb
    have h01 := hR (2*(x.2.2/3)) (by omega) (2*(x.2.2/3)+1) (by omega) (by omega)
    have h23 := hR (2*(x.2.2/3)+2) (by omega) (2*(x.2.2/3)+3) (by omega) (by omega)
    have h45 := hR (2*(x.2.2/3)+4) (by omega) (2*(x.2.2/3)+5) hb.2 (by omega)
    have h := NamedTAllocation.allocated cfg st ae dim env (S x.2.1) (S (x.2.1+1)) (S (x.2.1+2))
      (R (2*(x.2.2/3))) (R (2*(x.2.2/3)+1)) (R (2*(x.2.2/3)+2))
      (R (2*(x.2.2/3)+3)) (R (2*(x.2.2/3)+4)) (R (2*(x.2.2/3)+5)) h01 h23 h45 x.1
    have he := NamedTAllocation.model cfg (CCXCompact.cursor initial x.2.2) st ae dim env
      (.add base (.lit x.2.1)) (.add (.add base (.lit x.2.1)) (.lit 1))
      (.add (.add base (.lit x.2.1)) (.lit 2)) (S x.2.1) (S (x.2.1+1)) (S (x.2.1+2)) x.1
      hbase (by simpa only [nexpr_eval] using (hS _ (by omega)).symm)
      (by simpa only [nexpr_eval, Nat.add_assoc] using (hS (x.2.1+1) (by omega)).symm)
      (fun _ => by simpa only [nexpr_eval, Nat.add_assoc] using (hS (x.2.1+2) hb.1).symm)
    simpa only [row, rowAfter, PrimitiveRotation.command, hd] using h.congr he

theorem allocated (cfg : Placement) (st initial : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (base : GExpr) (S R : Nat → GExpr) (xs : List Row) (used : Nat)
    (hs : st.base.eval env ae = initial.base.eval env ae+used)
    (hS : ∀ i < 21, (S i).eval env ae = base.eval env ae+i)
    (hR : ∀ i < 42, ∀ j < 42, i ≠ j → R i ≠ R j)
    (hr : ∀ x ∈ xs, Ready x) (halign : Aligned used xs) :
    AllocatedAs cfg st (after cfg st R xs) ae dim env (.seqAll (xs.flatMap (row S R)))
      (command cfg initial env ae dim base xs) := by
  induction xs generalizing st used with
  | nil => exact AllocatedAs.nop cfg st ae dim env
  | cons x xs ih =>
    have hh := row_allocated cfg st initial ae dim env base S R x
      (by rw [halign.1]; exact hs) hS hR (hr x (by simp))
    have ht := ih (rowAfter cfg st R x) (used+width x.1)
      (by rw [rowAfter_base, hs, Nat.add_assoc])
      (fun y hy => hr y (by simp [hy])) halign.2
    exact AllocatedAs.seqAll_append _ _ hh ht

#verify_clean FormalRV.Examples.Grover.NamedRotationRows.row_allocated
#verify_clean FormalRV.Examples.Grover.NamedRotationRows.allocated

end FormalRV.Examples.Grover.NamedRotationRows
