import FormalRV.Audit.GidneyEkera2021.HoareIQFTRead
import FormalRV.Audit.GidneyEkera2021.HoareGeometry
import FormalRV.Audit.GidneyEkera2021.Semantic.ReadoutOutcomes
import FormalRV.QParamSpec.Hoare.ExpMeasureSupport
import FormalRV.QParamSpec.Hoare.Readout

/-!
# Actual GE program measurement suffix

The exact requested draft supplies both final calls, including the rebased physical
record arguments. Their command lowerings are connected to the shared measurement
and readout loops. The universal cleanup theorem requires only a clean exponent-record
band and geometric separation; it assumes no prepared row or composition implication.
The earlier program prefix must still establish that record ownership. This is not a
completed top contract or a proof of its probability bound.
-/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace FormalRV.Audit.GidneyEkera2021.HoareProgram

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisMeasBasis
open FormalRV.QParamSpec.BasisReadout
open FormalRV.Audit.GidneyEkera2021.HoareIQFTRead (draftGadgets)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (roLoop roNEg roBEg)
open FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes (ro_lower)

prog_def draftProgram from "FormalRV/Audit/GidneyEkera2021/60_GE2021.draft_critiqr.prog"

def finalCalls : Circ × Circ :=
  match draftProgram with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq m r)))))) => (m, r)
  | _ => (.skip, .skip)

/-- The extraction selects precisely statements seven and eight of the parsed program. -/
theorem finalCalls_position : ∃ a b c d e f,
    draftProgram = .seq a (.seq b (.seq c (.seq d (.seq e (.seq f
      (.seq finalCalls.1 finalCalls.2)))))) := ⟨_, _, _, _, _, _, rfl⟩

def measurementArgs : List GExpr :=
  match finalCalls.1 with | .call _ args _ => args | _ => []

def readoutArgs : List GExpr :=
  match finalCalls.2 with | .call _ args _ => args | _ => []

theorem finalCalls_names :
    finalCalls.1 = .call "gExpAllMeasure" measurementArgs MapExpr.idM ∧
    finalCalls.2 = .call "readout" readoutArgs MapExpr.idM := ⟨rfl, rfl⟩

/-- Physical record addressing is part of the checked program, not a later assumption. -/
theorem measurement_record_rebased : ∃ offset,
    measurementArgs = [.var "wExp", .var "expWire", .var "recBase", .var "numMults",
      .add (.add (.var "ctrl") (.lit 1)) offset] := ⟨_, rfl⟩

def measurementEnv (env : VarEnv) (aenv : ArrEnv) : VarEnv :=
  ["wExp", "expWire", "recBase", "numMults", "cb"].zip
    (measurementArgs.map (fun e => e.eval env aenv))

def readoutEnv (env : VarEnv) (aenv : ArrEnv) : VarEnv :=
  ["bits", "gSep", "pieceLen", "pBase", "wBase", "numMults", "cb"].zip
    (readoutArgs.map (fun e => e.eval env aenv))

theorem measurement_elab (f : Nat) (env : VarEnv) (aenv : ArrEnv) :
    elabAt draftGadgets aenv (f + 7) env finalCalls.1 =
      elabAt draftGadgets aenv (f + 6) (measurementEnv env aenv) emLoop := rfl

theorem readout_elab (f : Nat) (env : VarEnv) (aenv : ArrEnv) :
    elabAt draftGadgets aenv (f + 3) env finalCalls.2 =
      elabAt draftGadgets aenv (f + 2) (readoutEnv env aenv) roLoop := rfl

theorem measurement_lower (dim EW CB RB N f : Nat) (env venv : VarEnv) (aenv : ArrEnv)
    (hN : emNEg.eval (measurementEnv env aenv) aenv = N)
    (hEW : ∀ k, (GExpr.var "expWire").eval (("g", k) :: measurementEnv env aenv) aenv = EW)
    (hCB : ∀ k, (GExpr.var "cb").eval (("g", k) :: measurementEnv env aenv) aenv = CB)
    (hRB : ∀ k, (GExpr.var "recBase").eval (("g", k) :: measurementEnv env aenv) aenv = RB) :
    (elabAt draftGadgets aenv (f + 7) env finalCalls.1).toBaseCom aenv dim venv 0 =
      some ((List.range N).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip) := by
  rw [measurement_elab]
  exact emLower draftGadgets dim EW CB RB N f (measurementEnv env aenv) hN hEW hCB hRB venv aenv

theorem readout_lower (dim B CB N f : Nat) (env venv : VarEnv) (aenv : ArrEnv)
    (hN : roNEg.eval (readoutEnv env aenv) aenv = N)
    (hB : ∀ k, (roBEg.add (.var "i")).eval (("i", k) :: readoutEnv env aenv) aenv = B + k)
    (hCB : ∀ k, ((GExpr.var "cb").add (.var "i")).eval
      (("i", k) :: readoutEnv env aenv) aenv = CB + k) :
    (elabAt draftGadgets aenv (f + 3) env finalCalls.2).toBaseCom aenv dim venv 0 =
      some (roChain dim B CB N) := by
  rw [readout_elab, HoareIQFTRead.draft_gadgets]
  exact ro_lower dim B CB N f (readoutEnv env aenv) hN hB hCB venv aenv

def suffix : Circ := .seq finalCalls.1 finalCalls.2

theorem suffix_lower (dim EW CB RB N B RCB RN f : Nat) (env venv : VarEnv) (aenv : ArrEnv)
    (hN : emNEg.eval (measurementEnv env aenv) aenv = N)
    (hEW : ∀ k, (GExpr.var "expWire").eval (("g", k) :: measurementEnv env aenv) aenv = EW)
    (hCB : ∀ k, (GExpr.var "cb").eval (("g", k) :: measurementEnv env aenv) aenv = CB)
    (hRB : ∀ k, (GExpr.var "recBase").eval (("g", k) :: measurementEnv env aenv) aenv = RB)
    (hRN : roNEg.eval (readoutEnv env aenv) aenv = RN)
    (hB : ∀ k, (roBEg.add (.var "i")).eval (("i", k) :: readoutEnv env aenv) aenv = B + k)
    (hRCB : ∀ k, ((GExpr.var "cb").add (.var "i")).eval
      (("i", k) :: readoutEnv env aenv) aenv = RCB + k) :
    (elabAt draftGadgets aenv (f + 8) env suffix).toBaseCom aenv dim venv 0 =
      some (Com.useq ((List.range N).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip)
        (roChain dim B RCB RN)) := by
  have hm := measurement_lower dim EW CB RB N f env venv aenv hN hEW hCB hRB
  have hr := readout_lower dim B RCB RN (f + 4) env venv aenv hRN hB hRCB
  simp only [suffix, FormalRV.QParam.elab_seq, Circ.toBaseCom, hm, hr]

/-- The actual final two calls reset the exponent and preserve separate scratch cells.
This precondition states the still-owed prefix invariant explicitly: the terminal
measurement records and scratch cells are clean. No output-state or Born-bound premise
is used. The scratch list can contain the address, accumulator, and adder bands from
the top contract, or be empty when only exponent cleanup is needed. -/
theorem suffix_cleanup_and_frame (dim EW CB RB N B RCB RN f : Nat)
    (env venv : VarEnv) (aenv : ArrEnv)
    (hN : emNEg.eval (measurementEnv env aenv) aenv = N)
    (hEW : ∀ k, (GExpr.var "expWire").eval (("g", k) :: measurementEnv env aenv) aenv = EW)
    (hCB : ∀ k, (GExpr.var "cb").eval (("g", k) :: measurementEnv env aenv) aenv = CB)
    (hRB : ∀ k, (GExpr.var "recBase").eval (("g", k) :: measurementEnv env aenv) aenv = RB)
    (hRN : roNEg.eval (readoutEnv env aenv) aenv = RN)
    (hB : ∀ k, (roBEg.add (.var "i")).eval (("i", k) :: readoutEnv env aenv) aenv = B + k)
    (hRCB : ∀ k, ((GExpr.var "cb").add (.var "i")).eval
      (("i", k) :: readoutEnv env aenv) aenv = RCB + k)
    (hEd : ∀ k, k < N → EW + k < dim)
    (hCd : ∀ k, k < N → CB + k < dim)
    (hRd : ∀ k, k < N → RB + k < dim)
    (hEC : ∀ a b, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b, a < N → b < N → RB + a ≠ CB + b)
    (hER : ∀ a b, a < N → b < N → EW + a ≠ RB + b)
    (hBd : ∀ k, k < RN → B + k < dim) (hRCBd : RCB + RN ≤ dim)
    (hEread : ∀ a b, a < N → b < RN → EW + a ≠ RCB + b)
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim)
    (hLmeasure : ∀ p ∈ L, ∀ k, k < N →
      p.1 ≠ EW + k ∧ p.1 ≠ CB + k ∧ p.1 ≠ RB + k)
    (hLread : ∀ p ∈ L, ∀ k, k < RN → p.1 ≠ RCB + k) :
    ∃ C : BaseCom dim,
      (elabAt draftGadgets aenv (f + 8) env suffix).toBaseCom aenv dim venv 0 = some C ∧
      Triple (satCells dim (zeroBandCells CB N ++ L)) C
        (fun ρ => satCells dim (zeroBandCells EW N) ρ ∧ satCells dim L ρ) := by
  have hEL : ∀ p ∈ zeroBandCells EW N, p.1 < dim := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells EW N p).mp hp
    exact hEd k hk
  have hCL : ∀ p ∈ zeroBandCells CB N ++ L, p.1 < dim := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells CB N p).mp hp
      exact hCd k hk
    · exact hL p hp
  have hz := emLoop_zero_source dim EW CB RB N hEd hCd hRd hEC hRC hER
  have hf := emLoop_frame dim EW CB RB N hEd hCd hRd hEC hRC hER L hL hLmeasure
  have hm : Triple (satCells dim (zeroBandCells CB N ++ L))
      ((List.range N).foldl
        (fun acc k => Com.useq acc (emCellCom dim (EW + k) (CB + k) (RB + k))) Com.cskip)
      (fun ρ => satCells dim (zeroBandCells EW N) ρ ∧ satCells dim L ρ) := by
    intro ρ hρ
    exact ⟨hz ρ (satCells_of_sub dim _ _ hCL (fun p hp => List.mem_append_left L hp) ρ hρ),
      hf ρ hρ⟩
  have hre := roLoop_frame dim B RCB RN hBd hRCBd (zeroBandCells EW N) hEL (by
    intro p hp j hj
    obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells EW N p).mp hp
    exact hEread k j hk hj)
  have hrl := roLoop_frame dim B RCB RN hBd hRCBd L hL hLread
  exact ⟨_, suffix_lower dim EW CB RB N B RCB RN f env venv aenv
    hN hEW hCB hRB hRN hB hRCB, hm.seq (hre.frame hrl)⟩

#verify_clean finalCalls_position
#verify_clean finalCalls_names
#verify_clean measurement_record_rebased
#verify_clean suffix_lower
#verify_clean suffix_cleanup_and_frame

end FormalRV.Audit.GidneyEkera2021.HoareProgram
