import FormalRV.QParamSpecPPM.SourceExecution
import FormalRV.Audit.Vanilla.Semantic.Composition.RowClose
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlCopy
import FormalRV.Audit.Vanilla.Semantic.Composition.CtrlDescend
import FormalRV.QParamSpecPPM.KernelSyntax

/-! Quantum control correctness for the four actual parsed arithmetic leaf twins.
The equations refer to the parsed gadget environments and actual circuit lowering.
Higher call and loop composition remains separate from these leaf rules. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlLocal
open FormalRV.Shor.Program.GateLang FormalRV.Descent.CtrlGadget
open FormalRV.Descent.CtrlElim

/-- The arithmetic fragment on which the call-preserving pass reuses the proved local pass. -/
def localArithmetic : Circ → Bool
  | .skip | .X _ | .CX _ _ | .CCX _ _ _ => true
  | .seq a b | .ite _ a b => localArithmetic a && localArithmetic b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => localArithmetic b
  | _ => false

theorem agrees_with_local (slots : SlotTable) (anc cw : GExpr) (c : Circ)
    (localBody : localArithmetic c = true) :
    ctrlOneG slots anc cw c = Circ.ctrlOne anc cw c := by
  induction c <;> simp_all [localArithmetic, ctrlOneG, Circ.ctrlOne] <;> rfl

/-- The actual pass output has the existing control compiler's gate semantics. -/
theorem emitted_gate (slots : SlotTable) (anc cw : GExpr) (c p : Circ)
    (localBody : localArithmetic c = true) (compiled : ctrlOneG slots anc cw c = some p)
    (env : VarEnv) (stableControl : GIndep cw (Circ.loopVars c))
    (stableScratch : GIndep anc (Circ.loopVars c)) :
    Circ.toGate env p = ctrlAnc1 (cw.eval env) (anc.eval env) (Circ.toGate env c) := by
  rw [agrees_with_local slots anc cw c localBody] at compiled
  exact ctrlOne_toGate anc cw c p compiled env stableControl stableScratch

#verify_clean agrees_with_local
#verify_clean emitted_gate

open FormalRV.Audit.Vanilla.CtrlDescend

inductive Leaf where
  | maj | uma | majInv | swap

def leafName : Leaf → String
  | .maj => "MAJ"
  | .uma => "UMA"
  | .majInv => "MAJinv"
  | .swap => "qubitSwap"

def original (kind : Leaf) : GadgetDef :=
  (GadgetEnv.find shGadgetsV (leafName kind)).get (by cases kind <;> qppm_kernel_rfl)

def transformed (kind : Leaf) : GadgetDef :=
  (GadgetEnv.find shGadgetsCtl (ctlName (leafName kind))).get (by cases kind <;> qppm_kernel_rfl)

theorem parsed_body_local (kind : Leaf) : localArithmetic (original kind).body = true := by
  cases kind <;> qppm_kernel_rfl

theorem parsed_twin (kind : Leaf) :
    ctrlOneG shSlots (.var ctlAncParam) (.var ctlCwParam) (original kind).body =
      some (transformed kind).body := by
  cases kind <;> qppm_kernel_rfl

/-- The four actual parsed leaf twins use the already-proved single-scratch gate compiler. -/
theorem parsed_emitted_gate (kind : Leaf) (env : VarEnv) :
    Circ.toGate env (transformed kind).body =
      ctrlAnc1 ((GExpr.var ctlCwParam).eval env) ((GExpr.var ctlAncParam).eval env)
        (Circ.toGate env (original kind).body) := by
  apply emitted_gate shSlots _ _ _ _ (parsed_body_local kind) (parsed_twin kind) env
  · cases kind <;> exact GIndep_nil _
  · cases kind <;> exact GIndep_nil _

#verify_clean parsed_body_local
#verify_clean parsed_twin
#verify_clean parsed_emitted_gate
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlLocal


namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlLocal
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.BQAlgo FormalRV.Descent.CtrlGadget
open FormalRV.QParamSpec.BasisRail (gateCom)
open FormalRV.Resource (width)
open Matrix

theorem original_library : FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsV =
    FormalRV.QParamSpec.CorpusShor.shGadgets := by
  qppm_kernel_rfl

def straightArithmetic : Circ → Bool
  | .skip | .X _ | .CX _ _ | .CCX _ _ _ => true
  | .seq a b => straightArithmetic a && straightArithmetic b
  | _ => false

theorem straight_lower (c : Circ) (env : VarEnv) (dim : Nat)
    (h : straightArithmetic c = true) :
    c.toBaseCom [] dim env 0 = some (gateCom dim (Circ.toGate env c)) := by
  induction c <;>
    simp_all [straightArithmetic, Circ.toBaseCom, Circ.toGate, gateCom]

theorem parsed_target_straight (kind : Leaf) :
    straightArithmetic (transformed kind).body = true := by
  cases kind <;> qppm_kernel_rfl

theorem parsed_target_lower (kind : Leaf) (env : VarEnv) (dim : Nat) :
    (transformed kind).body.toBaseCom [] dim env 0 =
      some (gateCom dim (Circ.toGate env (transformed kind).body)) := by
  exact straight_lower _ env dim (parsed_target_straight kind)

/-- Quantum correctness of the actual parsed controlled leaf bodies on clean scratch inputs. -/
theorem parsed_leaf_quantum (kind : Leaf) (env : VarEnv) (dim : Nat)
    (Ccontrol : BaseCom dim)
    (hcs : (GExpr.var ctlCwParam).eval env < (GExpr.var ctlAncParam).eval env)
    (hs : (GExpr.var ctlAncParam).eval env < dim)
    (wellTyped : Gate.WellTyped dim (Circ.toGate env (original kind).body))
    (widthFits : width (Circ.toGate env (original kind).body) ≤
      (GExpr.var ctlCwParam).eval env)
    (compiled : Com.control? ((GExpr.var ctlCwParam).eval env)
      (gateCom dim (Circ.toGate env (original kind).body)) = some Ccontrol)
    (f f' : Nat → Bool)
    (clean : f ((GExpr.var ctlAncParam).eval env) = false)
    (clean' : f' ((GExpr.var ctlAncParam).eval env) = false) :
    ∃ actual : BaseCom dim,
      (transformed kind).body.toBaseCom [] dim env 0 = some actual ∧
      c_eval actual (f_to_vec dim f * (f_to_vec dim f')ᴴ) =
        c_eval Ccontrol (f_to_vec dim f * (f_to_vec dim f')ᴴ) := by
  refine ⟨_, parsed_target_lower kind env dim, ?_⟩
  rw [parsed_emitted_gate]
  exact ShorControlCopy.scratch_control_quantum _ Ccontrol hcs hs wellTyped widthFits
    compiled f f' clean clean'

#verify_clean straight_lower
#verify_clean parsed_target_straight
#verify_clean original_library
#verify_clean parsed_target_lower
#verify_clean parsed_leaf_quantum
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlLocal
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlLocal
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.QParam
open FormalRV.QParamSpecPPM.SourceExecution
open FormalRV.QParamSpec.BasisRail (gateCom)
open FormalRV.QParamSpec.CorpusShorRow.WireA

theorem local_execution (c : Circ) (h : localArithmetic c = true)
    (gs : GadgetEnv) (fuel dim off : Nat) (env : VarEnv) (hf : depth c ≤ fuel) :
    At gs fuel [] dim env off c (gateCom dim (gateShift off (Circ.toGate env c))) := by
  induction c generalizing fuel env with
  | skip => intro reader; cases fuel <;> rfl
  | X q | CX q t | CCX q t u =>
      cases fuel with
      | zero => simp [depth] at hf
      | succ fuel => intro reader; rfl
  | seq a b iha ihb =>
      cases fuel with
      | zero => simp [depth] at hf
      | succ fuel =>
          have hh : localArithmetic a = true ∧ localArithmetic b = true := by
            simpa only [localArithmetic, Bool.and_eq_true] using h
          apply At.seq
          · exact iha hh.1 fuel env (by simp only [depth] at hf; omega)
          · exact ihb hh.2 fuel env (by simp only [depth] at hf; omega)
  | ite p a b iha ihb =>
      cases fuel with
      | zero => simp [depth] at hf
      | succ fuel =>
          have hh : localArithmetic a = true ∧ localArithmetic b = true := by
            simpa only [localArithmetic, Bool.and_eq_true] using h
          have result := At.ite p
            (iha hh.1 fuel env (by simp only [depth] at hf; omega))
            (ihb hh.2 fuel env (by simp only [depth] at hf; omega))
          simpa only [Circ.toGate, apply_ite] using result
  | forRange v lo hi b ih =>
      cases fuel with
      | zero => simp [depth] at hf
      | succ fuel =>
          simp only [Circ.toGate, ← foldl_gateCom_shift]
          apply At.forRange
          intro k hk
          exact ih h fuel _ (by simp only [depth] at hf; omega)
  | forRangeH v lo hi b ih =>
      cases fuel with
      | zero => simp [depth] at hf
      | succ fuel =>
          simp only [Circ.toGate, ← foldr_gateCom_shift]
          apply At.forRangeH
          intro k hk
          exact ih h fuel _ (by simp only [depth] at hf; omega)
  | forRangeDown v hi b ih =>
      cases fuel with
      | zero => simp [depth] at hf
      | succ fuel =>
          simp only [Circ.toGate, ← foldl_gateCom_shift]
          apply At.forRangeDown
          intro k hk
          exact ih h fuel _ (by simp only [depth] at hf; omega)
  | H | Rz | measure | cif | ctrl | embed | prim | call =>
      simp [localArithmetic] at h

#verify_clean local_execution
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlLocal
