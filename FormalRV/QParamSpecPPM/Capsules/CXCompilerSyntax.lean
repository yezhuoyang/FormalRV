import FormalRV.QParamSpecPPM.Capsules.GenericQuarterSupport
import FormalRV.QParamSpecPPM.GateDictionary.GateDictionaryBasic

/-!
# CX rotation run and its merger obligation

This module gives the actual CX rotation run and its merger obligation at arbitrary symbolic operands.
It defines the rotations `joint`, `control` and `target`, the axis predicate `Axis` and `axisBlock`, and
proves `axis_data`, `axis_valid`, `axis_wires`, `merge_cx`, `axes_commute` and `source_compile`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CXCompilerCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PauliRotation
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpecPPM.PendingApproximation

def joint (c t : GExpr) : RotSym := ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨t, .x, .q⟩]⟩
def control (c : GExpr) : RotSym := ⟨true, .lit 2, [⟨c, .z, .q⟩]⟩
def target (t : GExpr) : RotSym := ⟨true, .lit 2, [⟨t, .x, .q⟩]⟩

def Axis (c t : GExpr) (P : List PFactorS) : Prop :=
  P = (joint c t).axis ∨ P = (control c).axis ∨ P = (target t).axis

theorem axis_data (c t : GExpr) (P : List PFactorS) (h : Axis c t P) :
    ∀ f ∈ P, f.reg = .q := by
  rcases h with rfl | rfl | rfl <;> simp [joint, control, target]

theorem axis_valid (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (c t : GExpr) (hc : off + c.eval env aenv < dim) (ht : off + t.eval env aenv < dim)
    (hct : c.eval env aenv ≠ t.eval env aenv)
    (P : List PFactorS) (h : Axis c t P) :
    (P.map (fun f ↦ off + f.qubit.eval env aenv)).Nodup ∧
      ∀ f ∈ P, off + f.qubit.eval env aenv < dim := by
  rcases h with rfl | rfl | rfl <;> simp [joint, control, target, hc, ht, hct]

theorem axis_wires (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (c t : GExpr) (P : List PFactorS) (h : Axis c t P) :
    ∀ w ∈ P.map (fun f ↦ off + f.qubit.eval env aenv),
      w = off + c.eval env aenv ∨ w = off + t.eval env aenv := by
  rcases h with rfl | rfl | rfl <;> simp [joint, control, target]

theorem merge_cx (ds : PauliAlgebra.DistinctWires) (c t : GExpr) :
    RotMerge.mergeCliffords ds (cxRotsSym c t) = cxRotsSym c t := by
  simp [RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth, RotMerge.mergeRotsAux,
    RotMerge.mergeableAt, RotMerge.findPartner, cxRotsSym, closedE, nexpr_eval]

theorem axes_commute (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (c t : GExpr) (hc : off + c.eval env aenv < dim) (ht : off + t.eval env aenv < dim)
    (hct : c.eval env aenv ≠ t.eval env aenv) (ds : PauliAlgebra.DistinctWires) :
    RotMergeSoundness.AxesCommute ds (Axis c t) dim env aenv off := by
  intro r s hr hs _
  have dict (v : RotSym) (h : Axis c t v.axis) :=
    GateDictionary.rotSym_axis_dictionary dim env aenv off v
      (by rcases h with h | h | h <;> simp [h, joint, control, target, PReg.offset, hct])
      (by rcases h with h | h | h <;> simp [h, joint, control, target, PReg.offset, hc, ht])
  have hcomm : pad_u dim (off + c.eval env aenv) σz * pad_u dim (off + t.eval env aenv) σx =
      pad_u dim (off + t.eval env aenv) σx * pad_u dim (off + c.eval env aenv) σz :=
    pad_u_disjoint_comm' _ _ _ _ _ (by omega)
  have hx := dict r hr
  have hy := dict s hs
  have h : Dictionary.revPerm dim *
      (axisMat dim (r.eval env aenv off).axis * axisMat dim (s.eval env aenv off).axis) *
        Dictionary.revPerm dim = Dictionary.revPerm dim *
      (axisMat dim (s.eval env aenv off).axis * axisMat dim (r.eval env aenv off).axis) *
        Dictionary.revPerm dim := by
    rw [← Dictionary.revPerm_conj_mul, ← Dictionary.revPerm_conj_mul, hx, hy]
    rcases hr with hr | hr | hr <;> rcases hs with hs | hs | hs <;>
      simp only [hr, hs, joint, control, target, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, Matrix.mul_one, PReg.offset, GateDictionary.pauliMatrix]
    all_goals first | rfl | exact hcomm | exact hcomm.symm |
      simp only [Matrix.mul_assoc, ← hcomm]
    all_goals simp only [← Matrix.mul_assoc, hcomm]
    all_goals simp only [Matrix.mul_assoc, hcomm]
  have hh := congrArg (fun N ↦ Dictionary.revPerm dim * N * Dictionary.revPerm dim) h
  simpa only [Dictionary.revPerm_conj_conj] using! hh

def axisBlock (site c t : GExpr) : QParamPPMAST := (rotsToPPMFrom site (cxRotsSym c t)).1

theorem source_compile (c t : GExpr) :
    Circ.toQParamPPMAST (.CX c t) = some (axisBlock (.lit 0) c t) := by
  simp only [Circ.toQParamPPMAST, Circ.toPPMPending, PendingRun.push, PendingRun.empty,
    PendingRun.emptyAt, List.nil_append, Circ.runDistinct, Option.map_some,
    QParamPPMAST.appS, PendingRun.flush, PendingRun.flushAt, merge_cx, axisBlock, gateRotsSym]

#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.merge_cx
#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.axes_commute
#verify_clean FormalRV.QParamSpecPPM.CXCompilerCertificate.source_compile

end FormalRV.QParamSpecPPM.CXCompilerCertificate
