import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceContracts
import FormalRV.QParamSpecPPM.LocalGateMergeForms

/-! Constant preparation with symbolic operands, preserving the actual emitted cell. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc

structure Operands where
  bits : GExpr
  base : GExpr
  value : GExpr
  control : GExpr
  scratch : GExpr

def args (op : Operands) : List GExpr :=
  [op.bits, op.base, op.value, op.control, op.scratch]

def bindings (op : Operands) : List (String × GExpr) :=
  (ShorControlledPrep.gadget .constant).params.zip (args op)

def cell (op : Operands) : Circ :=
  .CX op.control (.add (.add op.base (.mul (.lit 2) (.var "b"))) (.lit 2))

def targetCell (op : Operands) : QParamPPMAST :=
  ShorConstantFamily.emittedCell.substEWithAvoid [] (bindings op)

def scopedCell (op : Operands) (site : GExpr) : QParamPPMAST × GExpr × AMap :=
  (inlineAt ShorCompileStages.resolvedGs 133 site [] (targetCell op)).get
    (by qppm_kernel_rfl)

theorem cell_shape (op : Operands) (site : GExpr) :
    ScopedCheckedRun.target site (cell op) = (scopedCell op site).1 := by
  unfold ScopedCheckedRun.target cell
  rw [LocalGateMergeForms.merged_cx]
  qppm_kernel_rfl

theorem merged_cell (op : Operands) : ScopedCheckedRun.merged (cell op) =
    cxRotsSym op.control
      (.add (.add op.base (.mul (.lit 2) (.var "b"))) (.lit 2)) :=
  LocalGateMergeForms.merged_cx _ _

theorem backend_check (op : Operands) :
    ScopedCheckedRunIntervals.backendCheck (cell op) = true := by
  unfold ScopedCheckedRunIntervals.backendCheck
  rw [merged_cell]
  qppm_kernel_rfl

def guard (op : Operands) : GPred := .testBit op.value (.var "b")

def sourceBody (op : Operands) : Circ := .ite (guard op) (cell op) .skip

def targetBody (op : Operands) : QParamPPMAST := .ite (guard op) (targetCell op) .nop

def sourceLoop (op : Operands) : Circ :=
  .forRange "b" (.lit 0) op.bits (sourceBody op)

def targetLoop (op : Operands) : QParamPPMAST :=
  .forRange "b" (.lit 0) op.bits (targetBody op)

theorem source_pin (op : Operands) : sourceLoop op =
    ScopedCallBoundary.sourceBody (ShorControlledPrep.gadget .constant) (args op) := by
  qppm_kernel_rfl

def Hygiene (op : Operands) : Prop :=
  ∀ e ∈ args op, "b" ∉ e.freeVars []

theorem binder_pin (op : Operands) (site : GExpr) (h : Hygiene op)
    (hs : "b" ∉ site.freeVars []) :
    QParamPPMAST.underBinder (bindings op) "b"
      (ShorConstantFamily.targetBody (.var "cst")) (site.freeVars []) =
        ("b", bindings op) := by
  have hb := h op.bits (by simp [args])
  have ha := h op.base (by simp [args])
  have hv := h op.value (by simp [args])
  have hc := h op.control (by simp [args])
  have hx := h op.scratch (by simp [args])
  simp [QParamPPMAST.underBinder, bindings, args, ShorControlledPrep.gadget,
    hb, ha, hv, hc, hx, hs]

theorem cell_substitution (op : Operands) (avoid : List String) :
    ShorConstantFamily.emittedCell.substEWithAvoid avoid (bindings op) = targetCell op := by
  qppm_kernel_rfl

theorem target_pin (op : Operands) (site : GExpr) (h : Hygiene op)
    (hs : "b" ∉ site.freeVars []) : targetLoop op =
    ScopedCallBoundary.targetBody (ShorControlledPrep.targetGadget .constant) (args op) site := by
  unfold ScopedCallBoundary.targetBody
  rw [ShorConstantFamily.target_shape]
  have hm : MapExpr.idM.freeVars [] = [] := by qppm_kernel_rfl
  have hp : (ShorControlledPrep.targetGadget .constant).params.zip (args op) =
      bindings op := by qppm_kernel_rfl
  rw [hm, List.append_nil, hp]
  change targetLoop op =
    (ShorConstantFamily.targetLoop (.var "cst")).substEWithAvoid
      (site.freeVars []) (bindings op)
  unfold ShorConstantFamily.targetLoop
  rw [QParamPPMAST.substEWithAvoid, binder_pin op site h hs]
  simp only [ShorConstantFamily.targetBody, ShorConstantFamily.targetCell,
    QParamPPMAST.substEWithAvoid, cell_substitution]
  qppm_kernel_rfl

#verify_clean cell_shape
#verify_clean merged_cell
#verify_clean backend_check
#verify_clean source_pin
#verify_clean binder_pin
#verify_clean cell_substitution
#verify_clean target_pin

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance
