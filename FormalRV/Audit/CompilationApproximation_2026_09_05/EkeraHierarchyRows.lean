import FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraAdderHierarchy
import FormalRV.QParamSpecPPM.NamedPhysicalResources

/-! Actual nine-field saved rows for two non-leaf Gidney/Ekera gadgets. The layout equations
use the widths returned by the actual scoper and record allocator. Explicit layout bindings
remain required; an unconstrained declared parameter is not a proved reservation. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraHierarchyRows

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open FormalRV.QParamSpec.QParamSpec ResourceExpressions ResourceUsage
open EkeraCallHierarchy

qppm_authored_gadget_contract_def savedSwap from "FormalRV/Audit/GidneyEkera2021/GE2021.qppm"
  for "accYSwapG"
qppm_authored_gadget_contract_def savedAdder from "FormalRV/Audit/GidneyEkera2021/GE2021.qppm"
  for "relocAdder"

def swapCounts := swapNames.apply
  [.var "bits", .var "aBase", .var "aStride", .var "yBase", .var "yStride"]
def adderCounts := adderNames.apply [.var "n", .var "accBase", .var "addBase"]

theorem file_and_body_pins :
    savedSwap.file = file ∧ savedAdder.file = file ∧ savedSwap.defs = defs ∧
    savedAdder.defs = defs ∧ savedSwap.body = swap.body ∧ savedAdder.body = adder.body :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem written_rows :
    savedSwap.resource = NamedPhysicalResources.column swapCounts
      "ppm0_AncillaReservation_accYSwapG" "ppm0_RecordReservation_accYSwapG"
      "ppm0_DataEnd_accYSwapG" ∧
    savedAdder.resource = NamedPhysicalResources.column adderCounts
      "ppm0_AncillaReservation_relocAdder" "ppm0_RecordReservation_relocAdder"
      "ppm0_DataEnd_relocAdder" := ⟨rfl, rfl⟩

theorem swap_widths (env : VarEnv) (ae : ArrEnv) :
    swapOut.2.eval env ae = 9 * (.var "bits" : GExpr).eval env ae ∧
    (ToCirc.mWidth swapOut.1).eval env ae = 27 * (.var "bits" : GExpr).eval env ae := by
  qppm_reduce_resource_syntax
  simp [nexpr_eval, Nat.mul_comm]
  omega

theorem adder_widths (env : VarEnv) (ae : ArrEnv) :
    adderOut.2.eval env ae = 100 * (.var "n" : GExpr).eval env ae ∧
    (ToCirc.mWidth adderOut.1).eval env ae = 300 * (.var "n" : GExpr).eval env ae := by
  qppm_reduce_resource_syntax
  simp [nexpr_eval, Nat.mul_comm]
  omega

theorem swap_row (fuel : Nat) (c : Ctx) (env : VarEnv) (ae : ArrEnv) (dataEnd : GExpr)
    (hn : c.lookupVar "bits" = ((.var "bits" : GExpr).eval env ae : ℂ))
    (ha : c.lookupVar "ppm0_AncillaReservation_accYSwapG" = (swapOut.2.eval env ae : ℂ))
    (hr : c.lookupVar "ppm0_RecordReservation_accYSwapG" =
      ((ToCirc.mWidth swapOut.1).eval env ae : ℂ))
    (hd : c.lookupVar "ppm0_DataEnd_accYSwapG" = (dataEnd.eval env ae : ℂ)) :
    ScopedCalls.inlineCallsScoped savedSwap.file.gadgets 256 savedSwap.body = some swapOut ∧
    supported swapOut.1 = true ∧ savedSwap.resource.bound = .upper ∧
    AuthoredResourceColumn.CorrectAt savedSwap.resource savedSwap.defs (fuel+2) c
      swapOut.1 swapOut.2 dataEnd env ae ∧
    SExpr.evalF savedSwap.defs (fuel+2) c savedSwap.resource.synthEps = 0 := by
  refine ⟨actual_scopes.2.1, actual_supported.2.1, rfl, ?_⟩
  rw [written_rows.1, file_and_body_pins.2.2.1]
  exact NamedPhysicalResources.correct swapCounts _ _ _ defs (fuel+2) c swapOut.1 swapOut.2
    dataEnd env ae (swap_reserved_value fuel c env ae hn) ha hr hd

theorem adder_row (fuel : Nat) (c : Ctx) (env : VarEnv) (ae : ArrEnv) (dataEnd : GExpr)
    (hn : c.lookupVar "n" = ((.var "n" : GExpr).eval env ae : ℂ))
    (ha : c.lookupVar "ppm0_AncillaReservation_relocAdder" = (adderOut.2.eval env ae : ℂ))
    (hr : c.lookupVar "ppm0_RecordReservation_relocAdder" =
      ((ToCirc.mWidth adderOut.1).eval env ae : ℂ))
    (hd : c.lookupVar "ppm0_DataEnd_relocAdder" = (dataEnd.eval env ae : ℂ)) :
    ScopedCalls.inlineCallsScoped savedAdder.file.gadgets 256 savedAdder.body = some adderOut ∧
    supported adderOut.1 = true ∧ savedAdder.resource.bound = .upper ∧
    AuthoredResourceColumn.CorrectAt savedAdder.resource savedAdder.defs (fuel+3) c
      adderOut.1 adderOut.2 dataEnd env ae ∧
    SExpr.evalF savedAdder.defs (fuel+3) c savedAdder.resource.synthEps = 0 := by
  refine ⟨actual_scopes.2.2, actual_supported.2.2, rfl, ?_⟩
  rw [written_rows.2, file_and_body_pins.2.2.2.1]
  exact NamedPhysicalResources.correct adderCounts _ _ _ defs (fuel+3) c adderOut.1 adderOut.2
    dataEnd env ae (EkeraAdderHierarchy.adder_reserved_value fuel c env ae hn) ha hr hd

#verify_clean file_and_body_pins
#verify_clean written_rows
#verify_clean swap_widths
#verify_clean adder_widths
#verify_clean swap_row
#verify_clean adder_row

end FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraHierarchyRows
