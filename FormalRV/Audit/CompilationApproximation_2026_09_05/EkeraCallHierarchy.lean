import FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraNamedResources
import FormalRV.QParamSpecPPM.ResourceFunctionComposition

/-! Resource counts for actual retained-call hierarchies in the saved Gidney/Ekera artifact.
The numerical definitions are reused from that file, and the compared operation counts
come from its actual scoped output. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraCallHierarchy

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open FormalRV.QParamSpec.QParamSpec ResourceExpressions ResourceUsage

abbrev file := ShorLegacyResources.ekera.file
abbrev defs := ShorLegacyResources.ekera.defs

def cascade : PPMGadget := (file.gadgets.find? (fun g ↦ g.name == "cxCascade")).get (by rfl)
def swap : PPMGadget := (file.gadgets.find? (fun g ↦ g.name == "accYSwapG")).get (by rfl)
def adder : PPMGadget := (file.gadgets.find? (fun g ↦ g.name == "relocAdder")).get (by rfl)

def resourceNames (g : PPMGadget) : Functions :=
  ⟨g.name, g.params, "ppm0_Meas_" ++ g.name, "ppm0_Frame_" ++ g.name,
    "ppm0_MagicT_" ++ g.name, "", false⟩
def allNames : List Functions := file.gadgets.map resourceNames
def cascadeNames : Functions := resourceNames cascade
def swapNames : Functions := resourceNames swap
def adderNames : Functions := resourceNames adder
def cascadeExpr : Counts := (derive allNames none cascade.body).toOption.get (by rfl)
def swapExpr : Counts := (derive allNames none swap.body).toOption.get (by rfl)
def adderExpr : Counts := (derive allNames none adder.body).toOption.get (by rfl)

theorem definition_pins :
    cascadeNames.OperationDefinitions defs cascadeExpr ∧
    swapNames.OperationDefinitions defs swapExpr ∧
    adderNames.OperationDefinitions defs adderExpr :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

def cascadeOut := (ScopedCalls.inlineCallsScoped file.gadgets 256 cascade.body).get (by rfl)
def swapOut := (ScopedCalls.inlineCallsScoped file.gadgets 256 swap.body).get (by rfl)
def adderOut := (ScopedCalls.inlineCallsScoped file.gadgets 256 adder.body).get (by rfl)

theorem actual_scopes :
    ScopedCalls.inlineCallsScoped file.gadgets 256 cascade.body = some cascadeOut ∧
    ScopedCalls.inlineCallsScoped file.gadgets 256 swap.body = some swapOut ∧
    ScopedCalls.inlineCallsScoped file.gadgets 256 adder.body = some adderOut := ⟨rfl, rfl, rfl⟩

theorem actual_supported :
    supported cascadeOut.1 = true ∧ supported swapOut.1 = true ∧
      supported adderOut.1 = true := ⟨rfl, rfl, rfl⟩

theorem cascade_counts (env : VarEnv) (ae : ArrEnv) :
    reserved env ae cascadeOut.1 =
      ⟨6 * (.var "n" : GExpr).eval env ae, 8 * (.var "n" : GExpr).eval env ae, 0⟩ := by
  rw [ReservedCostFold.reserved_eq]
  qppm_reduce_resource_syntax
  simp [ReservedCostFold.fold, Cost.add, nexpr_eval, Nat.mul_comm]

theorem swap_counts (env : VarEnv) (ae : ArrEnv) :
    reserved env ae swapOut.1 =
      ⟨18 * (.var "bits" : GExpr).eval env ae, 24 * (.var "bits" : GExpr).eval env ae, 0⟩ := by
  rw [ReservedCostFold.reserved_eq]
  qppm_reduce_resource_syntax
  simp [ReservedCostFold.fold, Cost.add, nexpr_eval]
  congr 1 <;> omega

theorem adder_counts (env : VarEnv) (ae : ArrEnv) :
    reserved env ae adderOut.1 =
      ⟨200 * (.var "n" : GExpr).eval env ae, 200 * (.var "n" : GExpr).eval env ae,
        28 * (.var "n" : GExpr).eval env ae⟩ := by
  rw [ReservedCostFold.reserved_eq]
  qppm_reduce_resource_syntax
  simp [ReservedCostFold.fold, Cost.add, nexpr_eval]
  congr 1 <;> omega

private theorem constant_interval (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String)
    (width : SExpr) (n : Nat) (count : Cost)
    (hn : SExpr.evalF de fuel c width = (n : ℂ)) :
    (Counts.interval v (.lit 0) width
      ⟨.lit count.meas, .lit count.frame, .lit count.magicT, .lit 0⟩).Value de fuel c
      ⟨n * count.meas, n * count.frame, n * count.magicT⟩ := by
  have hv := Counts.Value.interval v (.lit 0) width
    ⟨.lit count.meas, .lit count.frame, .lit count.magicT, .lit 0⟩ 0 n (fun _ ↦ count)
    (by simp [evalF_lit_any]) hn (fun k ↦ by simp [Counts.Value, evalF_lit_any])
  simpa using hv

theorem cascade_body_value (fuel n : Nat) (c : Ctx) (hn : c.lookupVar "n" = (n : ℂ)) :
    cascadeExpr.Value defs fuel c ⟨6*n, 8*n, 0⟩ := by
  change (Counts.interval "i" (.lit 0) (.var "n") ⟨.lit 6, .lit 8, .lit 0, .lit 0⟩).Value
    defs fuel c _
  simpa [Nat.mul_comm] using constant_interval defs fuel c "i" (.var "n") n ⟨6, 8, 0⟩
    ((evalF_var_any defs fuel c "n").trans hn)

theorem cascade_application (fuel n : Nat) (c : Ctx) (w cs cb ts tb : SExpr)
    (hn : SExpr.evalF defs fuel c w = (n : ℂ)) :
    (cascadeNames.apply [w, cs, cb, ts, tb]).Value defs (fuel+1) c ⟨6*n, 8*n, 0⟩ := by
  apply cascadeNames.apply_composed_value defs cascadeExpr definition_pins.1 rfl
    [w, cs, cb, ts, tb] rfl fuel c _
  apply cascade_body_value
  exact hn

theorem swap_body_value (fuel n : Nat) (c : Ctx) (hn : c.lookupVar "bits" = (n : ℂ)) :
    swapExpr.Value defs (fuel+1) c ⟨18*n, 24*n, 0⟩ := by
  have hv := (evalF_var_any defs fuel c "bits").trans hn
  have h1 := cascade_application fuel n c (.var "bits") (.var "aStride") (.var "aBase")
    (.var "yStride") (.var "yBase") hv
  have h2 := cascade_application fuel n c (.var "bits") (.var "yStride") (.var "yBase")
    (.var "aStride") (.var "aBase") hv
  have h := h1.add (h2.add h1)
  convert h using 1 <;> simp [Cost.add] <;> omega

theorem swap_application (fuel n : Nat) (c : Ctx) (w ab ast yb yst : SExpr)
    (hn : SExpr.evalF defs (fuel+1) c w = (n : ℂ)) :
    (swapNames.apply [w, ab, ast, yb, yst]).Value defs (fuel+2) c ⟨18*n, 24*n, 0⟩ := by
  apply swapNames.apply_composed_value defs swapExpr definition_pins.2.1 rfl
    [w, ab, ast, yb, yst] rfl (fuel+1) c _
  apply swap_body_value
  exact hn

theorem swap_reserved_value (fuel : Nat) (c : Ctx) (env : VarEnv) (ae : ArrEnv)
    (hn : c.lookupVar "bits" = ((.var "bits" : GExpr).eval env ae : ℂ)) :
    (swapNames.apply [.var "bits", .var "aBase", .var "aStride", .var "yBase",
      .var "yStride"]).Value defs (fuel+2) c (reserved env ae swapOut.1) := by
  rw [swap_counts]
  exact swap_application fuel _ c _ _ _ _ _ ((evalF_var_any _ _ _ _).trans hn)

#verify_clean actual_scopes
#verify_clean actual_supported
#verify_clean definition_pins
#verify_clean cascade_counts
#verify_clean swap_counts
#verify_clean adder_counts
#verify_clean cascade_body_value
#verify_clean cascade_application
#verify_clean swap_body_value
#verify_clean swap_application
#verify_clean swap_reserved_value

end FormalRV.Audit.CompilationApproximation_2026_09_05.EkeraCallHierarchy
