import FormalRV.Compile.NativePlan.NativePlanHeaders
import FormalRV.Examples.CompilerExport.ReservationLoopPlanFixture
import FormalRV.Examples.CompilerExport.RecursivePortPlanFixture

/-! Corrupt reported capacities without touching the emitted program or allocation plan. -/
namespace FormalRV.CompilerExportTests.NativePlanHeaderControls
open FormalRV.Compile
open FormalRV.QParamQEC.Syntax
open ReservationLoopPlanFixture (normalizedSource target plans)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def mainMutations : List File :=
  [{ target with progQ := some (.lit 0) },
   { target with progC := some (.lit 0) },
   { target with progAnc := some (.lit 0) },
   { target with ftotals := { target.ftotals with tBits := .lit 0 } },
   { target with ftotals := { target.ftotals with tAnc := .lit 0 } },
   { target with ftotals := { target.ftotals with tQubits := .lit 0 } },
   { target with progFormals := target.progFormals.modify 0 (fun f ↦ match f with
       | .fam code _ name => .fam code (.lit 0) name | f => f) },
   { target with progFormals := target.progFormals.modify 1 (fun f ↦ match f with
       | .fam code _ name => .fam code (.lit 0) name | f => f) }]

def gadgetMutations : List File :=
  let f := RecursivePortPlanFixture.target
  [ { f with gadgets := f.gadgets.map (fun g ↦
        { g with gtotals := { g.gtotals with tBits := .lit 0 } }) },
    { f with gadgets := f.gadgets.map (fun g ↦
        { g with gtotals := { g.gtotals with tAnc := .lit 0 } }) },
    { f with gadgets := f.gadgets.map (fun g ↦
        { g with gtotals := { g.gtotals with tQubits := .lit 0 } }) } ]

theorem actual_headers : NativePlanHeaders.checkFile normalizedSource target plans = true := by
  decide +kernel

theorem previous_gate_misses_main_headers :
    ∀ f ∈ mainMutations, NativePlanCalls.checkFile normalizedSource f plans = true := by
  decide +kernel

theorem main_headers_refused :
    ∀ f ∈ mainMutations, NativePlanHeaders.checkFile normalizedSource f plans = false := by
  decide +kernel

theorem previous_gate_misses_gadget_headers :
    ∀ f ∈ gadgetMutations, NativePlanCalls.checkFile RecursivePortPlanFixture.normalizedSource f
      RecursivePortPlanFixture.plans = true := by decide +kernel

theorem gadget_headers_refused :
    ∀ f ∈ gadgetMutations, NativePlanHeaders.checkFile RecursivePortPlanFixture.normalizedSource f
      RecursivePortPlanFixture.plans = false := by decide +kernel

#verify_clean actual_headers
#verify_clean previous_gate_misses_main_headers
#verify_clean main_headers_refused
#verify_clean previous_gate_misses_gadget_headers
#verify_clean gadget_headers_refused
end FormalRV.CompilerExportTests.NativePlanHeaderControls
