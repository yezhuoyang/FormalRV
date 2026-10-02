import FormalRV.Examples.FTQVM.MachineSpec

/-! Authored gadget budgets on the exact parsed bodies, using the shared strict certificate. -/

namespace FormalRV.Examples.FTQVM.GadgetSpec

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open AuthoredResourceSpec VerifiedResources MachineSpec

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def checkGadget : SysGadget :=
  (space.gadgets.find? (fun g ↦ g.name == "zzCheck")).get (by decide +kernel)

def factoryGadget : SysGadget :=
  (space.gadgets.find? (fun g ↦ g.name == "factorySample")).get (by decide +kernel)

def checkBudget : Budget := (readBudget specs "zzCheck_").get (by decide +kernel)
def factoryBudget : Budget := (readBudget specs "factorySample_").get (by decide +kernel)

def checkCertificate :=
  (certify timing space.env spaceSupply factories 2 checkGadget.body).get (by decide +kernel)

def factoryCertificate :=
  (certify timing space.env spaceSupply factories 2 factoryGadget.body).get (by decide +kernel)

theorem declared_budgets : checkBudget = ⟨3, 2925000⟩ ∧
    factoryBudget = ⟨137, 120250000⟩ := by decide +kernel

theorem spans_match_budgets :
    Time.toNs space.env checkGadget.span = checkBudget.runtimeNs ∧
    Time.toNs space.env factoryGadget.span = factoryBudget.runtimeNs := by decide +kernel

theorem check_budget_accepted : checkBudget.check checkCertificate = true := by decide +kernel
theorem factory_budget_accepted : factoryBudget.check factoryCertificate = true := by decide +kernel

theorem check_bounds : checkCertificate.ledger.peak ≤ checkBudget.qubits ∧
    ∀ w ∈ MachineContract.traceWindows timing space.env checkCertificate.ops,
      w.2.1 ≤ checkBudget.runtimeNs := checkBudget.sound checkCertificate check_budget_accepted

theorem factory_bounds : factoryCertificate.ledger.peak ≤ factoryBudget.qubits ∧
    ∀ w ∈ MachineContract.traceWindows timing space.env factoryCertificate.ops,
      w.2.1 ≤ factoryBudget.runtimeNs :=
  factoryBudget.sound factoryCertificate factory_budget_accepted

/-- Both gadgets return all temporary storage and preserve ownership of both data inputs. -/
theorem actual_peaks_and_returns :
    checkCertificate.ledger.peak = 3 ∧ factoryCertificate.ledger.peak = 137 ∧
    checkCertificate.ledger.live.map Lifetimes.Lease.key = dataInputs 2 ∧
    factoryCertificate.ledger.live.map Lifetimes.Lease.key = dataInputs 2 := by decide +kernel

/-- Gadget-local declarations are checked in addition to the enclosing program's declarations. -/
theorem declared_sites :
    checkGadget.totals = some ⟨.lit 2, .lit 1, .lit 0, .lit 1⟩ ∧
    checkCertificate.ops.all
      (withinDeclarations space.env ⟨.lit 2, .lit 1, .lit 0, .lit 1⟩) = true ∧
    factoryGadget.totals = some ⟨.lit 2, .lit 136, .lit 0, .lit 1⟩ ∧
    factoryCertificate.ops.all
      (withinDeclarations space.env ⟨.lit 2, .lit 136, .lit 0, .lit 1⟩) = true := by decide +kernel

#verify_clean checkCertificate
#verify_clean factoryCertificate
#verify_clean declared_budgets
#verify_clean spans_match_budgets
#verify_clean check_budget_accepted
#verify_clean factory_budget_accepted
#verify_clean check_bounds
#verify_clean factory_bounds
#verify_clean actual_peaks_and_returns
#verify_clean declared_sites

end FormalRV.Examples.FTQVM.GadgetSpec
