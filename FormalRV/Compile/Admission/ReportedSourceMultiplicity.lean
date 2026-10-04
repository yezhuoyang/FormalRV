import FormalRV.Compile.Admission.RecursiveResourceCheck
import FormalRV.Compile.Admission.SelfCallMultiplicity

/-! Bind native recursion reports to the existing source multiplicity proof. Numerical
recurrence checks alone do not establish that the source has at most the reported children.
This adapter reuses `SelfCallMultiplicity` without introducing another compiler or counter. -/
namespace FormalRV.Compile.ReportedSourceMultiplicity

open FormalRV.QParamPPM Instrument
open RecursiveResourceCheck (Report)

structure Certificate (gadgets : PPMGadgetEnv) (report : Report) where
  checked : RecursiveResourceCheck.Certificate report
  gadget : PPMGadget
  found : gadgets.find? (fun g ↦ g.name == report.name) = some gadget
  formals : gadget.params = report.formals
  body : Σ children, SelfCallMultiplicity.Bound report.name gadget.body children
  covered : body.1 ≤ report.children

def check (gadgets : PPMGadgetEnv) (report : Report) : Option (Certificate gadgets report) := do
  let checked ← RecursiveResourceCheck.generate report
  match found : gadgets.find? (fun g ↦ g.name == report.name) with
  | none => none
  | some gadget =>
    if formals : gadget.params = report.formals then do
      let body ← SelfCallMultiplicity.generate report.name gadget.body
      if covered : body.1 ≤ report.children then
        return ⟨checked, gadget, found, formals, body, covered⟩
      else none
    else none

theorem Certificate.immediate (c : Certificate gadgets report) (ctx : Context) :
    SelfCallMultiplicity.visits report.name ctx c.gadget.body ≤ report.children :=
  (c.body.2.sound ctx).trans c.covered

#verify_clean check
#verify_clean Certificate.immediate

end FormalRV.Compile.ReportedSourceMultiplicity
