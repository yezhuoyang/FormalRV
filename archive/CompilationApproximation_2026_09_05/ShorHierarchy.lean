import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCitedCompile

/-! Pin the controlled declaration frontier without expanding any callee body. These syntax
facts describe the certificate worklist; they do not assert a quantum compilation contract. -/

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorHierarchy

open FormalRV.QParamPPM FormalRV.QParamSpecPPM

def controlled : PPMGadgetEnv :=
  ShorCompileStages.resolvedGs.filter fun g ↦ g.name.startsWith "!ctl!"

def leaves : List String :=
  (controlled.filter fun g ↦ (ShorCitedCompile.calls g.body).isEmpty).map (·.name)

theorem declaration_count : controlled.length = 21 := by qppm_kernel_rfl

theorem leaf_names : leaves =
    ["!ctl!MAJinv", "!ctl!prepConst", "!ctl!UMA", "!ctl!MAJ", "!ctl!prepMasked",
      "!ctl!qubitSwap"] := by
  qppm_kernel_rfl

theorem children_present :
    controlled.all (fun g ↦ (ShorCitedCompile.calls g.body).all
      (fun name ↦ controlled.any (fun child ↦ child.name == name))) = true := by
  qppm_kernel_rfl

theorem leaf_sizes :
    (controlled.filter fun g ↦ (ShorCitedCompile.calls g.body).isEmpty).map
      (fun g ↦ (g.name, ShorCitedCompile.nodes g.body)) =
    [("!ctl!MAJinv", 1207), ("!ctl!prepConst", 42), ("!ctl!UMA", 1207),
      ("!ctl!MAJ", 1207), ("!ctl!prepMasked", 248), ("!ctl!qubitSwap", 715)] := by
  qppm_kernel_rfl

#verify_clean declaration_count
#verify_clean leaf_names
#verify_clean children_present
#verify_clean leaf_sizes

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorHierarchy
