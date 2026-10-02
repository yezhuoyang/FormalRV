import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromData
import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupRetainedResources
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceCallFacts

/-! The actual coherent wrapper, root program, and their complete parsed libraries.
Parameter pins retain the frontend's translation from logical to physical record addresses. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerData

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters ClosedQromData

production_unit coherent from "FormalRV/Examples/Lookup/Lookup.prog"
  to "FormalRV/Examples/Lookup/Lookup.qppm" for "unaryQROMCoh"
prog_def root from "FormalRV/Examples/Lookup/Lookup.prog"
prog_env parsedSources from "FormalRV/Examples/Lookup/Lookup.prog"

def sources : GadgetEnv := parsedSources
def targets : PPMGadgetEnv := LookupRetainedResources.program.file.gadgets
def rootTarget : QParamPPMAST := LookupRetainedResources.program.body

def args (p : Parameters) : List GExpr :=
  [p.depth.1,p.width.1,p.addr.1,p.anc.1,p.pos.1,p.stride.1,p.ctl.1,
    p.tableBase.1,p.tableOff.1,p.cb.1]

def segment (p : Parameters) : Parameters :=
  { p with segLen := p.width, segStride := .lit 0 }

def rootParameters (p : Parameters) : Parameters :=
  { segment p with tableBase := .lit 0, tableOff := .lit 0, cb := .add p.ctl (.lit 1) }

theorem source_lookup : sources.find lookup_source.name = some lookup_source := by
  qppm_kernel_rfl
theorem source_coherent : sources.find coherent_source.name = some coherent_source := by
  qppm_kernel_rfl
theorem target_lookup : targets.find? (fun g ↦ g.name == lookup_target.name) =
    some lookup_target := by qppm_kernel_rfl
theorem target_coherent : targets.find? (fun g ↦ g.name == coherent_target.name) =
    some coherent_target := by qppm_kernel_rfl

theorem source_body (p : Parameters) : ScopedCallBoundary.sourceBody coherent_source (args p) =
    .call lookup_source.name (segment p).args MapExpr.idM := by qppm_kernel_rfl

theorem target_body (p : Parameters) : coherent_target.body.substEWithAvoid []
    (coherent_target.params.zip (args p)) =
      .call lookup_target.name (segment p).args MapExpr.idM := by qppm_kernel_rfl

theorem avoids_checked (p : Parameters) : SourceScopedSubstitution.avoidsCheck
    (coherent_source.params.zip (args p)) coherent_source.body = true := by
  have hn : coherent_source.body.loopBinders = [] := by qppm_kernel_rfl
  simp [SourceScopedSubstitution.avoidsCheck,hn]

theorem forward (gs : GadgetEnv) (h : gs.find lookup_source.name = some lookup_source) :
    SourceScopedSubstitution.forwardCalls gs coherent_source.body = true := by
  change (true && true && (gs.find lookup_source.name).isSome) = true
  rw [h]
  rfl

theorem compiled_coherent : Circ.toQParamPPMAST coherent_source.body =
    some coherent_target.body := by qppm_kernel_rfl

theorem root_source (p : Parameters) : root.substE p.sigma =
    .seq (.X p.ctl.1) (.call coherent_source.name (args (rootParameters p)) MapExpr.idM) := by
  qppm_kernel_rfl

theorem root_target (p : Parameters) : rootTarget.substEWithAvoid [] p.sigma =
    .app (.frameP [⟨p.ctl.1,.x,.q⟩])
      (.call coherent_target.name (args (rootParameters p)) MapExpr.idM) := by qppm_kernel_rfl

theorem root_shape : root = .seq (.X (.var "ctlW"))
    (.call coherent_source.name [.var "d",.var "W",.var "addrBase",.var "ancBase",
      .var "posBase",.var "posStride",.var "ctlW",.lit 0,.lit 0,
      .add (.var "ctlW") (.lit 1)] MapExpr.idM) := by qppm_kernel_rfl

theorem compiled_root (p : Parameters) : Circ.toQParamPPMAST (root.substE p.sigma) =
    some (rootTarget.substEWithAvoid [] p.sigma) := by qppm_kernel_rfl

#verify_clean source_lookup
#verify_clean source_coherent
#verify_clean target_lookup
#verify_clean target_coherent
#verify_clean source_body
#verify_clean target_body
#verify_clean avoids_checked
#verify_clean forward
#verify_clean compiled_coherent
#verify_clean root_source
#verify_clean root_target
#verify_clean root_shape
#verify_clean compiled_root

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerData
