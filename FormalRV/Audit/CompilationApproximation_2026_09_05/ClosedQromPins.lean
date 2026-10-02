import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromData
import FormalRV.QParamSpecPPM.ClosedProductionSemantics

/-! Cached actual compilation stages for one non-base QROM invocation. Kernel checks below
validate every reflected syntax result against the compiler and independently parsed target. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromGenerated

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open ClosedQromData

def args : List GExpr := lookup_source.params.map fun p ↦
  if p == "d" then .lit 1 else .var p

def source : Circ := .call lookup_source.name args MapExpr.idM
def target : QParamPPMAST := .call lookup_target.name args MapExpr.idM

def context (dim W : Nat) (ae : ArrEnv) : Context :=
  ⟨[lookup_source], [cached_compiler], cached_compilerGs,
    Synthesis.truncate, 512, ae, dim, W+4, W+4+500*(W+1),
    .lit (W+4), .lit (W+4+100*(W+1)), .lit (W+4+500*(W+1))⟩

def parameters (W : Nat) : VarEnv :=
  [("W", W), ("addrBase", 0), ("ancBase", 1), ("posBase", 2), ("posStride", 1),
    ("segLen", W), ("segStride", 0), ("ctlW", W+2), ("base", 0), ("tOff", 0), ("cb", W+3)]

theorem compiler_body : Circ.toQParamPPMAST lookup_source.body =
    some cached_compiler.body := by decide +kernel

theorem compiler_library : Synthesis.resolveGadgets Synthesis.truncate [cached_compiler] =
    some cached_compilerGs := by rfl

theorem compiler_scope : ClosedBranchScoping.inlineAt cached_compilerGs 512 (.lit 0) [] target =
    some (cached_sourceOut, cached_sourceNext, cached_sourceMap) := by decide +kernel

theorem target_library : Synthesis.resolveGadgets Synthesis.truncate [lookup_target] =
    some cached_targetGs := by rfl

theorem target_scope : ClosedBranchScoping.inlineCallsScoped cached_targetGs 512 target =
    some (cached_targetOut, cached_targetWidth) := by decide +kernel

def compiled (dim W : Nat) (ae : ArrEnv) :
    ClosedProductionCompile.At (context dim W ae) (.lit 0) source :=
  ⟨target, by rfl, target, by rfl,
    cached_sourceOut, cached_sourceNext, cached_sourceMap, compiler_scope⟩

def staged (dim W : Nat) (ae : ArrEnv) :
    ClosedProductionCompile.Stage (context dim W ae) [lookup_target] target :=
  ⟨cached_targetGs, target, cached_targetOut, cached_targetWidth,
    target_library, by rfl, target_scope⟩

#verify_clean compiler_body
#verify_clean compiler_library
#verify_clean compiler_scope
#verify_clean target_library
#verify_clean target_scope
#verify_clean compiled
#verify_clean staged

end FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromGenerated
