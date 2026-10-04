import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.LifetimeInterleaving.Controls
open QParamSpecSys FormalRV.System.SysProg FormalRV.QParamSys.Parser
open SourceOwnership
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

sys_def original from "FormalRV/Examples/LifetimeInterleaving/borrowed_parallel.sysprog"
def timing := (HeaderTiming.read original.header).get (by decide +kernel)
def aliasFile : SysFile := {original with
  body := .seq
    (.call "pulse" [.lit 1] ⟨.lit 0, .ns⟩)
    (.call "pulse" [.lit 1] ⟨.lit 500, .ns⟩)}
def aliasOps := (Materialize.materialize 64 aliasFile.witness aliasFile.gadgets aliasFile.body).get
  (by decide +kernel)

theorem primitive_admission_is_insufficient :
    (Lifetimes.run timing aliasFile.env aliasOps
      (Lifetimes.initial [(.data, 0), (.data, 1)])).isSome = true := by decide +kernel

theorem overlapping_calls_refused : (certify 64 timing aliasFile).isNone = true := by decide +kernel

def loopFile : SysFile := {original with
  body := .forRange "i" (.lit 0) (.lit 2) ⟨.lit 500, .ns⟩
    (.call "pulse" [.lit 1] ⟨.lit 0, .ns⟩)}
def disjointLoop : SysFile := {original with
  body := .forRange "i" (.lit 0) (.lit 2) ⟨.lit 500, .ns⟩
    (.call "pulse" [.var "i"] ⟨.lit 0, .ns⟩)}
theorem loop_alias_refused : (certify 64 timing loopFile).isNone = true := by decide +kernel
theorem loop_disjoint_accepted : (certify 64 timing disjointLoop).isSome = true := by decide +kernel

def nested (body : SysProg) : SysFile := {original with
  gadgets := original.gadgets ++ [⟨"outer", [], ⟨.lit 1500, .ns⟩, body, original.totals⟩]
  body := .call "outer" [] ⟨.lit 0, .ns⟩}
theorem nested_alias_refused : (certify 64 timing (nested aliasFile.body)).isNone = true := by
  decide +kernel
theorem nested_disjoint_accepted : (certify 64 timing (nested original.body)).isSome = true := by
  decide +kernel

def outsideUse : SysFile := {original with
  body := .seq
    (.call "pulse" [.lit 1] ⟨.lit 0, .ns⟩) (.op (aliasOps.get ⟨1, by decide +kernel⟩))}
theorem outside_use_refused : (certify 64 timing outsideUse).isNone = true := by decide +kernel

theorem preceding_release_allowed : compatible ⟨1000, 1000, [(.anc, 0)], false⟩
    ⟨1000, 2100, [(.anc, 0)], true⟩ = true := by decide +kernel
theorem internal_release_refused : compatible ⟨1000, 2100, [(.anc, 0)], true⟩
    ⟨1000, 1000, [(.anc, 0)], false⟩ = false := by decide +kernel
theorem adjacent_calls_allowed : compatible ⟨0, 1000, [(.data, 0)], true⟩
    ⟨1000, 2000, [(.data, 0)], true⟩ = true := by decide +kernel

#verify_clean primitive_admission_is_insufficient
#verify_clean overlapping_calls_refused
#verify_clean loop_alias_refused
#verify_clean loop_disjoint_accepted
#verify_clean nested_alias_refused
#verify_clean nested_disjoint_accepted
#verify_clean outside_use_refused
#verify_clean preceding_release_allowed
#verify_clean internal_release_refused
#verify_clean adjacent_calls_allowed
end FormalRV.Examples.LifetimeInterleaving.Controls
