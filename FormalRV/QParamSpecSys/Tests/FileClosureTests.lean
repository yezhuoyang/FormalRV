import FormalRV.QParamSpecSys.Certificate.VerifiedResources

/-! A parameter witness must cover range endpoints and factory workspace, as well as bases. -/

namespace FormalRV.QParamSpecSys.FileClosureTests

open FormalRV.System.SysProg FormalRV.QEC.Parametric

private def unknownEnd : Site := ⟨.anc, .lit 0, some (.var "hidden"), none⟩
private def fixedSite : Site := ⟨.anc, .lit 0, none, none⟩

theorem qubit_endpoint_is_not_closed :
    opHasVar { kind := .route, qubits := [unknownEnd], startAt := ⟨.lit 0, .ns⟩ } = true := by
  decide +kernel

theorem workspace_endpoint_is_not_closed :
    opHasVar
      { kind := .requestMagic 0, qubits := [fixedSite], work := [unknownEnd]
        startAt := ⟨.lit 0, .ns⟩ } = true := by decide +kernel

theorem workspace_base_is_not_closed :
    opHasVar
      { kind := .requestMagic 0, qubits := [fixedSite]
        work := [⟨.anc, .var "hidden", none, none⟩], startAt := ⟨.lit 0, .ns⟩ } = true := by
  decide +kernel

theorem consumed_endpoint_is_not_closed :
    opHasVar
      { kind := .measure 0, qubits := [fixedSite], consumes := [unknownEnd]
        startAt := ⟨.lit 0, .ns⟩ } = true := by decide +kernel

private def file : FormalRV.QParamSys.Parser.SysFile where
  header := {}
  body := .op
    { kind := .requestMagic 0, qubits := [fixedSite], work := [unknownEnd]
      startAt := ⟨.lit 0, .ns⟩ }
  totals := some ⟨.lit 0, .lit 4, .lit 0, .lit 0⟩

theorem undeclared_workspace_parameter_refused :
    VerifiedResources.parametersDeclared (fun _ => 3) file
      ⟨.lit 0, .lit 4, .lit 0, .lit 0⟩ = false := by decide +kernel

theorem declared_workspace_parameter_accepts :
    VerifiedResources.parametersDeclared (fun _ => 3)
      { file with params := ["hidden"], witness := [("hidden", 3)] }
      ⟨.lit 0, .lit 4, .lit 0, .lit 0⟩ = true := by decide +kernel

#verify_clean qubit_endpoint_is_not_closed
#verify_clean workspace_endpoint_is_not_closed
#verify_clean workspace_base_is_not_closed
#verify_clean consumed_endpoint_is_not_closed
#verify_clean undeclared_workspace_parameter_refused
#verify_clean declared_workspace_parameter_accepts

end FormalRV.QParamSpecSys.FileClosureTests
