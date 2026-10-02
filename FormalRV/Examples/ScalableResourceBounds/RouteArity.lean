import FormalRV.Examples.ScalableResourceBounds.VariableCallDecoder

/-! The preliminary supported-instruction predicate is not final admission. A singleton route
passes that predicate but fails the protocol and the complete physical resource checker. -/
namespace FormalRV.Examples.ScalableResourceBounds.RouteArity
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open VariableCallDecoder
set_option autoImplicit false

def singletonRoute : SysOp :=
  { kind := .route
    qubits := [Site.dataAt (.lit 0)]
    startAt := ⟨.lit 0, .ns⟩ }

theorem preliminary_accepts : VerifiedResources.supported program.env singletonRoute = true := by
  decide +kernel

theorem protocol_rejects :
    (Protocol.check timing program.env [] (.op singletonRoute)).isNone = true := by
  decide +kernel

theorem final_checker_rejects :
    (VerifiedResources.certify timing program.env supply factories 1 (.op singletonRoute)).isNone =
      true := by
  decide +kernel

theorem no_certificate :
    ¬ Nonempty (VerifiedResources.Certificate timing program.env supply factories 1
      (.op singletonRoute)) := by
  rintro ⟨certificate⟩
  have accepted := certificate.protocol
  have rejected := protocol_rejects
  cases Protocol.check timing program.env [] (.op singletonRoute) <;> simp_all

#verify_clean preliminary_accepts
#verify_clean protocol_rejects
#verify_clean final_checker_rejects
#verify_clean no_certificate
end FormalRV.Examples.ScalableResourceBounds.RouteArity
