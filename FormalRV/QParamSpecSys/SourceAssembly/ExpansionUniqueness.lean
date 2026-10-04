import FormalRV.QParamSpecSys.SourceAssembly.SourceServices
import FormalRV.QParamSpecSys.Materialize.MaterializeDeterminism

/-! A resolved source body has one physical expansion, independently of the caller's active
stack. Both derivations must exist: this theorem never bypasses recursion or scope admission.
No operation list is evaluated or compared by an executable checker.
-/
namespace FormalRV.QParamSpecSys.Materialize
open FormalRV.System.SysProg FormalRV.QEC.Parametric
set_option autoImplicit false

#verify_clean Expands.unique
end FormalRV.QParamSpecSys.Materialize
