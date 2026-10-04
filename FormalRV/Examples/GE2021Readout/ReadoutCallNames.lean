import FormalRV.Examples.GE2021Readout.Input
import FormalRV.QParamSpecSys.SourceAssembly.LocalCallCompletion

/-! The readout's call-name boundary depends on parsed source only. Both completion and
opaque caller assembly reuse this fact without importing each other's resource proofs. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutCallNames
open FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 10000

theorem allowed : LocalCallCompletion.usesOnly (fun name ↦ name == "surfaceRound")
    Input.readout.body = true := by decide +kernel

#verify_clean allowed
end FormalRV.Examples.GE2021Readout.ReadoutCallNames
