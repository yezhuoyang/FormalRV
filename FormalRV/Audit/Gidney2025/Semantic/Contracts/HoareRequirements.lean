import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.Basis.Rail

/-!
# Actual specification boundaries in the Gidney2025 chain

These statements read the source directly. The Fourier measurement has a coherent measurement-basis
input, a gradient/data postcondition, and a deterministic record clause. The reduction step now explicitly initializes its two work
rails. Fresh record initialization remains an additional state obligation for the loop rule.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.HoareRequirements

open FormalRV.Framework
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail

qparmspec_def qftSpec from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gQftMeasure"
qparmspec_def stepSpec from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gLoop2Step"

/-- The repaired measurement-basis row has both state columns. This pin alone
does not prove that the actual circuit satisfies the row. -/
theorem qft_has_quantum_pre_and_post :
    (∃ a, qftSpec.assumes = some a) ∧ (∃ a, qftSpec.ensures = some a) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- The parsed source explicitly initializes two work rails alongside the data factor — inside
the coherent, spectator-scoped family (★ 2026-09-16: `∀α .` over `Σ z . Σ x`; the spectator
slices, the record band and the top slice surround the three rails). -/
theorem step_initializes_two_work_rails :
    ∃ (zb xb amp : SExpr) (operand helper data : Band) (spect mid recs top : Writer),
      stepSpec.assumes = some { ket := .sum "z" zb (.sum "x" xb (.smul amp (.w
        ((((((spect.tensor (.ketConst false operand)).tensor (.ketE (.var "x") data)).tensor
          (.ketConst false helper)).tensor mid).tensor recs).tensor top)))) } :=
  ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

/-- The parsed input clause contains no explicit classical initialization equation. -/
theorem step_input_has_no_classical_initialization :
    stepSpec.assumes.map (·.creg) = some [] := rfl

end FormalRV.Audit.Gidney2025.HoareRequirements
