import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.QParamSpec.QParamBinding
import FormalRV.QParamSpec.Basis.Rail

/-!
# Actual specification boundaries in the Gidney2025 chain

These statements read the source directly. The Fourier measurement has an outcome clause
but no quantum postcondition. The reduction step now explicitly initializes its two work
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

qparmspec_def qftSpec from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
  for "gQftMeasure"
qparmspec_def stepSpec from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
  for "gLoop2Step"

theorem qft_has_no_quantum_post : qftSpec.ensures = none := rfl

/-- An outcome-only source row cannot be used as a quantum Hoare postcondition. -/
theorem qft_block_requires_empty_input (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (h : BlockAt qftSpec de fuel c dim C) :
    ¬ ∃ ρ, AssertionHolds de fuel c dim qftSpec.assumes ρ := by
  rintro ⟨ρ, hp⟩
  have hout := h ρ hp
  simp [AssertionHolds, postHolds, qft_has_no_quantum_post] at hout

/-- The parsed source explicitly initializes two work rails alongside the data factor. -/
theorem step_initializes_two_work_rails :
    ∃ operand helper data : Band,
      stepSpec.assumes = some { ket := .w (.tensor
        (.tensor (.ketConst false operand) (.ketConst false helper))
        (.ketE (.var "x") data)) } := ⟨_, _, _, rfl⟩

/-- The parsed input clause contains no explicit classical initialization equation. -/
theorem step_input_has_no_classical_initialization :
    stepSpec.assumes.map (·.creg) = some [] := rfl

end FormalRV.Audit.Gidney2025.HoareRequirements
