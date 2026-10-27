import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaRunway
import FormalRV.QParamSpec.Hoare.GroundArrays

/-!
# Cain–Xu runway lowering under ambient lookup tables

This module reuses the QCLA runway lowering inside callers that carry lookup tables. `call` is the literal
`qclaRunwayAddC` call; `ground_certificate` and `elaboration_arrays` show that its elaboration at
`cxGadgets` is ground and ignores the array environment, and `parsed_runway` lowers the actual runway call
under arbitrary ambient lookup tables. Only literal-index and source-elaboration transport is needed; the
adder is not reproved.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CainXu2026.HoareRunwayLowering

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare
open SemanticProof

def call (bits sep n lg rb anc : Nat) : Circ :=
  .call "qclaRunwayAddC" [.lit bits, .lit sep, .lit n, .lit lg, .lit rb, .lit anc] .idM

theorem ground_certificate (bits sep n lg rb anc : Nat) :
    groundAfter cxGadgets 25 (call bits sep n lg rb anc) = true := rfl

theorem elaboration_arrays (aenv : ArrEnv) (bits sep n lg rb anc fuel : Nat) (env : VarEnv) :
    elabAt cxGadgets aenv (fuel + 25) env (call bits sep n lg rb anc) =
      elabAt cxGadgets [] (fuel + 25) env (call bits sep n lg rb anc) := rfl

/-- The actual runway call lowers under arbitrary ambient lookup tables. -/
theorem parsed_runway (aenv : ArrEnv) (dim bits sep n lg rb anc fuel : Nat)
    (env venv : VarEnv) :
    (elabAt cxGadgets aenv (fuel + 25) env (call bits sep n lg rb anc)).toBaseCom
      aenv dim venv 0 = some (FormalRV.QParamSpec.BasisRail.gateCom dim
        (runwayCGate bits sep n lg rb anc)) := by
  have h0 := isGround_of_groundAfter cxGadgets [] 25 (call bits sep n lg rb anc)
    (ground_certificate bits sep n lg rb anc) env
  have hg : isGround (elabAt cxGadgets [] (fuel + 25) env (call bits sep n lg rb anc)) =
      true := by
    rw [elab_ge_of_ground cxGadgets [] 25 _ env h0 (fuel + 25) (by omega)]
    exact h0
  rw [elaboration_arrays, ground_toBaseCom_arrays dim aenv [] _ hg]
  exact qclaRunwayAddC_lower dim bits sep n lg rb anc fuel env venv

#verify_clean ground_certificate
#verify_clean elaboration_arrays
#verify_clean parsed_runway

end FormalRV.Audit.CainXu2026.HoareRunwayLowering
