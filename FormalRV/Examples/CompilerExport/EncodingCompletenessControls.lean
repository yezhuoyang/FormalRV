import FormalRV.Compile.Code.EncodingCompleteness
import FormalRV.Examples.CompilerExport.CodeRankControls

/-! Small complete encoders and a strict invariant subspace that the completeness check refuses. -/

namespace FormalRV.Examples.CompilerExport.EncodingCompletenessControls

open FormalRV.QParamQEC.Syntax
open FormalRV.Compile
open ExactCodeEncoder
open scoped Matrix

def surface1 : CodeBlock :=
  { name := "Surface1", n := 1, k := 1, d := 1, stabs := []
    logX := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0])], logZ := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0])] }

def surface1Orbit : Witness surface1 where
  orbitCount := 1
  address sl := sl.2

theorem surface1_encoder_checked : surface1Orbit.check = true := by decide +kernel
def surface1Encoder : ExactCodeEncoder.Certificate surface1 :=
  ⟨surface1Orbit, surface1_encoder_checked⟩

theorem surface1_complete_checked : EncodingCompleteness.check surface1Encoder = true := by
  decide +kernel
def surface1Complete : EncodingCompleteness.Certificate surface1 :=
  ⟨surface1Encoder, surface1_complete_checked⟩

/-- These signed products include `YY * XX = -ZZ`; the check retains that phase. -/
def bell : CodeBlock :=
  { name := "SignedBell", n := 2, k := 0, d := 1
    stabs := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .y [0, 1]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 1])], logX := [], logZ := [] }

def bellOrbit : Witness bell where
  orbitCount := 2
  address sl := ⟨if sl.1.val = 0 then 1 else 2, by split <;> decide⟩

theorem bell_encoder_checked : bellOrbit.check = true := by decide +kernel
def bellEncoder : ExactCodeEncoder.Certificate bell := ⟨bellOrbit, bell_encoder_checked⟩

theorem bell_complete_checked : EncodingCompleteness.check bellEncoder = true := by decide +kernel
def bellComplete : EncodingCompleteness.Certificate bell := ⟨bellEncoder, bell_complete_checked⟩

theorem bell_full_codespace (v : Fin (2 ^ bell.n) → ℂ) :
    (∃ logical, bellEncoder.matrix *ᵥ logical = v) ↔ EncodingCompleteness.Codespace bell v :=
  bellComplete.range_iff v

def strictOrbit : Witness CodeRankControls.underdeclared where
  orbitCount := 1
  address sl := ⟨sl.2.val, by
    have hi : sl.2.val < 2 := sl.2.isLt
    change sl.2.val < 4
    omega⟩

theorem strict_subspace_encoder_checked : strictOrbit.check = true := by decide +kernel
def strictEncoder : ExactCodeEncoder.Certificate CodeRankControls.underdeclared :=
  ⟨strictOrbit, strict_subspace_encoder_checked⟩

/-- An invariant isometry with valid logical action can still omit half the declared codespace. -/
theorem strict_subspace_refused : EncodingCompleteness.check strictEncoder = false := by
  decide +kernel

#verify_clean surface1_encoder_checked
#verify_clean surface1_complete_checked
#verify_clean bell_encoder_checked
#verify_clean bell_complete_checked
#verify_clean bell_full_codespace
#verify_clean strict_subspace_encoder_checked
#verify_clean strict_subspace_refused

end FormalRV.Examples.CompilerExport.EncodingCompletenessControls
