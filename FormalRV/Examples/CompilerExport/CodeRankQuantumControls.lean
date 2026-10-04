import FormalRV.Compile.Code.CodeRankQuantum
import FormalRV.Examples.CompilerExport.CodeRankControls
import FormalRV.Examples.CompilerExport.EncodingControls

/-! Sign consistency can be proved from checked encoders, without enumerating dependencies. -/

namespace FormalRV.Examples.CompilerExport.CodeRankQuantumControls

open FormalRV.Compile
open CodeInterpretation CodeRankCertificate CodeRankQuantum
open CodeRankControls EncodingControls

def steaneFromEncoder : Certificate steane :=
  rankCertificateOfEncoder steaneEncoder steaneWitness (by decide) (by decide)

def lp2FromEncoder : Certificate lp2 :=
  rankCertificateOfEncoder lp2Encoder lp2Witness (by decide) (by decide)

theorem steane_encoder_proves_signed_consistency : SignedConsistent steane :=
  steaneFromEncoder.signed_consistent

theorem lp2_encoder_proves_signed_consistency : SignedConsistent lp2 :=
  lp2FromEncoder.signed_consistent

theorem steane_encoder_proves_rank :
    Module.finrank (ZMod 2) (stabilizerSpan steane) + steane.k = steane.n :=
  steaneFromEncoder.rank_correct

theorem lp2_encoder_proves_rank :
    Module.finrank (ZMod 2) (stabilizerSpan lp2) + lp2.k = lp2.n :=
  lp2FromEncoder.rank_correct

/-- No alternate orbit table can hide the negative identity dependency. -/
theorem inconsistent_has_no_encoder (e : ExactCodeEncoder.Certificate inconsistent) : False :=
  inconsistent_no_certificate (rankCertificateOfEncoder e inconsistentWitness
    inconsistent_binary_witness_valid (by decide))

#verify_clean steane_encoder_proves_signed_consistency
#verify_clean lp2_encoder_proves_signed_consistency
#verify_clean steane_encoder_proves_rank
#verify_clean lp2_encoder_proves_rank
#verify_clean inconsistent_has_no_encoder

end FormalRV.Examples.CompilerExport.CodeRankQuantumControls
