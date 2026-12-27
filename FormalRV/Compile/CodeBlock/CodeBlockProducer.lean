import FormalRV.Compile.CodeBlock.CertifiedCodeBlock
import FormalRV.Compile.Code.CodeRankSearch

/-! Local certification with rank data generated from the declaration. Signed amplitudes are
still supplied and checked; this stage does not claim automatic encoder or layout coverage. -/
namespace FormalRV.Compile.CodeBlockProducer

open FormalRV.QParamQEC.Syntax CertifiedCodeBlock

def withAmplitudes (code : CodeBlock) (w : Amplitudes code) :
    Except String (Certificate code) :=
  match CodeRankSearch.search code (code.n - code.k) with
  | none => .error "code certificate: declared logical count disagrees with binary rank"
  | some r => certify code r.val w

def fromSeeds (code : CodeBlock) (normSquared : Nat)
    (seeds : Fin (2 ^ code.k) → Fin (2 ^ code.n)) : Except String (Certificate code) :=
  withAmplitudes code (ExactMatrixCompleteness.projected code normSquared seeds)

variable {code : CodeBlock}

/-- Removing the manually supplied rank witness loses no previously certifiable local block. -/
theorem withAmplitudes_complete (c : Certificate code) :
    (withAmplitudes code c.encoding.encoder.witness).isOk = true := by
  have hn := c.rank.rank_correct
  have hr : Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) =
      code.n - code.k := by omega
  have hs := (CodeRankSearch.search_complete code (code.n - code.k)).mpr hr
  unfold withAmplitudes
  split
  · rename_i h
    simp [h] at hs
  · rename_i r h
    have hc : r.val.rank + code.k = code.n := by
      have he := r.property.2
      omega
    simp [CertifiedCodeBlock.certify, c.checked, r.property.1, hc,
      c.encoding.encoder.accepted, c.encoding.stabilizers, c.encoding.complete, c.logical]
    rfl

#verify_clean withAmplitudes
#verify_clean fromSeeds
#verify_clean withAmplitudes_complete

end FormalRV.Compile.CodeBlockProducer
