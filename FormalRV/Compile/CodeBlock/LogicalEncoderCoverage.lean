import FormalRV.Compile.CodeBlock.LogicalEncoderActions

/-!
# Assembling the signed logical encoder generator

This module assembles the declaration-derived candidate laws into the actual generator:
`generate_complete_of_full_projector` proves coverage under the premise `FullProjector`.
Full-projector completeness is the premise of this intermediate composition theorem;
`LogicalEncoderComplete` discharges it from binary rank and proves universal coverage.
-/

namespace FormalRV.Compile.LogicalEncoderCoverage

open FormalRV.QParamQEC.Syntax CodeInterpretation CodeRankCertificate LogicalEncoderSearch
open LogicalEncoderCandidate LogicalEncoderGram LogicalEncoderActions

/-- The completeness equation uses the actual generated amplitudes and sparse projector.
This is a proof obligation, not a new acceptance rule or a restriction of the supported codes. -/
def FullProjector (code : CodeBlock) : Prop :=
  ∀ seed, 0 < (candidate code seed).normSquared →
    ExactMatrixCompleteness.check code (candidate code seed) = true

/-- All other certifier premises are derived from the declaration. No encoder receipt,
normalization, seed, rank witness, or logical-action equation is supplied by the caller. -/
theorem generate_complete_of_full_projector (code : CodeBlock)
    (hc : checkCode code = true) (hs : SignedConsistent code)
    (hr : Module.finrank (ZMod 2) (stabilizerSpan code) + code.k = code.n)
    (hp : FullProjector code) : (generate code).isOk = true := by
  obtain ⟨seed, hn⟩ := positive_candidate_exists code hc hs
  have hsearch := (CodeRankSearch.search_complete code (code.n - code.k)).mpr (by omega)
  let rank := (CodeRankSearch.search code (code.n - code.k)).get hsearch
  have he : ExactMatrixEncoder.check (candidate code seed) = true := by
    simp [ExactMatrixEncoder.check, hn, candidate_gram code hc seed]
  let receipt : CertifiedCodeBlock.Certificate code :=
    { checked := hc
      rankWitness := rank.val
      rankValid := rank.property.1
      rankCount := by have := rank.property.2; omega
      encoding := ⟨⟨candidate code seed, he⟩, candidate_stabilizers code hc seed, hp seed hn⟩
      logical := candidate_logical_check code hc seed }
  exact generate_complete_of_receipt receipt seed rfl

#verify_clean generate_complete_of_full_projector

end FormalRV.Compile.LogicalEncoderCoverage
