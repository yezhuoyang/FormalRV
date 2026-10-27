import FormalRV.Compile.CodeBlock.EncoderCompletenessFromRank

/-!
# Universal coverage of the signed logical encoder producer

This module proves universal coverage of the signed logical encoder reference producer. All premises concern
the declared code: structural checks, signed consistency and its actual binary stabilizer rank.
`full_projector` discharges the full-projector premise from rank, `generate_complete` concludes coverage,
and `generate_iff` shows the finite generator succeeds exactly on the supported code declarations. No
accepted candidate, supplied witness or full-projector equation remains assumed.
-/

namespace FormalRV.Compile.LogicalEncoderComplete

open FormalRV.QParamQEC.Syntax CodeInterpretation CodeRankCertificate LogicalEncoderSearch
open LogicalEncoderCandidate LogicalEncoderGram

/-- The last full-projector obligation follows from the declared binary rank and count. -/
theorem full_projector (code : CodeBlock) (hc : checkCode code = true)
    (hr : Module.finrank (ZMod 2) (stabilizerSpan code) + code.k = code.n) :
    LogicalEncoderCoverage.FullProjector code := by
  obtain ⟨w, hw, he⟩ := CodeRankSearch.witness_exists code
  intro seed hn
  let e : ExactMatrixEncoder.Certificate (Fin (2 ^ code.n)) (Fin (2 ^ code.k)) :=
    ⟨candidate code seed, by simp [ExactMatrixEncoder.check, hn, candidate_gram code hc seed]⟩
  apply EncoderCompletenessFromRank.exact_complete code hc w hw (by omega) e
  intro op hop
  exact of_decide_eq_true (List.all_eq_true.mp (candidate_stabilizers code hc seed) op hop)

/-- Every checked, signed-consistent declaration with the actual logical count is generated. -/
theorem generate_complete (code : CodeBlock) (hc : checkCode code = true)
    (hs : SignedConsistent code)
    (hr : Module.finrank (ZMod 2) (stabilizerSpan code) + code.k = code.n) :
    (generate code).isOk = true :=
  LogicalEncoderCoverage.generate_complete_of_full_projector code hc hs hr
    (full_projector code hc hr)

/-- The finite generator succeeds exactly on the supported mathematical code declarations. -/
theorem generate_iff (code : CodeBlock) :
    (generate code).isOk = true ↔ checkCode code = true ∧ SignedConsistent code ∧
      Module.finrank (ZMod 2) (stabilizerSpan code) + code.k = code.n := by
  constructor
  · intro h
    cases hg : generate code with
    | error err =>
        rw [hg] at h
        exact False.elim (Bool.false_ne_true h)
    | ok c => exact ⟨c.checked, c.rank.signed_consistent, c.rank.rank_correct⟩
  · rintro ⟨hc, hs, hr⟩
    exact generate_complete code hc hs hr

#verify_clean full_projector
#verify_clean generate_complete
#verify_clean generate_iff

end FormalRV.Compile.LogicalEncoderComplete
