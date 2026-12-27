import FormalRV.Compile.Execution.EncodedExecution

/-!
# Producer equalities for explicitly checked execution certificates

An explicitly checked certificate is accepted by its executable producer when that producer receives the
same witness. This module states these lemmas (`checked_certify`, `rank_certify`, `ranked_certify`,
`encoded_certify`, `encoded_check`), which reuse component proofs instead of repeatedly reducing large
raw-file certifier computations. They do not assert acceptance without a certificate.
-/

namespace FormalRV.Compile.ExecutionCertification

open FormalRV.QParamQEC.Syntax (SourceFile File)
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement)

variable {source : SourceFile} {target : File} {environment : Environment}
  {width logicalWidth : Nat} {place : Placement} {inventory : List GroundFactor}
  {loopBudget callFuel syntaxBudget : Nat}

theorem checked_certify
    (c : CheckedExecution.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget) :
    CheckedExecution.certify source target environment width place inventory
      loopBudget callFuel syntaxBudget = .ok c := by
  cases c with
  | mk code hc body hs shape instructions he matched operators =>
      simp only [CheckedExecution.certify, shape, dite_true]
      split
      next actual hdecl =>
        have hcode : actual = code := by simpa [hc] using! hdecl.symm
        subst actual
        split
        next hnone => simp [hs] at hnone
        next actual hbody =>
          have hb : actual = body := by simpa [hs] using! hbody.symm
          subst actual
          split
          next message herror => simp [he] at herror
          next actual hexp =>
            have hi : actual = instructions := by simpa [he] using! hexp.symm
            subst actual
            simp only [matched, operators, dite_true]
            rfl
      next hnot => exact False.elim (hnot code hc)

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem rank_certify (c : CodeRankCertificate.Certificate code) :
    CodeRankCertificate.certify code c.witness = some c := by
  cases c with
  | mk witness accepted => simp only [CodeRankCertificate.certify, accepted, dite_true]

theorem ranked_certify
    (c : RankedExecution.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (producer : RankedExecution.WitnessProducer)
    (hp : producer c.execution.code = some c.rank.witness) :
    RankedExecution.certify source target environment width place inventory producer
      loopBudget callFuel syntaxBudget = .ok c := by
  simp only [RankedExecution.certify, checked_certify c.execution, bind, Except.bind, hp,
    rank_certify c.rank]
  rfl

theorem encoded_certify
    (c : EncodedExecution.Certificate source target environment width logicalWidth place inventory
      loopBudget callFuel syntaxBudget)
    (producer : RankedExecution.WitnessProducer)
    (hp : producer c.ranked.execution.code = some c.ranked.rank.witness) :
    EncodedExecution.certify source target environment width logicalWidth place inventory producer
      c.encoding.witness loopBudget callFuel syntaxBudget = .ok c := by
  simp only [EncodedExecution.certify, ranked_certify c.ranked producer hp, bind, Except.bind,
    c.encoding.accepted, dite_true]
  rfl

theorem encoded_check
    (c : EncodedExecution.Certificate source target environment width logicalWidth place inventory
      loopBudget callFuel syntaxBudget)
    (producer : RankedExecution.WitnessProducer)
    (hp : producer c.ranked.execution.code = some c.ranked.rank.witness) :
    EncodedExecution.check source target environment width logicalWidth place inventory producer
      c.encoding.witness loopBudget callFuel syntaxBudget = true := by
  rw [EncodedExecution.check, encoded_certify c producer hp]

#verify_clean checked_certify
#verify_clean rank_certify
#verify_clean ranked_certify
#verify_clean encoded_certify
#verify_clean encoded_check

end FormalRV.Compile.ExecutionCertification
