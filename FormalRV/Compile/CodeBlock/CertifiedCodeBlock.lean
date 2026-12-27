import FormalRV.Compile.CodeBlock.BlockEncoding
import FormalRV.Compile.Code.CodeRankQuantum

/-!
# Executable local code certification

This module certifies a local code block executably. Data-only Gaussian `Amplitudes` and a binary rank
witness are checked against the actual code declaration and the canonical logical X/Y/Z operators
(`logicalCheck`, `certify`, `fromSeeds`). Every accepted `Certificate` supplies complete block evidence
(`Certificate.block`, `Certificate.rank`): `Certificate.sound` gives the encoder isometry, the rank equation
`rank + k = n` and signed consistency, and `Certificate.logical_action` the logical actions. No quantum
equality is trusted from OCaml. The producer is separate from the seed and rank witness search.
-/

namespace FormalRV.Compile.CertifiedCodeBlock

open FormalRV.QParamQEC.Syntax FormalRV.PPM.Prog
open CodeInterpretation ExactCodeEncoder

abbrev Amplitudes (code : CodeBlock) :=
  ExactMatrixEncoder.Witness (Fin (2 ^ code.n)) (Fin (2 ^ code.k))

def logicalCheck (code : CodeBlock) (w : Amplitudes code) : Bool :=
  ([.x, .y, .z] : List PKind).all fun kind ↦ (List.finRange code.k).all fun i ↦
    match selectedLogical code kind i.val with
    | none => false
    | some p => decide
        (exactSigned code.n p * w.amplitudes =
          w.amplitudes * exactSigned code.k (logicalWord code.k kind i.val))

structure Certificate (code : CodeBlock) where
  checked : checkCode code = true
  rankWitness : CodeRankCertificate.Witness code
  rankValid : rankWitness.Valid
  rankCount : rankWitness.rank + code.k = code.n
  encoding : ExactMatrixCompleteness.Certificate code
  logical : logicalCheck code encoding.encoder.witness = true

def certify (code : CodeBlock) (rank : CodeRankCertificate.Witness code)
    (w : Amplitudes code) : Except String (Certificate code) := do
  if hc : checkCode code = true then
    if hr : rank.Valid ∧ rank.rank + code.k = code.n then
      if he : ExactMatrixEncoder.check w = true then
        if hs : code.stabs.all (fun op ↦ decide
            (exactSigned code.n (denseOper code.n op) * w.amplitudes = w.amplitudes)) = true then
          if hp : ExactMatrixCompleteness.check code w = true then
            if hl : logicalCheck code w = true then
              return ⟨hc, rank, hr.1, hr.2, ⟨⟨w, he⟩, hs, hp⟩, hl⟩
            else throw "code certificate: logical Pauli/numbering mismatch"
          else throw "code certificate: encoder does not fill declared codespace"
        else throw "code certificate: signed stabilizer mismatch"
      else throw "code certificate: encoder normalization/orthogonality mismatch"
    else throw "code certificate: invalid binary rank witness or logical count"
  else throw "code certificate: invalid declared code"

/-- Candidate amplitudes are computed from declared rows; every subsequent law is checked. -/
def fromSeeds (code : CodeBlock) (rank : CodeRankCertificate.Witness code)
    (normSquared : Nat) (seeds : Fin (2 ^ code.k) → Fin (2 ^ code.n)) :
    Except String (Certificate code) :=
  certify code rank (ExactMatrixCompleteness.projected code normSquared seeds)

variable {code : CodeBlock}

noncomputable def Certificate.block (c : Certificate code) := BlockEncoding.ofExact c.encoding

/-- A nonzero checked encoder discharges dependency signs without enumerating all subsets. -/
def Certificate.rank (c : Certificate code) : CodeRankCertificate.Certificate code :=
  CodeRankCertificate.Certificate.ofProof c.rankWitness c.checked c.rankValid c.rankCount (by
    haveI : Nonempty (Fin (2 ^ code.k)) := ⟨⟨0, by positivity⟩⟩
    apply CodeRankQuantum.signed_consistent_of_isometry code c.encoding.encoder.matrix
      c.encoding.encoder.isometry
    intro i
    exact c.encoding.stabilizer code.stabs[i] (List.getElem_mem i.isLt))

theorem Certificate.logical_action (c : Certificate code) (kind : PKind) (i : Fin code.k) :
    ∃ p, selectedLogical code kind i.val = some p ∧
      SignedPauliMatrix.signedMatrix code.n p * c.block.matrix =
        c.block.matrix * SignedPauliMatrix.signedMatrix code.k (logicalWord code.k kind i.val) := by
  have hk := List.all_eq_true.mp c.logical kind (by cases kind <;> simp)
  have hi := List.all_eq_true.mp hk i (List.mem_finRange i)
  cases hp : selectedLogical code kind i.val with
  | none => simp [hp] at hi
  | some p =>
      have he := of_decide_eq_true (show decide _ = true from by simpa [hp] using! hi)
      refine ⟨p, rfl, ?_⟩
      exact (by simpa only [exactSigned_correct] using!
        ExactMatrixEncoder.intertwines c.encoding.encoder.witness _ _ he)

theorem Certificate.sound (c : Certificate code) :
    c.block.matrix.conjTranspose * c.block.matrix = 1 ∧
    Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n ∧
    CodeRankCertificate.SignedConsistent code :=
  ⟨c.block.isometry, c.rank.rank_correct, c.rank.signed_consistent⟩

/-- A receipt can be replayed by the executable producer on its data-only witnesses. -/
theorem Certificate.accepted (c : Certificate code) :
    (certify code c.rankWitness c.encoding.encoder.witness).isOk = true := by
  simp [certify, c.checked, c.rankValid, c.rankCount, c.encoding.encoder.accepted,
    c.encoding.stabilizers, c.encoding.complete, c.logical]
  rfl

#verify_clean certify
#verify_clean fromSeeds
#verify_clean Certificate.rank
#verify_clean Certificate.logical_action
#verify_clean Certificate.sound
#verify_clean Certificate.accepted

end FormalRV.Compile.CertifiedCodeBlock
