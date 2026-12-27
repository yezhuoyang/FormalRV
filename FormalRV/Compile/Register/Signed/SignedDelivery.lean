import FormalRV.Compile.Preparation.CanonicalDelivery
import FormalRV.Compile.CodeBlock.LogicalEncoderComplete

/-!
# Ideal signed resource delivery from the general encoder producer

This module defines ideal resource delivery from the general signed encoder producer. The one-port
encoder `onePort` retains complex amplitudes (`onePort_isometry`, `onePort_stabilizer`); CCZ occupies
three separate blocks and keeps its entangled ket in `encoder` (`encoder_isometry`). `generate` builds a
delivery `Certificate` for every valid declared code and emitted band with no supplied encoder or seed
(`generate_complete`), and its `Certificate.carrier` satisfies `Certificate.isometry`,
`Certificate.normalized`, `Certificate.trace` and `Certificate.port_bits`.
-/

namespace FormalRV.Compile.SignedDelivery

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open PreparationExecution PreparationTensor
open CanonicalDelivery (physicalCard)
open scoped Matrix BigOperators

variable {code : CodeBlock}

noncomputable def onePort (e : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k) :
    Matrix (Fin (2 ^ code.n)) (Fin 2) ℂ := e.block.matrix.submatrix id (CanonicalDelivery.slot hk)

theorem onePort_isometry (e : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k) :
    (onePort e hk).conjTranspose * onePort e hk = 1 := by
  change e.block.matrix.conjTranspose.submatrix (CanonicalDelivery.slot hk) (Equiv.refl _) *
    e.block.matrix.submatrix (Equiv.refl _) (CanonicalDelivery.slot hk) = 1
  rw [Matrix.submatrix_mul_equiv, e.block.isometry]
  ext i j
  simp [Matrix.one_apply, (CanonicalDelivery.slot hk).injective.eq_iff]

theorem onePort_stabilizer (e : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k)
    (op : CodeOper) (hop : op ∈ code.stabs) :
    SignedPauliMatrix.signedMatrix code.n (CodeInterpretation.denseOper code.n op) *
      onePort e hk = onePort e hk := by
  have h := congrArg (fun M ↦ M.submatrix id (CanonicalDelivery.slot hk))
    (e.encoding.stabilizer op hop)
  simpa only [onePort, ← Matrix.submatrix_mul_equiv _ _ id (Equiv.refl _)
    (CanonicalDelivery.slot hk), Equiv.refl_apply, Matrix.submatrix_id_id] using! h

noncomputable def encoder (e : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k) :
    (species : MagicSpecies) →
      Matrix (Fin (physicalCard code.n species)) (Fin (2 ^ arity species)) ℂ
  | .tState | .yState => onePort e hk
  | .cczState => triple (onePort e hk)

theorem encoder_isometry (e : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k)
    (species : MagicSpecies) : (encoder e hk species).conjTranspose * encoder e hk species = 1 := by
  cases species with
  | tState | yState => exact onePort_isometry e hk
  | cczState => exact triple_isometry _ (onePort_isometry e hk)

structure Certificate (code : CodeBlock) (width familyOffset : Nat) (species : MagicSpecies)
    (band : TargetExecution.Pair) where
  block : CertifiedCodeBlock.Certificate code
  layout : CanonicalDelivery.Certificate code width familyOffset species band

def generate (code : CodeBlock) (width familyOffset : Nat) (species : MagicSpecies)
    (band : TargetExecution.Pair) :
    Except String (Certificate code width familyOffset species band) := do
  let block ← LogicalEncoderSearch.generate code
  let some layout := CanonicalDelivery.certify code width familyOffset species band
    | throw "signed delivery: invalid emitted resource band or physical bounds"
  return ⟨block, layout⟩

noncomputable def Certificate.carrier
    (c : Certificate code width familyOffset species band) : Carrier (Fin (2 ^ width)) species where
  spectators :=
    2 ^ (width - CanonicalDelivery.start code familyOffset band - code.n * arity species) *
      2 ^ CanonicalDelivery.start code familyOffset band
  physical := physicalCard code.n species
  partition :=
    (CanonicalPreparation.partition width (CanonicalDelivery.start code familyOffset band)
      (code.n * arity species) c.layout.valid.2.2.2).trans
      (Equiv.prodCongr (Equiv.refl _) (finCongr (CanonicalDelivery.physicalCard_eq code.n species)))
  encoder := encoder c.block c.layout.valid.2.1 species

theorem Certificate.isometry (c : Certificate code width familyOffset species band) :
    c.carrier.encoder.conjTranspose * c.carrier.encoder = 1 :=
  encoder_isometry c.block c.layout.valid.2.1 species

theorem Certificate.normalized (c : Certificate code width familyOffset species band) :
    ∑ i, c.carrier.prepared i * star (c.carrier.prepared i) = 1 :=
  PreparationStates.encoded_normalized _ c.isometry _ (PreparationStates.ket_normalized species)

/-- Delivery preserves trace for every input operator, including entangled discarded storage. -/
theorem Certificate.trace (c : Certificate code width familyOffset species band)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Matrix.trace (c.carrier.targetChannel ρ) = Matrix.trace ρ :=
  PreparationTrace.carrier_trace _ c.isometry ρ

theorem Certificate.port_bits (c : Certificate code width familyOffset species band)
    (i : Fin (2 ^ width)) :
    (c.carrier.partition i).2.val =
      (i.val % (2 ^ (code.n * arity species) *
        2 ^ CanonicalDelivery.start code familyOffset band)) /
          2 ^ CanonicalDelivery.start code familyOffset band := rfl

/-- No supplied encoder or seed is required for any valid declared code and emitted band. -/
theorem generate_complete (code : CodeBlock) (width familyOffset : Nat) (species : MagicSpecies)
    (band : TargetExecution.Pair) (hc : CodeInterpretation.checkCode code = true)
    (hs : CodeRankCertificate.SignedConsistent code)
    (hr : Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n)
    (hl : CanonicalDelivery.Valid code width familyOffset species band) :
    (generate code width familyOffset species band).isOk = true := by
  have he := LogicalEncoderComplete.generate_complete code hc hs hr
  cases hg : LogicalEncoderSearch.generate code with
  | error err =>
      rw [hg] at he
      exact False.elim (Bool.false_ne_true he)
  | ok block =>
      simp [generate, hg, CanonicalDelivery.certify, CanonicalDelivery.check, hl,
        Except.isOk, Except.toBool]

#verify_clean onePort_isometry
#verify_clean onePort_stabilizer
#verify_clean encoder_isometry
#verify_clean generate
#verify_clean Certificate.isometry
#verify_clean Certificate.normalized
#verify_clean Certificate.trace
#verify_clean Certificate.port_bits
#verify_clean generate_complete

end FormalRV.Compile.SignedDelivery
