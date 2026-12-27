import FormalRV.Compile.Preparation.CanonicalPreparation
import FormalRV.Compile.Preparation.PreparationTensor
import FormalRV.Compile.Preparation.PreparationTrace

/-!
# Addressed ideal delivery for contiguous code blocks

This module defines an addressed ideal delivery constructor for contiguous virtual code blocks: `place` and
`start` locate the blocks, `onePort` and `encoder` build the resource encoder from an exact code encoder
certificate, and `check` and `certify` produce a `Certificate` whose `Certificate.carrier` is an isometric,
normalized carrier (`Certificate.isometry`, `Certificate.normalized`, `Certificate.trace`). The actual emitted
band fixes the physical subsystem (`Certificate.partition_port`, `Certificate.band_address`); an encoder
certificate cannot redirect it to another block. One-port resources select logical columns zero and one,
fixing the other logical qubits to zero (`slot`), and CCZ uses three separate blocks and the complete
entangled three-qubit named state (`physicalCard`). The constructor covers only this contiguous placement;
general virtual placements and final output observations need their own addressed evidence.
-/

namespace FormalRV.Compile.CanonicalDelivery

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open PreparationExecution PreparationStates PreparationTensor
open scoped Matrix BigOperators

def place (familyOffset blockSize block wire : Nat) : Nat :=
  familyOffset + blockSize * block + wire

def start (code : CodeBlock) (familyOffset : Nat) (band : TargetExecution.Pair) : Nat :=
  familyOffset + code.n * band.1

/-- Physical cardinality keeps the three-block tensor dimension explicit. -/
def physicalCard (n : Nat) : MagicSpecies → Nat
  | .tState | .yState => 2 ^ n
  | .cczState => 2 ^ n * (2 ^ n * 2 ^ n)

theorem physicalCard_eq (n : Nat) (species : MagicSpecies) :
    2 ^ (n * arity species) = physicalCard n species := by
  cases species <;> simp [physicalCard, arity, Nat.mul_succ, Nat.pow_add, mul_assoc]

/-- The first logical qubit is the least significant logical basis bit. -/
def slot {k : Nat} (hk : 0 < k) : Fin 2 ↪ Fin (2 ^ k) where
  toFun i := ⟨i.val, lt_of_lt_of_le i.isLt (by
    have h : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using! h)⟩
  inj' _ _ h := Fin.ext (congrArg (fun i : Fin (2 ^ k) ↦ i.val) h)

noncomputable def onePort {code : CodeBlock} (e : ExactCodeEncoder.Certificate code)
    (hk : 0 < code.k) : Matrix (Fin (2 ^ code.n)) (Fin 2) ℂ :=
  portEncoder (species := .tState) e (slot hk)

theorem onePort_isometry {code : CodeBlock} (e : ExactCodeEncoder.Certificate code)
    (hk : 0 < code.k) : (onePort e hk).conjTranspose * onePort e hk = 1 :=
  portEncoder_isometry (species := .tState) e (slot hk)

theorem onePort_stabilizer {code : CodeBlock} (e : ExactCodeEncoder.Certificate code)
    (hk : 0 < code.k) (op : CodeOper) (hop : op ∈ code.stabs) :
    SignedPauliMatrix.signedMatrix code.n (CodeInterpretation.denseOper code.n op) *
      onePort e hk = onePort e hk :=
  portEncoder_stabilizer (species := .tState) e (slot hk) op hop

noncomputable def encoder {code : CodeBlock} (e : ExactCodeEncoder.Certificate code)
    (hk : 0 < code.k) : (species : MagicSpecies) →
      Matrix (Fin (physicalCard code.n species)) (Fin (2 ^ arity species)) ℂ
  | .tState | .yState => onePort e hk
  | .cczState => triple (onePort e hk)

theorem encoder_isometry {code : CodeBlock} (e : ExactCodeEncoder.Certificate code)
    (hk : 0 < code.k) (species : MagicSpecies) :
    (encoder e hk species).conjTranspose * encoder e hk species = 1 := by
  cases species with
  | tState | yState => exact onePort_isometry e hk
  | cczState => exact triple_isometry _ (onePort_isometry e hk)

def Valid (code : CodeBlock) (width familyOffset : Nat) (species : MagicSpecies)
    (band : TargetExecution.Pair) : Prop :=
  0 < code.n ∧ 0 < code.k ∧ band.2 = band.1 + arity species ∧
    start code familyOffset band + code.n * arity species ≤ width

instance (code : CodeBlock) (width familyOffset : Nat) (species : MagicSpecies)
    (band : TargetExecution.Pair) : Decidable (Valid code width familyOffset species band) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def check (code : CodeBlock) (width familyOffset : Nat) (species : MagicSpecies)
    (band : TargetExecution.Pair) : Bool := decide (Valid code width familyOffset species band)

structure Certificate (code : CodeBlock) (width familyOffset : Nat) (species : MagicSpecies)
    (band : TargetExecution.Pair) : Type where
  accepted : check code width familyOffset species band = true

def certify (code : CodeBlock) (width familyOffset : Nat) (species : MagicSpecies)
    (band : TargetExecution.Pair) : Option (Certificate code width familyOffset species band) :=
  if h : check code width familyOffset species band = true then some ⟨h⟩ else none

theorem Certificate.valid {code : CodeBlock} {width familyOffset : Nat} {species : MagicSpecies}
    {band : TargetExecution.Pair} (c : Certificate code width familyOffset species band) :
    Valid code width familyOffset species band := of_decide_eq_true c.accepted

noncomputable def Certificate.carrier {code : CodeBlock} {width familyOffset : Nat}
    {species : MagicSpecies} {band : TargetExecution.Pair}
    (c : Certificate code width familyOffset species band) (e : ExactCodeEncoder.Certificate code) :
    Carrier (Fin (2 ^ width)) species where
  spectators := 2 ^ (width - start code familyOffset band - code.n * arity species) *
    2 ^ start code familyOffset band
  physical := physicalCard code.n species
  partition := (CanonicalPreparation.partition width (start code familyOffset band)
    (code.n * arity species) c.valid.2.2.2).trans
      (Equiv.prodCongr (Equiv.refl _) (finCongr (physicalCard_eq code.n species)))
  encoder := encoder e c.valid.2.1 species

theorem Certificate.isometry {code : CodeBlock} {width familyOffset : Nat}
    {species : MagicSpecies} {band : TargetExecution.Pair}
    (c : Certificate code width familyOffset species band) (e : ExactCodeEncoder.Certificate code) :
    (c.carrier e).encoder.conjTranspose * (c.carrier e).encoder = 1 :=
  encoder_isometry e c.valid.2.1 species

theorem Certificate.normalized {code : CodeBlock} {width familyOffset : Nat}
    {species : MagicSpecies} {band : TargetExecution.Pair}
    (c : Certificate code width familyOffset species band) (e : ExactCodeEncoder.Certificate code) :
    ∑ i, (c.carrier e).prepared i * star ((c.carrier e).prepared i) = 1 :=
  encoded_normalized _ (c.isometry e) _ (ket_normalized species)

theorem Certificate.trace {code : CodeBlock} {width familyOffset : Nat}
    {species : MagicSpecies} {band : TargetExecution.Pair}
    (c : Certificate code width familyOffset species band) (e : ExactCodeEncoder.Certificate code)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Matrix.trace ((c.carrier e).targetChannel ρ) = Matrix.trace ρ :=
  PreparationTrace.carrier_trace _ (c.isometry e) ρ

/-- The emitted band determines precisely which least-significant-first physical bits reset. -/
theorem Certificate.partition_port {code : CodeBlock} {width familyOffset : Nat}
    {species : MagicSpecies} {band : TargetExecution.Pair}
    (c : Certificate code width familyOffset species band) (e : ExactCodeEncoder.Certificate code)
    (i : Fin (2 ^ width)) :
    (((c.carrier e).partition i).2).val =
      (i.val % (2 ^ (code.n * arity species) * 2 ^ start code familyOffset band)) /
        2 ^ start code familyOffset band := rfl

theorem Certificate.band_address {code : CodeBlock} {width familyOffset : Nat}
    {species : MagicSpecies} {band : TargetExecution.Pair}
    (c : Certificate code width familyOffset species band)
    (block : Nat) (hb : block < arity species) (wire : Nat) (hl : wire < code.n) :
    place familyOffset code.n (band.1 + block) wire =
      start code familyOffset band + (code.n * block + wire) ∧
    place familyOffset code.n (band.1 + block) wire < width := by
  have he : place familyOffset code.n (band.1 + block) wire =
      start code familyOffset band + (code.n * block + wire) := by
    simp [place, start, Nat.mul_add, Nat.add_assoc]
  have hlocal : code.n * block + wire < code.n * arity species := by
    calc
      code.n * block + wire < code.n * block + code.n := Nat.add_lt_add_left hl _
      _ = code.n * (block + 1) := (Nat.mul_succ _ _).symm
      _ ≤ code.n * arity species := Nat.mul_le_mul_left _ hb
  exact ⟨he, he ▸ lt_of_lt_of_le (Nat.add_lt_add_left hlocal _) c.valid.2.2.2⟩

#verify_clean physicalCard_eq
#verify_clean onePort_isometry
#verify_clean onePort_stabilizer
#verify_clean encoder_isometry
#verify_clean Certificate.valid
#verify_clean Certificate.isometry
#verify_clean Certificate.normalized
#verify_clean Certificate.trace
#verify_clean Certificate.partition_port
#verify_clean Certificate.band_address

end FormalRV.Compile.CanonicalDelivery


