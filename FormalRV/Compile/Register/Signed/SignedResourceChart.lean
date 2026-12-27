import FormalRV.Compile.Register.Signed.SignedCCZObservation
import FormalRV.Compile.CodeBlock.BlockEncodingFamily

/-!
# Signed resource chart in inventory-block coordinates

This module places a named signed resource in recursive inventory-block coordinates. It defines the
physical and logical coordinates `physical` and `logical`, the hidden logical slots `Hidden` with their
explicit zero state `zero`, and the resource encoder `block`, and proves `zero_column` and `prepared`.
Unused logical slots are explicit zero states, and the CCZ chart (`triple`) preserves the joint
three-port state.
-/

namespace FormalRV.Compile.SignedResourceChart

open BlockEncoding PreparationExecution
open FormalRV.QParamPPM
open scoped Matrix

def triple (P : Type) : Space P 3 ≃ (P × (P × P)) :=
  Equiv.prodCongr (Equiv.refl P)
    (Equiv.prodCongr (Equiv.refl P) (Equiv.prodPUnit P))

def physical (n : Nat) : (species : MagicSpecies) →
    Space (Fin (2 ^ n)) (arity species) ≃ Fin (CanonicalDelivery.physicalCard n species)
  | .tState | .yState => Equiv.prodPUnit _
  | .cczState => (triple _).trans SignedCCZObservation.tripleIndex

def Hidden (k : Nat) : MagicSpecies → Type
  | .tState | .yState => Fin (2 ^ (k - 1))
  | .cczState => Fin (2 ^ (k - 1)) × (Fin (2 ^ (k - 1)) × Fin (2 ^ (k - 1)))

instance (k : Nat) (species : MagicSpecies) : Fintype (Hidden k species) := by
  cases species <;> unfold Hidden <;> infer_instance

instance (k : Nat) (species : MagicSpecies) : DecidableEq (Hidden k species) := by
  cases species <;> unfold Hidden <;> infer_instance

def zero (k : Nat) : (species : MagicSpecies) → Hidden k species
  | .tState | .yState => (0 : Fin (2 ^ (k - 1)))
  | .cczState => (0, (0, 0))

def logical {k : Nat} (hk : 0 < k) : (species : MagicSpecies) →
    (Hidden k species × Fin (2 ^ arity species)) ≃ Space (Fin (2 ^ k)) (arity species)
  | .tState | .yState =>
      (SignedResourceObservation.logicalSplit hk).trans (Equiv.prodPUnit _).symm
  | .cczState =>
      ((Equiv.prodCongr (Equiv.refl _) (SignedCCZObservation.tripleIndex (n := 2)).symm).trans
        (SignedCCZObservation.regroup _ _)).trans
          ((Equiv.prodCongr (SignedResourceObservation.logicalSplit hk)
            (Equiv.prodCongr (SignedResourceObservation.logicalSplit hk)
              (SignedResourceObservation.logicalSplit hk))).trans (triple _).symm)

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

noncomputable def block (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k)
    (species : MagicSpecies) :=
  BlockEncoding.reindex (repeated c.block (arity species)) (physical code.n species).symm
    (logical hk species)

set_option maxRecDepth 4000 in
theorem zero_column (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k)
    (species : MagicSpecies) (i : Fin (CanonicalDelivery.physicalCard code.n species))
    (j : Fin (2 ^ arity species)) :
    (block c hk species).matrix i (zero code.k species, j) =
      SignedDelivery.encoder c hk species i j := by
  cases species with
  | tState | yState =>
    change c.block.matrix i (SignedResourceObservation.logicalSplit hk (0, j)) * 1 =
      c.block.matrix i (CanonicalDelivery.slot hk j)
    exact (mul_one _).trans
      (congrArg (c.block.matrix i) (SignedResourceObservation.logicalSplit_zero hk j))
  | cczState =>
    let p := SignedCCZObservation.tripleIndex.symm i
    let l := (SignedCCZObservation.tripleIndex (n := 2)).symm j
    change c.block.matrix p.1 (SignedResourceObservation.logicalSplit hk (0, l.1)) *
      (c.block.matrix p.2.1 (SignedResourceObservation.logicalSplit hk (0, l.2.1)) *
        (c.block.matrix p.2.2 (SignedResourceObservation.logicalSplit hk (0, l.2.2)) * 1)) =
      c.block.matrix p.1 (CanonicalDelivery.slot hk l.1) *
        (c.block.matrix p.2.1 (CanonicalDelivery.slot hk l.2.1) *
          c.block.matrix p.2.2 (CanonicalDelivery.slot hk l.2.2))
    simp only [SignedResourceObservation.logicalSplit_zero, mul_one]

theorem prepared (c : CertifiedCodeBlock.Certificate code) (hk : 0 < code.k)
    (species : MagicSpecies) (ψ : Fin (2 ^ arity species) → ℂ) :
    (block c hk species).matrix *ᵥ EncodedResourceReset.prepared (zero code.k species) ψ =
      SignedDelivery.encoder c hk species *ᵥ ψ := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, EncodedResourceReset.prepared,
    mul_ite]
  apply Finset.sum_congr rfl
  intro j _
  rw [zero_column]

#verify_clean physical
#verify_clean logical
#verify_clean zero_column
#verify_clean prepared

end FormalRV.Compile.SignedResourceChart
