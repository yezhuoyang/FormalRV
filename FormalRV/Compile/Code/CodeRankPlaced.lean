import FormalRV.Compile.Code.CodeRankAddressed

/-!
# Checked rank of the actual placed parent supports

The finite placement receipt checks that every dense parent Pauli emitted by the addressed
interpretation is the image of its declared binary row. It also checks injection of all X/Z
coordinates. Thus rank preservation is proved from data, with no assumed ambient rank or
row-correspondence premise. Multiple logical factors at one virtual block still count once.
-/

namespace FormalRV.Compile.CodeRankPlaced

open FormalRV.Framework.PauliSem
open FormalRV.QParamQEC.Syntax
open CodeInterpretation CodeRankCertificate CodeRankAddressed AddressedPauliMatrix SignedPauliMatrix

/-- Binary X/Z support of an actual signed dense Pauli; signs are certified separately. -/
def pauliVector (width : Nat) (p : PauliString) : BinaryVector width := fun j ↦
  let op := pauliAt p (j.val % width)
  if j.val < width then
    if op = .X ∨ op = .Y then 1 else 0
  else if op = .Z ∨ op = .Y then 1 else 0

/-- The actual ambient parent support, indexed by distinct block and declared stabilizer. -/
def parentRows (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List TranslationValidation.GroundFactor)
    (i : Σ _ : Blocks fs, Fin code.stabs.length) : BinaryVector width :=
  pauliVector width (ambient width code.n (place (addresses fs)[i.1])
    (denseOper code.n code.stabs[i.2]))

/-- The indexed family is exactly the binary image of the existing interpreter's parent list. -/
theorem parentRows_range (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List TranslationValidation.GroundFactor) :
    Set.range (parentRows code width place fs) =
      pauliVector width '' {p | p ∈ parentPaulis code width place fs} := by
  ext v
  constructor
  · rintro ⟨⟨b, i⟩, rfl⟩
    refine ⟨_, ?_, rfl⟩
    change _ ∈ (addresses fs).flatMap (fun a ↦ code.stabs.map
      (fun g ↦ ambient width code.n (place a) (denseOper code.n g)))
    apply List.mem_flatMap.mpr
    refine ⟨(addresses fs)[b], List.getElem_mem b.isLt, ?_⟩
    exact List.mem_map.mpr ⟨code.stabs[i], List.getElem_mem i.isLt, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    change p ∈ (addresses fs).flatMap (fun a ↦ code.stabs.map
      (fun g ↦ ambient width code.n (place a) (denseOper code.n g))) at hp
    obtain ⟨a, ha, hpa⟩ := List.mem_flatMap.mp hp
    have hmem : ∃ g ∈ code.stabs, ambient width code.n (place a) (denseOper code.n g) = p :=
      List.mem_map.mp hpa
    obtain ⟨g, hg, hgp⟩ := hmem
    obtain ⟨b, hb⟩ := List.mem_iff_get.mp ha
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hg
    refine ⟨⟨b, i⟩, ?_⟩
    simp only [parentRows, List.get_eq_getElem, Fin.getElem_fin] at hb hi ⊢
    rw [hb, hi, hgp]

def uncurryRows (B : Type*) (n : Nat) :
    (B → BinaryVector n) →ₗ[ZMod 2] (B × Fin (2 * n) → ZMod 2) where
  toFun v i := v i.1 i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem uncurryRows_injective (B : Type*) (n : Nat) :
    Function.Injective (uncurryRows B n) := by
  intro v w h
  funext b j
  exact congrFun h (b, j)

abbrev CoordinateMap (code : CodeBlock) (width : Nat)
    (fs : List TranslationValidation.GroundFactor) :=
  Blocks fs × Fin (2 * code.n) → Fin (2 * width)

variable {code : CodeBlock}

def push (coordinates : CoordinateMap code width fs) :
    (Blocks fs → BinaryVector code.n) →ₗ[ZMod 2] BinaryVector width :=
  (coordinatePush coordinates).comp (uncurryRows (Blocks fs) code.n)

def checkPlacement (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List TranslationValidation.GroundFactor)
    (coordinates : CoordinateMap code width fs) : Bool :=
  decide (Function.Injective coordinates) &&
    decide (∀ i, push coordinates (blockRows (Blocks fs) code i) =
      parentRows code width place fs i)

structure PlacementCertificate (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List TranslationValidation.GroundFactor) where
  coordinates : CoordinateMap code width fs
  accepted : checkPlacement code width place fs coordinates = true

theorem PlacementCertificate.injective
    (p : PlacementCertificate code width place fs) : Function.Injective (push p.coordinates) := by
  have h := p.accepted
  simp only [checkPlacement, Bool.and_eq_true] at h
  exact (coordinatePush_injective p.coordinates h.1).comp
    (uncurryRows_injective (Blocks fs) code.n)

theorem PlacementCertificate.rows
    (p : PlacementCertificate code width place fs) :
    parentRows code width place fs = push p.coordinates ∘ blockRows (Blocks fs) code := by
  have hh := p.accepted
  simp only [checkPlacement, Bool.and_eq_true, decide_eq_true_eq] at hh
  have h := hh.2
  funext i
  exact (h i).symm

/-- Rank is measured on the actual emitted ambient Pauli supports. -/
theorem PlacementCertificate.rank (p : PlacementCertificate code width place fs)
    (w : Witness code) (hw : w.Valid) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (parentRows code width place fs))) = (addresses fs).length * w.rank := by
  rw [p.rows]
  simpa using! placed_block_rank (Blocks fs) w hw (push p.coordinates) p.injective

def separatesParent (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List TranslationValidation.GroundFactor) (target dual : BinaryVector width) : Bool :=
  decide ((∀ i, dot dual (parentRows code width place fs i) = 0) ∧ dot dual target ≠ 0)

theorem parent_not_mem_of_separates (target dual : BinaryVector width)
    (h : separatesParent code width place fs target dual = true) :
    target ∉ Submodule.span (ZMod 2) (Set.range (parentRows code width place fs)) := by
  have hd := of_decide_eq_true h
  have hle : Submodule.span (ZMod 2) (Set.range (parentRows code width place fs)) ≤
      (dot dual).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hd.1 i
  exact fun hm ↦ hd.2 (hle hm)

/-- The actual placed parent checks plus connection and bare ancilla checks gain rank two. -/
theorem PlacementCertificate.merged_rank (p : PlacementCertificate code width place fs)
    (w : Witness code) (hw : w.Valid) (target dual : BinaryVector width)
    (h : separatesParent code width place fs target dual = true) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (MergedRank.merged (K := ZMod 2) (parentRows code width place fs) target))) =
        (addresses fs).length * w.rank + 2 := by
  have hspan := congrArg (Submodule.map (push p.coordinates)) (block_span_eq (Blocks fs) w hw)
  simp only [Submodule.map_span, ← Set.range_comp] at hspan
  rw [← p.rows] at hspan
  rw [merged_span_congr _ _ hspan]
  have hp := parent_not_mem_of_separates target dual h
  rw [hspan] at hp
  have hi := (blockBasis_independent (Blocks fs) w hw).map' (push p.coordinates)
    (LinearMap.ker_eq_bot.mpr p.injective)
  simpa using! MergedRank.merged_rank _ _ hi hp

/-- Logical count of the used parent blocks and fresh surgery ancilla. Unused ambient wires
are spectators and are not counted as physical qubits of this merged code declaration. -/
theorem PlacementCertificate.merged_logical_count
    (p : PlacementCertificate code width place fs) (c : CodeRankCertificate.Certificate code)
    (target dual : BinaryVector width)
    (h : separatesParent code width place fs target dual = true) :
    (addresses fs).length * code.n + 1 -
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        (Set.range (MergedRank.merged (K := ZMod 2) (parentRows code width place fs) target))) =
      (addresses fs).length * code.k - 1 := by
  rw [p.merged_rank c.witness c.valid target dual h]
  have hr := congrArg ((addresses fs).length * ·) c.rank_correct
  dsimp only at hr
  rw [Nat.mul_add, c.witness.finrank c.valid] at hr
  omega

#verify_clean uncurryRows_injective
#verify_clean parentRows_range
#verify_clean PlacementCertificate.injective
#verify_clean PlacementCertificate.rows
#verify_clean PlacementCertificate.rank
#verify_clean parent_not_mem_of_separates
#verify_clean PlacementCertificate.merged_rank
#verify_clean PlacementCertificate.merged_logical_count

end FormalRV.Compile.CodeRankPlaced
