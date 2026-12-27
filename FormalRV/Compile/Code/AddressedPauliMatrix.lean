import FormalRV.Compile.Code.SignedPauliMatrix
import FormalRV.Compile.Validation.ValidatedSurgery
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Quantum interpretation of addressed multiblock Pauli products

This module gives a concrete quantum interpretation of virtual-addressed, possibly multiblock Pauli
products. Logical representatives come from the actual code declaration. Every physical block wire is
placed injectively within the ambient width (`layoutValid`, `addresses_distinct`), and different used block
addresses cannot alias. The certificate `checkAddressed` checks commutation on the resulting signed dense
supports and then derives the matrix laws (`checkAddressed_sound`, `product_quantum`); it does not assume an
operator equality or a whole-program simulation. `checked_measurement_correct` is the endpoint: output
accepted by `checkConcreteMeasurement` implements the source projective branch on arbitrary inputs in the
declared addressed parent code spaces. Examples check mixed Steane and LP2 products and refuse aliased
blocks, aliased families, out-of-range blocks and missing logicals.

All theorems quantify over arbitrary widths, placements and parameter environments. Input codespace
membership remains explicit. Code rank, distance, encoding isometries, and fault tolerance of external
preparation/decoding services are separate obligations.
-/

namespace FormalRV.Compile.AddressedPauliMatrix

open FormalRV.Framework.PauliSem
open FormalRV.Compile.CodeInterpretation
open FormalRV.Compile.SignedPauliMatrix
open FormalRV.Compile.TranslationValidation
open FormalRV.QParamQEC.Syntax
open FormalRV.PauliRotation
open FormalRV.QParamPPM.Instrument

abbrev Address := String × Nat
abbrev Placement := Address → Nat → Nat
abbrev Density (width : Nat) := Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ

def address (f : GroundFactor) : Address := (f.1, f.2.1)

/-- Repeated logical factors from one block contribute one set of parent checks. -/
def addresses (fs : List GroundFactor) : List Address := (fs.map address).eraseDups

def placedWires (n : Nat) (place : Placement) (fs : List GroundFactor) : List Nat :=
  (addresses fs).flatMap fun a ↦ (List.range n).map (place a)

/-- Check all wires, including wires absent from the selected logical support. -/
def layoutValid (width n : Nat) (place : Placement) (fs : List GroundFactor) : Bool :=
  decide (placedWires n place fs).Nodup &&
    (placedWires n place fs).all (fun i ↦ decide (i < width))

private theorem eraseLoop_nodup {α : Type*} [BEq α] [LawfulBEq α]
    (xs acc : List α) (hacc : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) xs acc).Nodup := by
  induction xs generalizing acc with
  | nil => simpa [List.eraseDupsBy.loop] using! hacc
  | cons x xs ih =>
      unfold List.eraseDupsBy.loop
      split
      · exact ih acc hacc
      · next h =>
          apply ih
          apply List.nodup_cons.mpr
          refine ⟨?_, hacc⟩
          intro hx
          have hx' : acc.any (fun y ↦ x == y) = true :=
            List.any_eq_true.mpr ⟨x, hx, by simp⟩
          rw [h] at hx'
          contradiction

theorem addresses_distinct (fs : List GroundFactor) : (addresses fs).Nodup :=
  eraseLoop_nodup _ [] (by simp)

/-- Layout acceptance supplies actual local injectivity and wire bounds, not an opaque
placement promise. Distinct blocks are checked together in `placedWires`. -/
theorem layoutValid_local (width n : Nat) (place : Placement) (fs : List GroundFactor)
    (h : layoutValid width n place fs = true) (a : Address) (ha : a ∈ addresses fs) :
    (∀ i, i < n → ∀ j, j < n → place a i = place a j → i = j) ∧
      ∀ i, i < n → place a i < width := by
  simp only [layoutValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hi := (List.nodup_map_iff_inj_on List.nodup_range).mp
    ((List.nodup_flatMap.mp h.1).1 a ha)
  refine ⟨fun i hi' j hj' ↦ hi i (List.mem_range.mpr hi') j (List.mem_range.mpr hj'), ?_⟩
  intro i hin
  apply h.2
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨i, List.mem_range.mpr hin, rfl⟩⟩

/-- Retain the complete signed representative and place each local tensor factor. Unused
ambient wires are identities. The checked layout guarantees a unique inverse lookup. -/
def ambient (width n : Nat) (place : Nat → Nat) (p : PauliString) : PauliString :=
  { phase := p.phase
    ops := (List.range width).map fun j ↦
      match (List.range n).find? (fun i ↦ place i == j) with
      | some i => pauliAt p i
      | none => .I }

theorem ambient_width (width n : Nat) (place : Nat → Nat) (p : PauliString) :
    (ambient width n place p).ops.length = width := by simp [ambient]

theorem ambient_phase (width n : Nat) (place : Nat → Nat) (p : PauliString) :
    (ambient width n place p).phase = p.phase := rfl

/-- At each injectively placed local wire, the dense ambient tensor has exactly the original
Pauli factor. Other tensor factors and the complete global phase are retained separately. -/
theorem ambient_at (width n : Nat) (place : Nat → Nat) (p : PauliString) (i : Nat)
    (hi : i < n) (hw : place i < width)
    (hinj : ∀ j, j < n → place j = place i → j = i) :
    pauliAt (ambient width n place p) (place i) = pauliAt p i := by
  have hfind : (List.range n).find? (fun j ↦ place j == place i) = some i := by
    cases hf : (List.range n).find? (fun j ↦ place j == place i) with
    | none =>
        have hn := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
        simp at hn
    | some j =>
        have hj := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have heq : place j = place i := by simpa using! List.find?_some hf
        have hji := hinj j hj heq
        subst j
        rfl
  simp [pauliAt, ambient, hw, hfind]

/-- Unsupported logical addresses stay failures; no identity or zero fallback is introduced. -/
def addressedFactor (code : CodeBlock) (width : Nat) (place : Placement)
    (f : GroundFactor) : Option PauliString :=
  (selectedLogical code f.2.2.2 f.2.2.1).map (ambient width code.n (place (address f)))

theorem addressedFactor_exact (code : CodeBlock) (width : Nat) (place : Placement)
    (f : GroundFactor) (p : PauliString)
    (h : selectedLogical code f.2.2.2 f.2.2.1 = some p) :
    addressedFactor code width place f = some (ambient width code.n (place (address f)) p) := by
  simp [addressedFactor, h]

/-- Exactly the declared parent supports, once per distinct used block, under the same layout. -/
def parentPaulis (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List GroundFactor) : List PauliString :=
  (addresses fs).flatMap fun a ↦
    code.stabs.map fun g ↦ ambient width code.n (place a) (denseOper code.n g)

structure Interpretation where
  factors : List PauliString
  parents : List PauliString
  deriving DecidableEq, Repr

def interpret (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List GroundFactor) : Option Interpretation :=
  (fs.mapM (addressedFactor code width place)).map fun factors ↦
    ⟨factors, parentPaulis code width place fs⟩

theorem interpreted_parents (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List GroundFactor) (d : Interpretation)
    (h : interpret code width place fs = some d) :
    d.parents = parentPaulis code width place fs := by
  simp only [interpret, Option.map_eq_some_iff] at h
  obtain ⟨ps, _, rfl⟩ := h
  rfl

def realAtWidth (width : Nat) (p : PauliString) : Prop :=
  p.ops.length = width ∧ (p.phase = .plus ∨ p.phase = .minus)

instance (width : Nat) (p : PauliString) : Decidable (realAtWidth width p) :=
  inferInstanceAs (Decidable (p.ops.length = width ∧ (p.phase = .plus ∨ p.phase = .minus)))

/-- Finite signed-support validation, before any matrix is constructed. -/
def quantumCheck (width : Nat) (d : Interpretation) : Bool :=
  d.factors.all (fun p ↦ decide (realAtWidth width p)) &&
    decide (d.factors.Pairwise fun p q ↦ p.commutes q = true) &&
    d.parents.all (fun g ↦ decide (realAtWidth width g) &&
      d.factors.all (fun p ↦ p.commutes g))

def checkAddressed (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List GroundFactor) : Bool :=
  checkCode code && layoutValid width code.n place fs &&
    match interpret code width place fs with
    | none => false
    | some d => quantumCheck width d

theorem checkAddressed_sound (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List GroundFactor) (h : checkAddressed code width place fs = true) :
    checkCode code = true ∧ (placedWires code.n place fs).Nodup ∧
      (∀ i ∈ placedWires code.n place fs, i < width) ∧
      ∃ d, interpret code width place fs = some d ∧ quantumCheck width d = true := by
  simp only [checkAddressed, Bool.and_eq_true] at h
  have hl := h.1.2
  simp only [layoutValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hl
  refine ⟨h.1.1, hl.1, hl.2, ?_⟩
  cases hd : interpret code width place fs with
  | none => simp [hd] at h
  | some d => exact ⟨d, rfl, by simpa [hd] using! h.2⟩

private theorem product_quantum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ms : List (Matrix ι ι ℂ))
    (hh : ∀ M ∈ ms, M.conjTranspose = M)
    (hi : ∀ M ∈ ms, M * M = 1) (hc : ms.Pairwise Commute) :
    ms.prod.conjTranspose = ms.prod ∧ ms.prod * ms.prod = 1 := by
  induction ms with
  | nil => simp
  | cons M ms ih =>
      have hp := List.pairwise_cons.mp hc
      have ht := ih (fun N hN ↦ hh N (List.mem_cons_of_mem _ hN))
        (fun N hN ↦ hi N (List.mem_cons_of_mem _ hN)) hp.2
      have hm := Commute.list_prod_right ms M hp.1
      refine ⟨?_, ?_⟩
      · rw [List.prod_cons, Matrix.conjTranspose_mul, ht.1,
          hh M (List.mem_cons_self), ← hm.eq]
      · rw [List.prod_cons]
        calc
          (M * ms.prod) * (M * ms.prod) = M * (ms.prod * M) * ms.prod := by
            simp only [mul_assoc]
          _ = M * (M * ms.prod) * ms.prod := by rw [← hm.eq]
          _ = (M * M) * (ms.prod * ms.prod) := by simp only [mul_assoc]
          _ = 1 := by rw [hi M (List.mem_cons_self), ht.2, one_mul]

noncomputable def observable (width : Nat) (d : Interpretation) : Density width :=
  (d.factors.map (signedMatrix width)).prod

noncomputable def parentMatrices (width : Nat) (d : Interpretation) : List (Density width) :=
  d.parents.map (signedMatrix width)

noncomputable def plan (width : Nat) (d : Interpretation) (rounds preceding : Nat) :
    SurgeryPlan (Fin (2 ^ width)) :=
  ⟨observable width d, parentMatrices width d, rounds, preceding⟩

/-- All matrix hypotheses follow from the finite signed-support certificate. Only the
state's membership in the actual parent code spaces is an input premise. -/
theorem quantumCheck_plan_valid (width : Nat) (d : Interpretation)
    (rounds preceding : Nat) (ρ : Density width) (h : quantumCheck width d = true)
    (hstate : ∀ g ∈ d.parents, signedMatrix width g * ρ = ρ ∧
      ρ * signedMatrix width g = ρ) : (plan width d rounds preceding).ValidFor ρ := by
  simp only [quantumCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hfactor : ∀ M ∈ d.factors.map (signedMatrix width), M.conjTranspose = M ∧ M * M = 1 := by
    intro M hM
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hM
    exact ⟨signedMatrix_hermitian width p (h.1.1 p hp).2,
      signedMatrix_involution width p (h.1.1 p hp).2⟩
  have hpairs : (d.factors.map (signedMatrix width)).Pairwise Commute := by
    apply List.pairwise_map.mpr
    apply h.1.2.imp_of_mem
    intro p q hp hq hpq
    exact signedMatrix_commutes width p q (h.1.1 p hp).1 (h.1.1 q hq).1 hpq
  have hprod := product_quantum _ (fun M hM ↦ (hfactor M hM).1)
    (fun M hM ↦ (hfactor M hM).2) hpairs
  refine ⟨hprod.1, hprod.2, ?_⟩
  intro S hS
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hS
  have hcomm : Commute (signedMatrix width g) (observable width d) := by
    apply Commute.list_prod_right
    intro M hM
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hM
    exact (signedMatrix_commutes width p g (h.1.1 p hp).1 (h.2 g hg).1.1
      ((h.2 g hg).2 p hp)).symm
  exact ⟨signedMatrix_hermitian width g (h.2 g hg).1.2,
    (hstate g hg).1, (hstate g hg).2, hcomm.eq⟩

noncomputable def sourceInstrument (code : CodeBlock) (width : Nat) (place : Placement)
    (e : Environment) (fs : List FormalRV.QParamPPM.PFactorS) (ρ : Density width) (b : Bool) :
    Option (Density width) := do
  let target ← sourceTarget code e fs
  let d ← interpret code width place target
  let P := observable width d
  return projHalf P b * ρ * projHalf P b

noncomputable def targetInstrument (code : CodeBlock) (width : Nat) (place : Placement)
    (e : Environment) (program : Prog) (ρ : Density width) (b : Bool) :
    Option (Density width) := do
  let p ← read program
  let d ← interpret code width place (groundTarget e p.target)
  return FormalRV.QEC.Semantics.CanonicalSurgery.runRepeatedThenParents
    (List.replicate (e.eval p.rounds) (parentMatrices width d)).flatten
    (e.eval p.rounds - 1) (observable width d) ρ b

def checkConcreteMeasurement (code : CodeBlock) (width : Nat) (place : Placement)
    (decls : List (String × String × Nat)) (e : Environment)
    (fs : List FormalRV.QParamPPM.PFactorS) (program : Prog) : Bool :=
  checkMeasurement code decls e fs program &&
    match read program with
    | none => false
    | some p => checkAddressed code width place (groundTarget e p.target)

/-- Acceptance also proves that the source instrument is defined, excluding equality of two
failed interpretations as a possible correctness witness. -/
theorem checked_source_defined (code : CodeBlock) (width : Nat) (place : Placement)
    (decls : List (String × String × Nat)) (e : Environment)
    (fs : List FormalRV.QParamPPM.PFactorS) (program : Prog) (ρ : Density width) (b : Bool)
    (h : checkConcreteMeasurement code width place decls e fs program = true) :
    ∃ d, sourceInstrument code width place e fs ρ b =
      some (projHalf (observable width d) b * ρ * projHalf (observable width d) b) := by
  simp only [checkConcreteMeasurement, Bool.and_eq_true] at h
  obtain ⟨p, hp, _, hsource⟩ := checkMeasurement_sound code decls e fs program h.1
  have haddr : checkAddressed code width place (groundTarget e p.target) = true := by
    simpa [hp] using! h.2
  obtain ⟨_, _, _, d, hd, _⟩ := checkAddressed_sound code width place _ haddr
  exact ⟨d, by simp [sourceInstrument, hsource, hd]⟩

/-- Actual source/target addressing is checked independently. Accepted output implements the
source projective branch on arbitrary inputs in the declared addressed parent code spaces. -/
theorem checked_measurement_correct (code : CodeBlock) (width : Nat) (place : Placement)
    (decls : List (String × String × Nat)) (e : Environment)
    (fs : List FormalRV.QParamPPM.PFactorS) (program : Prog) (ρ : Density width) (b : Bool)
    (h : checkConcreteMeasurement code width place decls e fs program = true)
    (hstate : ∀ target, sourceTarget code e fs = some target →
      ∀ g ∈ parentPaulis code width place target,
        signedMatrix width g * ρ = ρ ∧ ρ * signedMatrix width g = ρ) :
    targetInstrument code width place e program ρ b =
      sourceInstrument code width place e fs ρ b := by
  simp only [checkConcreteMeasurement, Bool.and_eq_true] at h
  obtain ⟨p, hp, _, hsource⟩ := checkMeasurement_sound code decls e fs program h.1
  have haddr : checkAddressed code width place (groundTarget e p.target) = true := by
    simpa [hp] using! h.2
  obtain ⟨_, _, _, d, hd, hq⟩ := checkAddressed_sound code width place _ haddr
  have hv := quantumCheck_plan_valid width d (e.eval p.rounds) (e.eval p.rounds - 1) ρ hq
    (by rw [interpreted_parents code width place _ d hd]; exact hstate _ hsource)
  simp only [targetInstrument, hp, hd, sourceInstrument, hsource, Option.bind_some,
    Option.bind_eq_bind, Option.pure_def]
  congr 1
  exact FormalRV.QEC.Semantics.CanonicalSurgery.runRepeatedThenParentRounds_eq_source
    _ _ _ _ ρ hv.1 hv.2.1 b hv.2.2

private def consecutive (n : Nat) : Placement := fun a i ↦ a.2 * n + i
private def mixedSteane : List GroundFactor := [("data", 0, 0, .y), ("data", 1, 0, .z)]
private def mixedLP2 : List GroundFactor :=
  [("data", 0, 0, .x), ("data", 0, 1, .y), ("data", 1, 0, .z)]

theorem mixed_y_two_blocks_checked : checkAddressed steane 14 (consecutive 7) mixedSteane = true :=
  by decide

theorem addressed_steane_y_phase :
    (addressedFactor steane 14 (consecutive 7) ("data", 1, 0, .y)).map PauliString.phase =
      some .minus := by decide

theorem lp2_three_logicals_checked : checkAddressed lp2 12 (consecutive 6) mixedLP2 = true :=
  by decide

theorem aliased_blocks_refused :
    checkAddressed steane 14 (fun _ i ↦ i) mixedSteane = false := by decide

theorem aliased_families_refused :
    checkAddressed steane 14 (consecutive 7) [("left", 0, 0, .y), ("right", 0, 0, .z)] = false :=
  by decide

theorem out_of_range_block_refused :
    checkAddressed steane 14 (consecutive 7) [("data", 0, 0, .y), ("data", 2, 0, .z)] = false :=
  by decide

theorem missing_logical_refused :
    checkAddressed lp2 12 (consecutive 6) [("data", 0, 2, .x)] = false := by decide

#verify_clean ambient_width
#verify_clean ambient_phase
#verify_clean ambient_at
#verify_clean addresses_distinct
#verify_clean layoutValid_local
#verify_clean addressedFactor_exact
#verify_clean interpreted_parents
#verify_clean checkAddressed_sound
#verify_clean quantumCheck_plan_valid
#verify_clean checked_source_defined
#verify_clean checked_measurement_correct
#verify_clean mixed_y_two_blocks_checked
#verify_clean addressed_steane_y_phase
#verify_clean lp2_three_logicals_checked
#verify_clean aliased_blocks_refused
#verify_clean aliased_families_refused
#verify_clean out_of_range_block_refused
#verify_clean missing_logical_refused

end FormalRV.Compile.AddressedPauliMatrix
