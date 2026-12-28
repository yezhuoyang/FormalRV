import FormalRV.Compile.Code.ExactPauliAction

/-!
# Finite orbit-action certificates

The checker follows each occupied computational basis state through the actual signed Pauli.
It checks orbit closure and the complete phase instead of expanding physical matrix entries.
Injectivity turns closure into a finite permutation, proving the original exact matrix laws.
-/

namespace FormalRV.Compile.FastCodeEncoder

open FormalRV.Compile.ExactCodeEncoder
open FormalRV.Compile.CodeInterpretation
open FormalRV.Framework.PauliSem
open FormalRV.QParamQEC.Syntax
open scoped BigOperators

local notation "GI" => GaussianInt

variable {S L : Type*} [Fintype S] [Fintype L] [DecidableEq S] [DecidableEq L]

/-- Every occupied input maps to an occupied output with the required complete Gaussian phase. -/
def OrbitAction (address : S × L → Fin (2 ^ n)) (physical : PauliString)
    (logical : L → L × GI) : Prop :=
  ∀ s l, ∃ s', ExactPauliAction.signed n physical (address (s, l)) =
    (address (s', (logical l).1), (logical l).2)

instance (address : S × L → Fin (2 ^ n)) (physical : PauliString) (logical : L → L × GI) :
    Decidable (OrbitAction address physical logical) := by
  unfold OrbitAction
  infer_instance

/-- Orbit closure plus injectivity supplies a bijection, so every output coefficient is exact. -/
theorem physicalOrbit_of_action (address : S × L → Fin (2 ^ n))
    (ha : Function.Injective address) (physical : PauliString) (logical : L → L × GI)
    (h : OrbitAction address physical logical) (p : Fin (2 ^ n)) (l : L) :
    physicalOrbit (exactSigned n physical) address p l =
      ∑ s, if p = address (s, (logical l).1) then (logical l).2 else 0 := by
  classical
  choose image himage using h
  have hinj : Function.Injective (fun s ↦ image s l) := by
    intro s t hst
    change image s l = image t l at hst
    have heq : (ExactPauliAction.signed n physical (address (s, l))).1 =
        (ExactPauliAction.signed n physical (address (t, l))).1 := by
      simp only [himage s l, himage t l, hst]
    exact congrArg Prod.fst (ha (ExactPauliAction.signed_destination_injective n physical heq))
  apply Fintype.sum_bijective (fun s ↦ image s l) hinj.bijective_of_finite
  intro s
  rw [ExactPauliAction.signed_entry, himage s l]

theorem stabilizer_matrix_of_action (address : S × L → Fin (2 ^ n))
    (ha : Function.Injective address) (physical : PauliString)
    (h : OrbitAction address physical (fun l ↦ (l, 1))) :
    exactSigned n physical * exactOrbit address = exactOrbit address := by
  rw [← physicalOrbit_correct]
  funext p l
  rw [physicalOrbit_of_action address ha physical _ h]
  exact (Matrix.sum_apply p l Finset.univ
    fun s ↦ Matrix.of fun p l ↦ if p = address (s, l) then (1 : GI) else 0).symm

theorem logical_matrix_of_action
    (address : S × Fin (2 ^ k) → Fin (2 ^ n)) (ha : Function.Injective address)
    (physical logical : PauliString)
    (h : OrbitAction address physical (ExactPauliAction.signed k logical)) :
    exactSigned n physical * exactOrbit address = exactOrbit address * exactSigned k logical := by
  rw [← physicalOrbit_correct]
  funext p l
  rw [physicalOrbit_of_action address ha physical _ h]
  have entry : ∀ p l, exactOrbit address p l = ∑ s, if p = address (s, l) then (1 : GI) else 0 :=
    fun p l ↦ Matrix.sum_apply p l Finset.univ
      fun s ↦ Matrix.of fun p l ↦ if p = address (s, l) then (1 : GI) else 0
  simp only [Matrix.mul_apply, ExactPauliAction.signed_entry, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, entry]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  split <;> simp_all

variable {code : CodeBlock}

def check (w : Witness code) : Bool :=
  checkCode code && decide (0 < w.orbitCount ∧ Function.Injective w.address) &&
    code.stabs.all (fun op ↦ decide
      (OrbitAction w.address (denseOper code.n op) (fun l ↦ (l, 1)))) &&
    (List.range code.k).all (fun i ↦ [.x, .y, .z].all fun kind ↦
      match selectedLogical code kind i with
      | none => false
      | some p => decide (OrbitAction w.address p
          (ExactPauliAction.signed code.k (logicalWord code.k kind i))))

theorem valid_of_check (w : Witness code) (h : check w = true) : w.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1.2.1, h.1.1.2.2, ?_, ?_⟩
  · intro op hop
    exact stabilizer_matrix_of_action w.address h.1.1.2.2 _ (h.1.2 op hop)
  · intro i kind
    have hk := h.2 i (List.mem_range.mpr i.isLt) kind (by cases kind <;> simp)
    cases hp : selectedLogical code kind i with
    | none => simp [hp] at hk
    | some p =>
        refine ⟨p, rfl, ?_⟩
        apply logical_matrix_of_action w.address h.1.1.2.2
        simpa [hp] using! hk

/-- The fast finite-action check implies the original exact matrix checker, not a weaker receipt. -/
theorem check_sound (w : Witness code) (h : check w = true) : w.check = true := by
  have hv := valid_of_check w h
  have hc : checkCode code = true := by
    simp only [check, Bool.and_eq_true] at h
    exact h.1.1.1
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hc, hv.1, hv.2.1⟩, ?_⟩, ?_⟩
  · intro op hop
    simpa only [physicalOrbit_correct] using! hv.2.2.1 op hop
  · intro i hi kind _
    obtain ⟨p, hp, hmatrix⟩ := hv.2.2.2 ⟨i, List.mem_range.mp hi⟩ kind
    simpa [hp, physicalOrbit_correct, orbitLogical_correct] using! hmatrix

def ofCheck (w : Witness code) (h : check w = true) : Certificate code :=
  ⟨w, check_sound w h⟩

def certify (w : Witness code) : Option (Certificate code) :=
  if h : check w = true then some (ofCheck w h) else none

#verify_clean physicalOrbit_of_action
#verify_clean stabilizer_matrix_of_action
#verify_clean logical_matrix_of_action
#verify_clean valid_of_check
#verify_clean check_sound

end FormalRV.Compile.FastCodeEncoder
