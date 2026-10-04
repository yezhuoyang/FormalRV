import FormalRV.Compile.System.Protocol.SystemSurgeryQuantum

/-!
A recognized parent check acts trivially on the additional surgery carrier. The proof lifts
every actual atom and its chronological signed product, including all four multiplication
phases. It uses the existing Pauli algebra and recognizer, without defining a new semantics.
-/

namespace FormalRV.Compile.SystemSurgeryLift

open FormalRV.Framework.PauliSem FormalRV.Framework.PPMUpdate
open FormalRV.Compile.SystemSurgery FormalRV.Compile.SystemSurgeryQuantum

/-- Append an untouched coordinate without changing the signed coefficient. -/
def extend (p : PauliString) : PauliString := ⟨p.phase, p.ops ++ [.I]⟩

/-- An identity coordinate contributes neither a Pauli action nor an overlap phase. -/
theorem extend_mul (p q : PauliString) (width : p.ops.length = q.ops.length) :
    (extend p).mul (extend q) = extend (p.mul q) := by
  simp only [extend, PauliString.mul]
  rw [List.zip_append width]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_append, List.foldl_cons,
    List.foldl_nil, Pauli.mul]
  have phase_plus (phase : Phase) : phase.mul .plus = phase := by cases phase <;> rfl
  rw [phase_plus]

theorem extend_identity (n : Nat) :
    extend (PauliString.identity n) = PauliString.identity (n + 1) := by
  simp [extend, PauliString.identity, List.replicate_add]

/-- The chronological product retains every atom and its complete signed coefficient. -/
theorem extend_foldl (n : Nat) (word : List PauliString) (initial : PauliString)
    (hword : ∀ p ∈ word, p.ops.length = n) (hinitial : initial.ops.length = n) :
    (word.map extend).foldl (fun acc next ↦ next.mul acc) (extend initial) =
      extend (word.foldl (fun acc next ↦ next.mul acc) initial) := by
  induction word generalizing initial with
  | nil => rfl
  | cons p ps ih =>
      have hp := hword p (List.mem_cons_self ..)
      simp only [List.map_cons, List.foldl_cons]
      rw [extend_mul p initial (hp.trans hinitial.symm)]
      exact ih (p.mul initial)
        (fun q member ↦ hword q (List.mem_cons_of_mem p member))
        (mul_length_eq p initial n hp hinitial)

/-- A target accepted without the surgery coordinate is necessarily a data target. -/
theorem targetIndex_lift (n : Nat) (layout : Layout) (site : Key) (index : Nat)
    (accepted : targetIndex n layout false site = some index) :
    targetIndex n layout true site = some index := by
  rcases site with ⟨reg, i⟩
  cases reg <;> simp_all [targetIndex]

theorem singlePauli_lift (n index : Nat) (kind : Pauli) (bound : index < n) :
    singlePauli (n + 1) index kind = extend (singlePauli n index kind) := by
  simp only [singlePauli, extend, List.replicate_add, List.replicate_one]
  rw [List.set_append_left index kind (by simpa using bound)]

/-- Every actual parent-check atom acquires only an identity on the surgery carrier. -/
theorem atomPauli_lift (check : Check) (n : Nat) (layout : Layout) (atom : Atom)
    (p : PauliString) (accepted : atomPauli n layout false check atom = some p) :
    atomPauli n layout true check atom = some (extend p) := by
  cases atom with
  | phase control =>
      simp only [atomPauli, Bool.false_eq_true, if_false, Nat.add_zero] at accepted
      split at accepted
      next h =>
        cases Option.some.inj accepted
        simp [atomPauli, h, extend, List.replicate_add]
      next h => contradiction
  | controlled gate control target =>
      cases hb : check.basis with
      | x =>
          simp only [atomPauli, hb] at accepted ⊢
          split at accepted
          · contradiction
          next h =>
            simp only [h, if_false]
            obtain ⟨index, hi, accepted⟩ := Option.bind_eq_some_iff.mp accepted
            rw [targetIndex_lift n layout target index hi]
            have bound : index < n := by
              simpa using targetIndex_bound n layout false target index hi
            split at accepted
            · have hp : singlePauli n index .X = p := by simpa using accepted
              change some (singlePauli (n + 1) index .X) = some (extend p)
              rw [singlePauli_lift n index .X bound, hp]
            · have hp : singlePauli n index .Z = p := by simpa using accepted
              change some (singlePauli (n + 1) index .Z) = some (extend p)
              rw [singlePauli_lift n index .Z bound, hp]
            · have hp : singlePauli n index .Y = p := by simpa using accepted
              change some (singlePauli (n + 1) index .Y) = some (extend p)
              rw [singlePauli_lift n index .Y bound, hp]
            · cases accepted
      | z =>
          simp only [atomPauli, hb] at accepted ⊢
          split at accepted
          · contradiction
          next h =>
            simp only [h, if_false]
            obtain ⟨index, hi, accepted⟩ := Option.bind_eq_some_iff.mp accepted
            rw [targetIndex_lift n layout control index hi]
            have bound : index < n := by
              simpa using targetIndex_bound n layout false control index hi
            have hp : singlePauli n index .Z = p := by simpa using accepted
            change some (singlePauli (n + 1) index .Z) = some (extend p)
            rw [singlePauli_lift n index .Z bound, hp]

private theorem mapM_lift (check : Check) (n : Nat) (layout : Layout)
    (atoms : List Atom) (word : List PauliString)
    (accepted : atoms.mapM (atomPauli n layout false check) = some word) :
    atoms.mapM (atomPauli n layout true check) = some (word.map extend) := by
  induction atoms generalizing word with
  | nil =>
      simp only [List.mapM_nil, pure] at accepted
      cases Option.some.inj accepted
      rfl
  | cons atom atoms ih =>
      simp only [List.mapM_cons] at accepted ⊢
      obtain ⟨head, hh, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨tail, ht, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj accepted
      rw [atomPauli_lift check n layout atom head hh, ih tail ht]
      rfl

/-- The lifted check retains the entire actual word in the original order. -/
theorem check_word_lift (check : Check) (n : Nat) (layout : Layout)
    (word : List PauliString) (accepted : check.word n layout false = some word) :
    check.word n layout true = some (word.map extend) :=
  mapM_lift check n layout check.atoms word accepted

/-- A parent check's accepted signed observable acts trivially on the surgery carrier. -/
theorem check_observable_lift (check : Check) (n : Nat) (layout : Layout)
    (p : PauliString) (accepted : check.observable n layout false = some p) :
    check.observable n layout true = some ⟨p.phase, p.ops ++ [.I]⟩ := by
  unfold Check.observable at accepted ⊢
  cases hw : check.word n layout false with
  | none => simp [hw] at accepted
  | some word =>
      have product : word.foldl (fun acc next ↦ next.mul acc) (PauliString.identity n) = p := by
        simpa only [hw, Option.map_some, Bool.false_eq_true, if_false, Nat.add_zero,
          Option.some.injEq] using accepted
      rw [check_word_lift check n layout word hw]
      simp only [Option.map_some, if_true]
      rw [← extend_identity n, extend_foldl n word (PauliString.identity n)
        (by simpa using check_word_width check n layout false word hw)
        (by simp [PauliString.identity]), product]
      rfl

#verify_clean extend_mul
#verify_clean extend_identity
#verify_clean extend_foldl
#verify_clean targetIndex_lift
#verify_clean singlePauli_lift
#verify_clean atomPauli_lift
#verify_clean check_word_lift
#verify_clean check_observable_lift

end FormalRV.Compile.SystemSurgeryLift
