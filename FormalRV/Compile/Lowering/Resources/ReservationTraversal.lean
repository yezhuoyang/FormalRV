import FormalRV.Compile.Lowering.Resources.ResourceComposition

/-!
# Composition of allocation windows in four resource namespaces

This module composes local allocation windows (`Window`, `Windows`) in the four independent resource
namespaces, with ordered bases (`Bases`, `Ordered`). A `Derivation` records how a program reserves
them (`Derivation.windows`, `Derivation.unused`): retained guards reserve their complete body,
including skipped outcomes (`optional`), and calls and loop iterations compose in their
already-rebased frames (`sequence`, `checked`); no global band check is assumed.
-/

namespace FormalRV.Compile.ReservationTraversal

open TranslationValidation
open DynamicFileScope (Bands collect)
open GuardedTargetExecution (Action atoms)

def Window (lo hi : Nat) (bands : List TargetExecution.Pair) : Prop :=
  (∀ b ∈ bands, lo ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ hi) ∧ bands.Pairwise disjoint

theorem Window.empty (lo hi : Nat) : Window lo hi [] := by simp [Window]

theorem Window.widen (valid : Window lo hi bands) (lower : start ≤ lo) (upper : hi ≤ finish) :
    Window start finish bands :=
  ⟨fun b hb ↦ ⟨lower.trans (valid.1 b hb).1, (valid.1 b hb).2.1,
    (valid.1 b hb).2.2.trans upper⟩, valid.2⟩

theorem Window.append (first : Window lo mid left) (second : Window mid hi right)
    (ordered : lo ≤ mid) (ordered' : mid ≤ hi) : Window lo hi (left ++ right) := by
  refine ⟨?_, List.pairwise_append.mpr ⟨first.2, second.2, ?_⟩⟩
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hl, hm, hh⟩ := first.1 b hb
      exact ⟨hl, hm, hh.trans ordered'⟩
    · obtain ⟨hl, hm, hh⟩ := second.1 b hb
      exact ⟨ordered.trans hl, hm, hh⟩
  · intro a ha b hb
    exact Or.inl ((first.1 a ha).2.2.trans (second.1 b hb).1)

theorem Window.checked (valid : Window lo hi bands) (capacity : hi ≤ width) :
    DynamicFileScope.checkBands width bands = true := by
  apply decide_eq_true
  exact ⟨fun b hb ↦ ⟨(valid.1 b hb).2.1, (valid.1 b hb).2.2.trans capacity⟩, valid.2⟩

structure Bases where
  physical : Nat := 0
  record : Nat := 0
  syndrome : Nat := 0
  logical : Nat := 0

def Ordered (a b : Bases) : Prop :=
  a.physical ≤ b.physical ∧ a.record ≤ b.record ∧
    a.syndrome ≤ b.syndrome ∧ a.logical ≤ b.logical

theorem Ordered.refl (a : Bases) : Ordered a a := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem Ordered.trans (first : Ordered a b) (second : Ordered b c) : Ordered a c :=
  ⟨first.1.trans second.1, first.2.1.trans second.2.1,
    first.2.2.1.trans second.2.2.1, first.2.2.2.trans second.2.2.2⟩

def append (a b : Bands) : Bands :=
  ⟨a.physical ++ b.physical, a.records ++ b.records,
    a.syndrome ++ b.syndrome, a.logical ++ b.logical⟩

theorem collect_append (left right : List TargetExecution.Action) :
    collect (left ++ right) = append (collect left) (collect right) := by
  induction left with
  | nil => simp [collect, append]
  | cons a rest ih => cases a <;> simp [collect, append, ih, List.append_assoc]

structure Windows (start finish : Bases) (bands : Bands) : Prop where
  ordered : Ordered start finish
  physical : Window start.physical finish.physical bands.physical
  records : Window start.record finish.record bands.records
  syndrome : Window start.syndrome finish.syndrome bands.syndrome
  logical : Window start.logical finish.logical bands.logical

theorem Windows.empty (base : Bases) : Windows base base {} :=
  ⟨Ordered.refl base, Window.empty _ _, Window.empty _ _, Window.empty _ _, Window.empty _ _⟩

theorem Windows.widen (valid : Windows lo hi bands) (lower : Ordered start lo)
    (upper : Ordered hi finish) : Windows start finish bands :=
  ⟨lower.trans (valid.ordered.trans upper),
    valid.physical.widen lower.1 upper.1, valid.records.widen lower.2.1 upper.2.1,
    valid.syndrome.widen lower.2.2.1 upper.2.2.1,
    valid.logical.widen lower.2.2.2 upper.2.2.2⟩

theorem Windows.append (first : Windows a b left) (second : Windows b c right) :
    Windows a c (ReservationTraversal.append left right) :=
  ⟨first.ordered.trans second.ordered,
    first.physical.append second.physical first.ordered.1 second.ordered.1,
    first.records.append second.records first.ordered.2.1 second.ordered.2.1,
    first.syndrome.append second.syndrome first.ordered.2.2.1 second.ordered.2.2.1,
    first.logical.append second.logical first.ordered.2.2.2 second.ordered.2.2.2⟩

inductive Derivation : Bases → Action → Bases → Prop where
  | skip (base : Bases) : Derivation base .skip base
  | atom {start finish action} (valid : Windows start finish (collect [action])) :
      Derivation start (.atom action) finish
  | seq {start middle finish first second}
      (left : Derivation start first middle) (right : Derivation middle second finish) :
      Derivation start (.seq first second) finish
  | guard {start finish selectors body} (inside : Derivation start body finish) :
      Derivation start (.guard selectors body) finish
  | reserve {start lo hi finish tree} (inside : Derivation lo tree hi)
      (lower : Ordered start lo) (upper : Ordered hi finish) : Derivation start tree finish

theorem Derivation.windows (d : Derivation start tree finish) :
    Windows start finish (collect (atoms tree)) := by
  induction d with
  | skip base => exact Windows.empty base
  | atom valid => exact valid
  | seq left right ih₁ ih₂ =>
      simp only [atoms, collect_append]
      exact ih₁.append ih₂
  | guard inside ih => exact ih
  | reserve inside lower upper ih => exact ih.widen lower upper

/-- A compiler-reserved interval may be unused by a selected parameter branch. -/
theorem Derivation.unused (ordered : Ordered start finish) : Derivation start .skip finish :=
  .reserve (.skip start) (Ordered.refl _) ordered

/-- R1 parameter branches are emitted as zero-or-one-trip loops. Their reserved interval
remains available even when the loop has no active instruction. -/
theorem optional (trips : Nat) (atMostOne : trips ≤ 1)
    (ordered : Ordered start finish) (trees : Nat → Action)
    (inside : ∀ i < trips, Derivation start (trees i) finish) :
    Derivation start (GuardedTargetExecution.sequence ((List.range trips).map trees)) finish := by
  cases trips with
  | zero => exact Derivation.unused ordered
  | succ n =>
    have zero : n = 0 := by omega
    subst n
    exact .seq (inside 0 (by omega)) (.skip finish)

theorem sequence (bases : Nat → Bases) (trees : Nat → Action) (trips : Nat)
    (steps : ∀ i < trips, Derivation (bases i) (trees i) (bases (i + 1))) :
    Derivation (bases 0) (GuardedTargetExecution.sequence ((List.range trips).map trees))
      (bases trips) := by
  have aux (count start : Nat)
      (steps : ∀ i ∈ List.range' start count,
        Derivation (bases i) (trees i) (bases (i + 1))) :
      Derivation (bases start)
        (GuardedTargetExecution.sequence ((List.range' start count).map trees))
        (bases (start + count)) := by
    induction count generalizing start with
    | zero => simpa using! Derivation.skip (bases start)
    | succ count ih =>
        have first := steps start (by simp)
        have rest := ih (start + 1) (fun i hi ↦ steps i (by
          simp at hi ⊢
          omega))
        simpa [List.range'_succ, GuardedTargetExecution.sequence, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm] using Derivation.seq first rest
  rw [List.range_eq_range']
  simpa using aux trips 0 (fun i hi ↦ steps i (by simpa using hi))

theorem checked (d : Derivation start tree finish) (prior : Bands)
    (old : Windows {} start prior) (capacity : Ordered finish limit) :
    DynamicFileScope.checkBands limit.physical
        (prior.physical ++ (collect (atoms tree)).physical) = true ∧
      DynamicFileScope.checkBands limit.record
        (prior.records ++ (collect (atoms tree)).records) = true ∧
      DynamicFileScope.checkBands limit.syndrome
        (prior.syndrome ++ (collect (atoms tree)).syndrome) = true ∧
      DynamicFileScope.checkBands limit.logical
        (prior.logical ++ (collect (atoms tree)).logical) = true := by
  have all := old.append d.windows
  exact ⟨all.physical.checked capacity.1, all.records.checked capacity.2.1,
    all.syndrome.checked capacity.2.2.1, all.logical.checked capacity.2.2.2⟩

#verify_clean Window.empty
#verify_clean Window.widen
#verify_clean Window.append
#verify_clean Window.checked
#verify_clean Ordered.trans
#verify_clean collect_append
#verify_clean Windows.append
#verify_clean Windows.widen
#verify_clean Derivation.windows
#verify_clean Derivation.unused
#verify_clean optional
#verify_clean sequence
#verify_clean checked

end FormalRV.Compile.ReservationTraversal
