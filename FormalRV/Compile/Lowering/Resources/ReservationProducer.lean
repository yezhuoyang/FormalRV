import FormalRV.Compile.Lowering.Resources.ReservationTraversal

/-!
# Allocation derivations recovered from emitted actions

This module recovers the monotone allocation derivation from emitted actions: `certify` produces a
`Certificate`, checking the production allocator's four coordinate spaces, including reserved guarded bodies
and unused gaps (`Certificate.windows`, `window`, `windows`, `ceiling`, `finish`, `complete`). It does not
assume intermediate cursors or infer correctness from the final resource totals alone.
-/

namespace FormalRV.Compile.ReservationProducer

open ReservationTraversal (Bases Windows Derivation)
open GuardedTargetExecution (Action)

def ceiling (start : Nat) (bands : List TargetExecution.Pair) : Nat :=
  bands.foldl (fun next band ↦ max next band.2) start

def finish (start : Bases) (bands : DynamicFileScope.Bands) : Bases :=
  ⟨ceiling start.physical bands.physical, ceiling start.record bands.records,
    ceiling start.syndrome bands.syndrome, ceiling start.logical bands.logical⟩

private instance (a b : Bases) : Decidable (ReservationTraversal.Ordered a b) := by
  unfold ReservationTraversal.Ordered
  infer_instance

private instance (lo hi : Nat) (bands : List TargetExecution.Pair) :
    Decidable (ReservationTraversal.Window lo hi bands) := by
  unfold ReservationTraversal.Window TranslationValidation.disjoint
  infer_instance

instance (start stop : Bases) (bands : DynamicFileScope.Bands) :
    Decidable (Windows start stop bands) :=
  decidable_of_iff
    (ReservationTraversal.Ordered start stop ∧
      ReservationTraversal.Window start.physical stop.physical bands.physical ∧
      ReservationTraversal.Window start.record stop.record bands.records ∧
      ReservationTraversal.Window start.syndrome stop.syndrome bands.syndrome ∧
      ReservationTraversal.Window start.logical stop.logical bands.logical)
    ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
      fun h ↦ ⟨h.ordered, h.physical, h.records, h.syndrome, h.logical⟩⟩

structure Certificate (start : Bases) (tree : Action) where
  after : Bases
  derivation : Derivation start tree after

def certify (start : Bases) (tree : Action) : Option (Certificate start tree) :=
  match tree with
  | .skip => some ⟨start, .skip start⟩
  | .atom action =>
      let bands := DynamicFileScope.collect [action]
      let after := finish start bands
      if valid : Windows start after bands then some ⟨after, .atom valid⟩ else none
  | .seq first second => do
      let left ← certify start first
      let right ← certify left.after second
      return ⟨right.after, .seq left.derivation right.derivation⟩
  | .guard _ body => do
      let inside ← certify start body
      return ⟨inside.after, .guard inside.derivation⟩

theorem Certificate.windows (result : Certificate start tree) :
    Windows start result.after (DynamicFileScope.collect (GuardedTargetExecution.atoms tree)) :=
  result.derivation.windows

theorem ceiling_le (initial : start ≤ limit)
    (bounded : ∀ band ∈ bands, band.2 ≤ limit) : ceiling start bands ≤ limit := by
  induction bands generalizing start with
  | nil => exact initial
  | cons band rest ih =>
      exact ih (max_le initial (bounded band (by simp)))
        (fun b hb ↦ bounded b (by simp [hb]))

theorem le_ceiling (start : Nat) (bands : List TargetExecution.Pair) :
    start ≤ ceiling start bands := by
  induction bands generalizing start with
  | nil => exact le_rfl
  | cons band rest ih => exact (Nat.le_max_left _ _).trans (ih _)

theorem member_le_ceiling (present : band ∈ bands) : band.2 ≤ ceiling start bands := by
  induction bands generalizing start with
  | nil => simp at present
  | cons first rest ih =>
      rcases List.mem_cons.mp present with rfl | remaining
      · exact (Nat.le_max_right _ _).trans (le_ceiling _ rest)
      · exact ih remaining

theorem window (valid : ReservationTraversal.Window lo hi bands) (earlier : start ≤ lo) :
    ReservationTraversal.Window start (ceiling start bands) bands :=
  ⟨fun b hb ↦ ⟨earlier.trans (valid.1 b hb).1, (valid.1 b hb).2.1,
    member_le_ceiling hb⟩, valid.2⟩

theorem windows (valid : Windows lo hi bands) (earlier : ReservationTraversal.Ordered start lo) :
    Windows start (finish start bands) bands :=
  ⟨⟨le_ceiling _ _, le_ceiling _ _, le_ceiling _ _, le_ceiling _ _⟩,
    window valid.physical earlier.1, window valid.records earlier.2.1,
    window valid.syndrome earlier.2.2.1, window valid.logical earlier.2.2.2⟩

theorem finish_le (valid : Windows lo hi bands)
    (earlier : ReservationTraversal.Ordered start lo) :
    ReservationTraversal.Ordered (finish start bands) hi :=
  ⟨ceiling_le (earlier.1.trans valid.ordered.1) (fun b hb ↦ (valid.physical.1 b hb).2.2),
    ceiling_le (earlier.2.1.trans valid.ordered.2.1) (fun b hb ↦ (valid.records.1 b hb).2.2),
    ceiling_le (earlier.2.2.1.trans valid.ordered.2.2.1)
      (fun b hb ↦ (valid.syndrome.1 b hb).2.2),
    ceiling_le (earlier.2.2.2.trans valid.ordered.2.2.2)
      (fun b hb ↦ (valid.logical.1 b hb).2.2)⟩

/-- Every existing monotone derivation is accepted, without reproducing its intermediate
boundaries. Unused frame gaps may yield smaller computed cursors. -/
theorem complete (valid : Derivation lo tree hi)
    (earlier : ReservationTraversal.Ordered start lo) :
    ∃ result : Certificate start tree,
      certify start tree = some result ∧ ReservationTraversal.Ordered result.after hi := by
  induction valid generalizing start with
  | skip base => exact ⟨⟨start, .skip start⟩, rfl, earlier⟩
  | atom valid =>
      have checked := windows valid earlier
      exact ⟨⟨_, .atom checked⟩, by simp [certify, checked], finish_le valid earlier⟩
  | seq first second leftIH rightIH =>
      obtain ⟨left, hl, bounds⟩ := leftIH earlier
      obtain ⟨right, hr, finalBounds⟩ := rightIH bounds
      exact ⟨⟨right.after, .seq left.derivation right.derivation⟩,
        by simp [certify, hl, hr], finalBounds⟩
  | guard inside ih =>
      obtain ⟨result, found, bounds⟩ := ih earlier
      exact ⟨⟨result.after, .guard result.derivation⟩, by simp [certify, found], bounds⟩
  | reserve inside lower upper ih =>
      obtain ⟨result, found, bounds⟩ := ih (earlier.trans lower)
      exact ⟨result, found, bounds.trans upper⟩

#verify_clean certify
#verify_clean Certificate.windows
#verify_clean complete

end FormalRV.Compile.ReservationProducer
