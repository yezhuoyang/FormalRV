import FormalRV.QParamSpecSys.Core.StableSort

/-! Transport the canonical stable ordering through local relations. Equal-key items retain
their original relative order; no antisymmetry or uniqueness of timestamps is assumed.
-/
namespace FormalRV.QParamSpecSys.OrderingTransport
set_option autoImplicit false

variable {α β : Type} (image : α → β → Prop)
variable (left : α → α → Prop) (right : β → β → Prop)
variable [DecidableRel left] [DecidableRel right]

theorem insert
    (compatible : ∀ {a b x y}, image a x → image b y → (left a b ↔ right x y))
    {a : α} {b : β} (head : image a b) {sources : List α} {targets : List β}
    (images : List.Forall₂ image sources targets) :
    List.Forall₂ image (List.orderedInsert left a sources)
      (List.orderedInsert right b targets) := by
  induction images with
  | nil => exact .cons head .nil
  | @cons x y xs ys h tail ih =>
    have same := compatible head h
    by_cases prior : left a x
    · have next := same.mp prior
      simpa only [List.orderedInsert, if_pos prior, if_pos next] using
        List.Forall₂.cons head (List.Forall₂.cons h tail)
    · have next : ¬right b y := fun yes ↦ prior (same.mpr yes)
      simpa only [List.orderedInsert, if_neg prior, if_neg next] using List.Forall₂.cons h ih

theorem insertion
    (compatible : ∀ {a b x y}, image a x → image b y → (left a b ↔ right x y))
    {sources : List α} {targets : List β}
    (images : List.Forall₂ image sources targets) :
    List.Forall₂ image (sources.insertionSort left) (targets.insertionSort right) := by
  induction images with
  | nil => exact .nil
  | cons h tail ih =>
    simpa only [List.insertionSort_cons] using insert image left right compatible h ih

theorem byTimeRank (sourceTime sourceRank : α → Nat) (targetTime targetRank : β → Nat)
    (times : ∀ {a b}, image a b → targetTime b = sourceTime a)
    (ranks : ∀ {a b}, image a b → targetRank b = sourceRank a)
    {sources : List α} {targets : List β} (images : List.Forall₂ image sources targets) :
    List.Forall₂ image (StableSort.byTimeRank sourceTime sourceRank sources)
      (StableSort.byTimeRank targetTime targetRank targets) := by
  rw [StableSort.byTimeRank_eq, StableSort.byTimeRank_eq]
  apply insertion image _ _ ?_ images
  intro a b x y hx hy
  rw [times hx, times hy, ranks hx, ranks hy]

theorem byTime (sourceTime : α → Nat) (targetTime : β → Nat)
    (times : ∀ {a b}, image a b → targetTime b = sourceTime a)
    {sources : List α} {targets : List β} (images : List.Forall₂ image sources targets) :
    List.Forall₂ image (StableSort.byTime sourceTime sources)
      (StableSort.byTime targetTime targets) := by
  rw [StableSort.byTime_eq, StableSort.byTime_eq]
  apply insertion image _ _ ?_ images
  intro a b x y hx hy
  rw [times hx, times hy]

#verify_clean insert
#verify_clean insertion
#verify_clean byTimeRank
#verify_clean byTime
end FormalRV.QParamSpecSys.OrderingTransport
