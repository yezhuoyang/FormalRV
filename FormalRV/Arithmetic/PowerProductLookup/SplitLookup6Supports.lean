/-
  FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Supports
  ==============================================================================
  The SUPPORT mathematics behind the full-object correctness of `splitLookup6Padded`:

    • §1  Support schedules `lowSupports`/`highSupports`/`crossSupports`/`allSupports`, taken DIRECTLY
          from the real circuit schedules (`lowMonos`/`highMonos`/`crossIdx`), and the STRUCTURAL
          decomposition: `allSupports` is `Nodup`, has length `64`, and enumerates EVERY subset of
          `Fin 6` exactly once (`toFinset = univ.powerset`).
    • §2  The control-condition bridge `monoVal_iff_subset`: a monomial's control fires iff its support
          is contained in the decoded on-set `wireSubsetAt L.addrPos 6 f`.
    • §3  A generic `foldl_frame` lifting a single-stage frame lemma through a `List.foldl`, and its
          applications: the one-sided and 49-cross write folds preserve every address / product wire
          (and the cross fold returns scratch to `false`), so they preserve the product equations the
          cleanup channels need.

  No `sorry`/`admit`/`native_decide`/new axiom (`decide` over the schedule-derived Fin-6 support list
  is kernel-checked).  `#verify_clean`-gated.  Arithmetic module — imports NO Audit module.
-/
import FormalRV.Arithmetic.PowerProductLookup.SplitLookup6Semantics
import FormalRV.Verifier.ProofGate

namespace FormalRV.Arithmetic.PowerProductLookup

open FormalRV.Framework FormalRV.Framework.BaseCom
open SplitLookup6Layout

local instance : Std.Commutative (· && ·) := ⟨Bool.and_comm⟩
local instance : Std.Associative (· && ·) := ⟨Bool.and_assoc⟩

variable {dim W : Nat} (L : SplitLookup6Layout dim W)

/-! ## §1.  Support schedules (from the real `lowMonos`/`highMonos`/`crossIdx`) + decomposition. -/

/-- The 7 non-empty low-half supports — the actual `lowMonos` supports. -/
def lowSupports : List (Finset (Fin 6)) := (L.lowMonos).map Prod.snd
/-- The 7 non-empty high-half supports. -/
def highSupports : List (Finset (Fin 6)) := (L.highMonos).map Prod.snd
/-- The 49 cross supports — the union of each Cartesian `(low, high)` pair from `crossIdx`. -/
def crossSupports : List (Finset (Fin 6)) := (crossIdx L).map (fun p => p.1.2 ∪ p.2.2)
/-- The full write schedule of supports: `∅` (constant) then low, high, cross. -/
def allSupports : List (Finset (Fin 6)) :=
  (∅ : Finset (Fin 6)) :: (lowSupports L ++ highSupports L ++ crossSupports L)

/-- `crossSupports` (via `crossIdx`) is the `∪`-flatMap over the concrete support lists. -/
theorem crossSupports_eq :
    crossSupports L = (lowSupports L).flatMap (fun sl => (highSupports L).map (fun sh => sl ∪ sh)) := by
  simp only [crossSupports, crossIdx, lowSupports, highSupports, List.map_flatMap, List.map_map]; rfl

/-- The low/high supports enumerate the 7 non-empty subsets of `{0,1,2}` / `{3,4,5}` (`rfl`: the
    controls are dropped by `Prod.snd`). -/
theorem lowSupports_eq : lowSupports L = [{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}] := rfl
theorem highSupports_eq : highSupports L = [{3}, {4}, {5}, {3, 4}, {3, 5}, {4, 5}, {3, 4, 5}] := rfl

/-- The schedule has `1 + 7 + 7 + 49 = 64` supports. -/
theorem allSupports_length : (allSupports L).length = 64 := by
  simp [allSupports, crossSupports_eq, lowSupports_eq, highSupports_eq]

/-- **★ The 64 supports are DISTINCT.**  (Structural: the schedule reduces — via the `{0,1,2}`/`{3,4,5}`
    partition baked into `lowMonos`/`highMonos` — to the concrete Fin-6 support list, checked by the
    kernel.) -/
theorem allSupports_nodup : (allSupports L).Nodup := by
  rw [allSupports, crossSupports_eq, lowSupports_eq, highSupports_eq]; decide

/-- **★ THE SUPPORT DECOMPOSITION.**  The write schedule enumerates EVERY subset of `Fin 6` exactly
    once: `∅ ++ low ++ high ++ (low × high).map ∪` is `univ.powerset`. -/
theorem allSupports_toFinset : (allSupports L).toFinset = Finset.univ.powerset := by
  rw [allSupports, crossSupports_eq, lowSupports_eq, highSupports_eq]; decide

/-! ## §2.  The control-condition bridge: control fires ⇔ support ⊆ decoded on-set. -/

/-- `monoVal` is `true` iff every address wire of the support is on. -/
theorem monoVal_eq_true_iff (S : Finset (Fin 6)) (f : Nat → Bool) :
    monoVal L S f = true ↔ ∀ i ∈ S, f (L.addr i) = true := by
  classical
  induction S using Finset.induction with
  | empty => simp [monoVal]
  | insert x t hx ih =>
      rw [monoVal, Finset.fold_insert hx, Bool.and_eq_true]
      simp only [monoVal] at ih
      rw [ih]; constructor
      · rintro ⟨hxv, hall⟩ i hi
        rcases Finset.mem_insert.mp hi with h | h
        · subst h; exact hxv
        · exact hall i h
      · intro hall
        exact ⟨hall x (Finset.mem_insert_self _ _), fun i hi => hall i (Finset.mem_insert_of_mem hi)⟩

/-- **★ CONTROL ⇔ SUPPORT INCLUSION.**  A monomial's control (`monoVal`) fires iff its support is
    contained in the decoded on-set `wireSubsetAt L.addrPos 6 f` — the bridge that turns each write's
    control condition into ANF support inclusion. -/
theorem monoVal_iff_subset (S : Finset (Fin 6)) (f : Nat → Bool) :
    monoVal L S f = true ↔ S ⊆ wireSubsetAt L.addrPos 6 f := by
  rw [monoVal_eq_true_iff]
  constructor
  · intro h i hi; rw [mem_wireSubsetAt, L.addrPos_eq]; exact h i hi
  · intro h i hi; have := h hi; rw [mem_wireSubsetAt, L.addrPos_eq] at this; exact this

/-! ## §3.  Fold-level preservation: the write folds preserve address / product wires + scratch. -/

/-- A `List.foldl` of stages, each preserving `x`, preserves `x`. -/
theorem foldl_frame {α : Type*} (φ : α → (Nat → Bool) → (Nat → Bool)) (x : Nat) :
    ∀ (items : List α) (f : Nat → Bool),
      (∀ a ∈ items, ∀ g : Nat → Bool, φ a g x = g x) →
      items.foldl (fun g a => φ a g) f x = f x := by
  intro items
  induction items with
  | nil => intro f _; rfl
  | cons a rest ih =>
      intro f h
      rw [List.foldl_cons, ih (φ a f) (fun a' ha' g => h a' (List.mem_cons_of_mem a ha') g),
          h a (List.mem_cons_self ..) f]

theorem addr_notMem_wordTargets (T S) (i : Fin 6) : L.addr i ∉ L.wordTargets T S := by
  intro h; obtain ⟨j, hj⟩ := L.mem_wordTargets h; exact (L.addr_ne_word i j) hj
theorem prod_notMem_wordTargets (T S) (k : Fin 8) : L.prod k ∉ L.wordTargets T S := by
  intro h; obtain ⟨j, hj⟩ := L.mem_wordTargets h; exact (L.prod_ne_word k j) hj
theorem scratch_notMem_wordTargets (T S) : L.scratch ∉ L.wordTargets T S := by
  intro h; obtain ⟨j, hj⟩ := L.mem_wordTargets h; exact (L.word_ne_scratch j) hj.symm

/-- The net action functions of the one-sided and cross write components.  (`reducible` so they
    unfold during `rw`-unification against the raw forms the component channels produce.) -/
@[reducible] def lowOnlyAction (T : Nat → Nat) (f : Nat → Bool) : Nat → Bool :=
  L.lowMonos.foldl (fun g m => oneSidedPhi L T m g) f
@[reducible] def highOnlyAction (T : Nat → Nat) (f : Nat → Bool) : Nat → Bool :=
  L.highMonos.foldl (fun g m => oneSidedPhi L T m g) f
@[reducible] def crossAction (T : Nat → Nat) (f : Nat → Bool) : Nat → Bool :=
  (crossIdx L).foldl (fun g p => crossPhi L T p g) f

/-- **★ The one-sided (low/high) write folds preserve address, product and scratch wires.** -/
theorem lowOnlyAction_addr (T f) (i : Fin 6) : lowOnlyAction L T f (L.addr i) = f (L.addr i) :=
  foldl_frame (fun m g => oneSidedPhi L T m g) _ L.lowMonos f
    (fun m _ g => oneSidedPhi_frame L T m g _ (addr_notMem_wordTargets L T m.2 i))
theorem lowOnlyAction_prod (T f) (k : Fin 8) : lowOnlyAction L T f (L.prod k) = f (L.prod k) :=
  foldl_frame (fun m g => oneSidedPhi L T m g) _ L.lowMonos f
    (fun m _ g => oneSidedPhi_frame L T m g _ (prod_notMem_wordTargets L T m.2 k))
theorem lowOnlyAction_scratch (T f) : lowOnlyAction L T f L.scratch = f L.scratch :=
  foldl_frame (fun m g => oneSidedPhi L T m g) _ L.lowMonos f
    (fun m _ g => oneSidedPhi_frame L T m g _ (scratch_notMem_wordTargets L T m.2))
theorem highOnlyAction_addr (T f) (i : Fin 6) : highOnlyAction L T f (L.addr i) = f (L.addr i) :=
  foldl_frame (fun m g => oneSidedPhi L T m g) _ L.highMonos f
    (fun m _ g => oneSidedPhi_frame L T m g _ (addr_notMem_wordTargets L T m.2 i))
theorem highOnlyAction_prod (T f) (k : Fin 8) : highOnlyAction L T f (L.prod k) = f (L.prod k) :=
  foldl_frame (fun m g => oneSidedPhi L T m g) _ L.highMonos f
    (fun m _ g => oneSidedPhi_frame L T m g _ (prod_notMem_wordTargets L T m.2 k))
theorem highOnlyAction_scratch (T f) : highOnlyAction L T f L.scratch = f L.scratch :=
  foldl_frame (fun m g => oneSidedPhi L T m g) _ L.highMonos f
    (fun m _ g => oneSidedPhi_frame L T m g _ (scratch_notMem_wordTargets L T m.2))

/-- **★ The 49-cross write fold preserves address and product wires, and returns scratch to 0.** -/
theorem crossAction_addr (T f) (i : Fin 6) : crossAction L T f (L.addr i) = f (L.addr i) :=
  foldl_frame (fun p g => crossPhi L T p g) _ (crossIdx L) f
    (fun p _ g => crossPhi_frame L T p g _ (L.addr_ne_scratch i) (addr_notMem_wordTargets L T _ i))
theorem crossAction_prod (T f) (k : Fin 8) : crossAction L T f (L.prod k) = f (L.prod k) :=
  foldl_frame (fun p g => crossPhi L T p g) _ (crossIdx L) f
    (fun p _ g => crossPhi_frame L T p g _ (L.prod_ne_scratch k) (prod_notMem_wordTargets L T _ k))
theorem crossAction_scratch (T f) (hf : f L.scratch = false) : crossAction L T f L.scratch = false :=
  crossFold_scratch_clean L T f hf

end FormalRV.Arithmetic.PowerProductLookup

/-!
  ## ANTI-CHEAT GATE — axiom-clean (⊆ {propext, Classical.choice, Quot.sound}).
-/
#verify_clean FormalRV.Arithmetic.PowerProductLookup.allSupports_length
#verify_clean FormalRV.Arithmetic.PowerProductLookup.allSupports_nodup
#verify_clean FormalRV.Arithmetic.PowerProductLookup.allSupports_toFinset
#verify_clean FormalRV.Arithmetic.PowerProductLookup.monoVal_iff_subset
#verify_clean FormalRV.Arithmetic.PowerProductLookup.foldl_frame
#verify_clean FormalRV.Arithmetic.PowerProductLookup.lowOnlyAction_addr
#verify_clean FormalRV.Arithmetic.PowerProductLookup.lowOnlyAction_prod
#verify_clean FormalRV.Arithmetic.PowerProductLookup.lowOnlyAction_scratch
#verify_clean FormalRV.Arithmetic.PowerProductLookup.highOnlyAction_addr
#verify_clean FormalRV.Arithmetic.PowerProductLookup.highOnlyAction_prod
#verify_clean FormalRV.Arithmetic.PowerProductLookup.highOnlyAction_scratch
#verify_clean FormalRV.Arithmetic.PowerProductLookup.crossAction_addr
#verify_clean FormalRV.Arithmetic.PowerProductLookup.crossAction_prod
#verify_clean FormalRV.Arithmetic.PowerProductLookup.crossAction_scratch
