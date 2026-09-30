import FormalRV.Compile.SysPasses.Syscall
import FormalRV.Compile.SysPasses.Reorder

/-!
# Scheduling preserves the system-call discipline

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.4, §4.6.

`Syscall.check_runs` establishes the discipline in *program order*; the machine observes the
*time order* the scheduler chose.  This module defines when two operations interfere in the
system-call machine (`Interferes`), proves that operations that do not interfere commute
(`commute_of_indep`), and instantiates `Reorder.run_time_order`: a segment whose schedule keeps
every interfering pair in time order runs in time order exactly as in program order
(`time_order_runs`).

Interference, one direction (`Interferes a b`: running `a` may change what `b` sees or does):

* `a` changes the membership of a group `g` (a request, release, or factory workspace) and `b`
  reads or changes it (a qubit of `g`, a request/release/workspace of `g`, a call receiving `g`);
* `a` removes or adds routes that `b` needs or changes: `a` is a route meeting `b`'s route, a
  group change touching `b`'s licensing route, or a call (which ends every route) while `b`
  is a gate or a route.

The scheduler's dependences (`sysc_schedule.ml`: shared qubits, a gate reading its route's
qubits, a route/request/release writing its qubits) include every interfering pair.
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.SyscallOrder

open FormalRV.Compile.SysPasses.Syscall
open FormalRV.Compile.SysPasses.Reorder (runL Commute)

/-- The groups whose membership an operation's guard reads. -/
def readsGroups : Op → List ℕ
  | .req g | .rel g => [g]
  | .route qs | .use qs => qs.filterMap owner
  | .gate2 a b r => [a, b].filterMap owner ++ r.filterMap owner
  | .magic out w => out.filterMap owner ++ [w]
  | .classical => []
  | .call reads => reads

/-- The groups whose membership an operation changes. -/
def writesGroup : Op → Option ℕ
  | .req g | .rel g => some g
  | .magic _ w => some w
  | _ => none

/-- `a` may change what `b` sees or does. -/
def Interferes (a b : Op) : Prop :=
  (∃ g, writesGroup a = some g ∧ g ∈ readsGroups b) ∨
  (match a, b with
   | .route qs, .route qs' => ∃ q ∈ qs, q ∈ qs'
   | .route qs, .gate2 _ _ r => Meets r qs ∨ r = qs
   | .call _, .gate2 _ _ _ => True
   | .call _, .route _ => True
   | _, _ => False)

/-- Two operations are independent when neither interferes with the other. -/
def Indep (a b : Op) : Prop := ¬ Interferes a b ∧ ¬ Interferes b a

/-- Every operation is a guard and an effect. -/
def guard (s : St) : Op → Prop
  | .req g => g ∉ s.live
  | .rel g => g ∈ s.live
  | .route qs => ∀ q ∈ qs, Usable s.live q
  | .gate2 a b r => Usable s.live a ∧ Usable s.live b ∧ r ∈ s.routes ∧ a ∈ r ∧ b ∈ r
  | .use qs => ∀ q ∈ qs, Usable s.live q
  | .magic out w => (∀ q ∈ out, Usable s.live q) ∧ w ∉ s.live
  | .classical => True
  | .call reads => ∀ g ∈ reads, g ∈ s.live

instance (s : St) (o : Op) : Decidable (guard s o) := by
  cases o <;> unfold guard <;> infer_instance

def effect (s : St) : Op → St
  | .req g => ⟨insert g s.live, keepGroup s.routes g⟩
  | .rel g => ⟨s.live.erase g, keepGroup s.routes g⟩
  | .route qs => ⟨s.live, insert qs (keepRoutes s.routes qs)⟩
  | .magic _ w => ⟨insert w s.live, keepGroup s.routes w⟩
  | .call _ => ⟨s.live, ∅⟩
  | _ => s

theorem step_eq (s : St) (o : Op) : step s o = if guard s o then some (effect s o) else none := by
  cases o <;> simp [step, guard, effect]

/-- The commutation criterion: each operation leaves the other's guard alone and the effects
commute. -/
theorem commute_of {a b : Op}
    (hga : ∀ s, guard (effect s b) a ↔ guard s a)
    (hgb : ∀ s, guard (effect s a) b ↔ guard s b)
    (hf : ∀ s, effect (effect s a) b = effect (effect s b) a) :
    Commute step a b := by
  intro s
  simp only [runL, step_eq]
  by_cases ha : guard s a <;> by_cases hb : guard s b <;>
    simp [ha, hb, hga, hgb, hf]

/-! ## Guards read only their groups and their licensing route -/

theorem usable_congr {L L' : Finset ℕ} {q : Qubit}
    (h : ∀ g, owner q = some g → (g ∈ L ↔ g ∈ L')) : Usable L q ↔ Usable L' q := by
  unfold Usable
  constructor
  · intro hu g hg; exact (h g hg).mp (hu g hg)
  · intro hu g hg; exact (h g hg).mpr (hu g hg)

theorem all_usable_congr {L L' : Finset ℕ} {qs : List Qubit}
    (h : ∀ g ∈ qs.filterMap owner, (g ∈ L ↔ g ∈ L')) :
    (∀ q ∈ qs, Usable L q) ↔ (∀ q ∈ qs, Usable L' q) := by
  constructor
  · intro hu q hq
    exact (usable_congr (fun g hg => h g (List.mem_filterMap.mpr ⟨q, hq, hg⟩))).mp (hu q hq)
  · intro hu q hq
    exact (usable_congr (fun g hg => h g (List.mem_filterMap.mpr ⟨q, hq, hg⟩))).mpr (hu q hq)

/-- A guard depends on the live groups only through the groups it reads, and on the routes
only through a gate's licensing route. -/
theorem guard_congr (a : Op) {s s' : St}
    (hl : ∀ g ∈ readsGroups a, (g ∈ s.live ↔ g ∈ s'.live))
    (hr : ∀ x y r, a = .gate2 x y r → (r ∈ s.routes ↔ r ∈ s'.routes)) :
    guard s a ↔ guard s' a := by
  cases a with
  | req g => simp only [guard, readsGroups] at hl ⊢; rw [hl g (by simp)]
  | rel g => simp only [guard, readsGroups] at hl ⊢; exact hl g (by simp)
  | route qs => simp only [guard, readsGroups] at hl ⊢; exact all_usable_congr hl
  | use qs => simp only [guard, readsGroups] at hl ⊢; exact all_usable_congr hl
  | gate2 x y r =>
      simp only [guard, readsGroups] at hl ⊢
      have hx : Usable s.live x ↔ Usable s'.live x := usable_congr (fun g hg =>
        hl g (List.mem_append_left _ (List.mem_filterMap.mpr ⟨x, by simp, hg⟩)))
      have hy : Usable s.live y ↔ Usable s'.live y := usable_congr (fun g hg =>
        hl g (List.mem_append_left _ (List.mem_filterMap.mpr ⟨y, by simp, hg⟩)))
      rw [hx, hy, hr x y r rfl]
  | magic out w =>
      simp only [guard, readsGroups] at hl ⊢
      rw [all_usable_congr (fun g hg => hl g (List.mem_append_left _ hg)), hl w (by simp)]
  | classical => simp [guard]
  | call reads =>
      simp only [guard, readsGroups] at hl ⊢
      constructor
      · intro h g hg; exact (hl g hg).mp (h g hg)
      · intro h g hg; exact (hl g hg).mpr (h g hg)

/-- Membership of every group other than the one `b` writes is unchanged by `b`. -/
theorem effect_live_mem (s : St) (b : Op) (g : ℕ) (hg : writesGroup b ≠ some g) :
    g ∈ (effect s b).live ↔ g ∈ s.live := by
  cases b <;> simp_all [effect, writesGroup, Finset.mem_insert, Finset.mem_erase, eq_comm]

/-- A licensing route `r` survives `b` exactly when it was there, unless `b` interferes. -/
theorem effect_route_mem (s : St) (b : Op) (x y : Qubit) (r : List Qubit)
    (hni : ¬ Interferes b (.gate2 x y r)) :
    r ∈ (effect s b).routes ↔ r ∈ s.routes := by
  simp only [Interferes, not_or, not_exists, not_and] at hni
  obtain ⟨hw, hm⟩ := hni
  cases b with
  | req g =>
      have : ¬ TouchesGroup r g := by
        rintro ⟨q, hq, ho⟩
        exact hw g rfl (by simp [readsGroups]; exact Or.inr ⟨q, hq, ho⟩)
      simp [effect, keepGroup, this]
  | rel g =>
      have : ¬ TouchesGroup r g := by
        rintro ⟨q, hq, ho⟩
        exact hw g rfl (by simp [readsGroups]; exact Or.inr ⟨q, hq, ho⟩)
      simp [effect, keepGroup, this]
  | magic out w =>
      have : ¬ TouchesGroup r w := by
        rintro ⟨q, hq, ho⟩
        exact hw w rfl (by simp [readsGroups]; exact Or.inr ⟨q, hq, ho⟩)
      simp [effect, keepGroup, this]
  | route qs =>
      simp only [not_or] at hm
      simp [effect, keepRoutes, hm.1, hm.2]
  | call _ => simp at hm
  | gate2 _ _ _ => simp [effect]
  | use _ => simp [effect]
  | classical => simp [effect]

/-- `b` does not change `a`'s guard unless it interferes with `a`. -/
theorem guard_effect (s : St) (a b : Op) (hni : ¬ Interferes b a) :
    guard (effect s b) a ↔ guard s a := by
  apply guard_congr
  · intro g hg
    apply effect_live_mem
    intro hw
    exact hni (Or.inl ⟨g, hw, hg⟩)
  · intro x y r ha
    subst ha
    exact effect_route_mem s b x y r hni

/-! ## Effects of independent operations commute -/

theorem st_ext {s t : St} (h1 : s.live = t.live) (h2 : s.routes = t.routes) : s = t := by
  cases s; cases t; simp_all

theorem keepGroup_comm (R : Finset (List Qubit)) (g h : ℕ) :
    keepGroup (keepGroup R g) h = keepGroup (keepGroup R h) g := by
  simp only [keepGroup, Finset.filter_filter]; congr 1; ext r; exact And.comm

theorem keepRoutes_keepGroup (R : Finset (List Qubit)) (qs : List Qubit) (g : ℕ) :
    keepRoutes (keepGroup R g) qs = keepGroup (keepRoutes R qs) g := by
  simp only [keepRoutes, keepGroup, Finset.filter_filter]; congr 1; ext r; exact And.comm

theorem keepRoutes_comm (R : Finset (List Qubit)) (qs qs' : List Qubit) :
    keepRoutes (keepRoutes R qs) qs' = keepRoutes (keepRoutes R qs') qs := by
  simp only [keepRoutes, Finset.filter_filter]; congr 1; ext r; exact And.comm

theorem keepGroup_insert (R : Finset (List Qubit)) (qs : List Qubit) (g : ℕ)
    (h : ¬ TouchesGroup qs g) : keepGroup (insert qs R) g = insert qs (keepGroup R g) := by
  simp [keepGroup, Finset.filter_insert, h]

theorem keepRoutes_insert (R : Finset (List Qubit)) (qs qs' : List Qubit)
    (h : ¬ Meets qs qs') : keepRoutes (insert qs R) qs' = insert qs (keepRoutes R qs') := by
  simp [keepRoutes, Finset.filter_insert, h]

/-- The group a writer changes is not one its partner reads. -/
theorem writes_not_read {a b : Op} {g : ℕ} (hw : writesGroup a = some g)
    (hni : ¬ Interferes a b) : g ∉ readsGroups b := fun h => hni (Or.inl ⟨g, hw, h⟩)

theorem not_touch_of_not_read {qs : List Qubit} {g : ℕ} (h : g ∉ qs.filterMap owner) :
    ¬ TouchesGroup qs g := by
  rintro ⟨q, hq, ho⟩; exact h (List.mem_filterMap.mpr ⟨q, hq, ho⟩)

/-- The groups two writers change differ when neither interferes with the other. -/
theorem ne_of_writers {a b : Op} {g h : ℕ} (hga : writesGroup a = some g)
    (hgb : writesGroup b = some h) (hab : ¬ Interferes a b) : g ≠ h := by
  intro e; subst e
  apply hab; left; refine ⟨g, hga, ?_⟩
  cases b <;> simp_all [writesGroup, readsGroups]

/-- Effects of independent operations commute. -/
theorem effect_comm (s : St) (a b : Op) (hab : ¬ Interferes a b) (hba : ¬ Interferes b a) :
    effect (effect s a) b = effect (effect s b) a := by
  have hne : ∀ g h, writesGroup a = some g → writesGroup b = some h → g ≠ h :=
    fun g h hg hh => ne_of_writers hg hh hab
  have hnr : ∀ g, writesGroup a = some g → g ∉ readsGroups b := fun g hg => writes_not_read hg hab
  have hnr' : ∀ g, writesGroup b = some g → g ∉ readsGroups a := fun g hg => writes_not_read hg hba
  cases a with
  | gate2 _ _ _ => cases b <;> rfl
  | use _ => cases b <;> rfl
  | classical => cases b <;> rfl
  | req g =>
      cases b with
      | gate2 _ _ _ | use _ | classical => rfl
      | req h' => exact st_ext (Finset.insert_comm _ _ _) (keepGroup_comm _ _ _)
      | rel h' =>
          have := hne g h' rfl rfl
          exact st_ext (Finset.erase_insert_of_ne this) (keepGroup_comm _ _ _)
      | magic out w =>
          exact st_ext (Finset.insert_comm _ _ _) (keepGroup_comm _ _ _)
      | route qs =>
          have ht : ¬ TouchesGroup qs g :=
            not_touch_of_not_read (by simpa [readsGroups] using hnr g rfl)
          refine st_ext rfl ?_
          show insert qs (keepRoutes (keepGroup s.routes g) qs) =
            keepGroup (insert qs (keepRoutes s.routes qs)) g
          rw [keepGroup_insert _ _ _ ht, keepRoutes_keepGroup]
      | call reads =>
          refine st_ext rfl ?_
          show (∅ : Finset (List Qubit)) = keepGroup ∅ g
          simp [keepGroup]
  | rel g =>
      cases b with
      | gate2 _ _ _ | use _ | classical => rfl
      | req h' =>
          have := hne g h' rfl rfl
          exact st_ext (Finset.erase_insert_of_ne (Ne.symm this)).symm (keepGroup_comm _ _ _)
      | rel h' => exact st_ext (Finset.erase_right_comm) (keepGroup_comm _ _ _)
      | magic out w =>
          have := hne g w rfl rfl
          exact st_ext (Finset.erase_insert_of_ne (Ne.symm this)).symm (keepGroup_comm _ _ _)
      | route qs =>
          have ht : ¬ TouchesGroup qs g :=
            not_touch_of_not_read (by simpa [readsGroups] using hnr g rfl)
          refine st_ext rfl ?_
          show insert qs (keepRoutes (keepGroup s.routes g) qs) =
            keepGroup (insert qs (keepRoutes s.routes qs)) g
          rw [keepGroup_insert _ _ _ ht, keepRoutes_keepGroup]
      | call reads =>
          refine st_ext rfl ?_
          show (∅ : Finset (List Qubit)) = keepGroup ∅ g
          simp [keepGroup]
  | magic out w =>
      cases b with
      | gate2 _ _ _ | use _ | classical => rfl
      | req h' => exact st_ext (Finset.insert_comm _ _ _) (keepGroup_comm _ _ _)
      | rel h' =>
          have := hne w h' rfl rfl
          exact st_ext (Finset.erase_insert_of_ne this) (keepGroup_comm _ _ _)
      | magic out' w' => exact st_ext (Finset.insert_comm _ _ _) (keepGroup_comm _ _ _)
      | route qs =>
          have ht : ¬ TouchesGroup qs w :=
            not_touch_of_not_read (by simpa [readsGroups] using hnr w rfl)
          refine st_ext rfl ?_
          show insert qs (keepRoutes (keepGroup s.routes w) qs) =
            keepGroup (insert qs (keepRoutes s.routes qs)) w
          rw [keepGroup_insert _ _ _ ht, keepRoutes_keepGroup]
      | call reads =>
          refine st_ext rfl ?_
          show (∅ : Finset (List Qubit)) = keepGroup ∅ w
          simp [keepGroup]
  | route qs =>
      cases b with
      | gate2 _ _ _ | use _ | classical => rfl
      | req g =>
          have ht : ¬ TouchesGroup qs g :=
            not_touch_of_not_read (by simpa [readsGroups] using hnr' g rfl)
          refine st_ext rfl ?_
          show keepGroup (insert qs (keepRoutes s.routes qs)) g =
            insert qs (keepRoutes (keepGroup s.routes g) qs)
          rw [keepGroup_insert _ _ _ ht, keepRoutes_keepGroup]
      | rel g =>
          have ht : ¬ TouchesGroup qs g :=
            not_touch_of_not_read (by simpa [readsGroups] using hnr' g rfl)
          refine st_ext rfl ?_
          show keepGroup (insert qs (keepRoutes s.routes qs)) g =
            insert qs (keepRoutes (keepGroup s.routes g) qs)
          rw [keepGroup_insert _ _ _ ht, keepRoutes_keepGroup]
      | magic out w =>
          have ht : ¬ TouchesGroup qs w :=
            not_touch_of_not_read (by simpa [readsGroups] using hnr' w rfl)
          refine st_ext rfl ?_
          show keepGroup (insert qs (keepRoutes s.routes qs)) w =
            insert qs (keepRoutes (keepGroup s.routes w) qs)
          rw [keepGroup_insert _ _ _ ht, keepRoutes_keepGroup]
      | route qs' =>
          have h1 : ¬ Meets qs qs' := fun ⟨q, hq, hq'⟩ => hab (Or.inr ⟨q, hq, hq'⟩)
          have h2 : ¬ Meets qs' qs := fun ⟨q, hq, hq'⟩ => hba (Or.inr ⟨q, hq, hq'⟩)
          refine st_ext rfl ?_
          show insert qs' (keepRoutes (insert qs (keepRoutes s.routes qs)) qs') =
            insert qs (keepRoutes (insert qs' (keepRoutes s.routes qs')) qs)
          rw [keepRoutes_insert _ _ _ h1, keepRoutes_insert _ _ _ h2, Finset.insert_comm,
            keepRoutes_comm]
      | call reads => exact absurd (Or.inr trivial) hba
  | call reads =>
      cases b with
      | gate2 _ _ _ | use _ | classical => rfl
      | req g =>
          refine st_ext rfl ?_
          show keepGroup ∅ g = (∅ : Finset (List Qubit))
          simp [keepGroup]
      | rel g =>
          refine st_ext rfl ?_
          show keepGroup ∅ g = (∅ : Finset (List Qubit))
          simp [keepGroup]
      | magic out w =>
          refine st_ext rfl ?_
          show keepGroup ∅ w = (∅ : Finset (List Qubit))
          simp [keepGroup]
      | route qs => exact absurd (Or.inr trivial) hab
      | call reads' => rfl

theorem commute_of_indep (a b : Op) (hab : ¬ Interferes a b) (hba : ¬ Interferes b a) :
    Commute step a b :=
  commute_of (fun s => guard_effect s a b hba) (fun s => guard_effect s b a hab)
    (fun s => effect_comm s a b hab hba)

theorem run_eq_runL (s : St) (tr : List Op) : run s tr = runL step s tr := by
  induction tr generalizing s with
  | nil => rfl
  | cons o os ih => simp only [run, runL]; cases step s o <;> simp [ih]

/-- **Scheduling preserves the system-call discipline.**  In a segment whose positions `l` are in
program order, if every interfering pair keeps its order in time, then executing by start time
(ties in program order) gives exactly the program-order result: the same success or failure of
every route, request, release and use, and the same final state. -/
theorem time_order_runs (ev : ℕ → Op) (start : ℕ → ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·))
    (hsched : ∀ i ∈ l, ∀ j ∈ l, i < j →
      (Interferes (ev i) (ev j) ∨ Interferes (ev j) (ev i)) → start i ≤ start j) (s : St) :
    run s (l.map ev) = run s ((Reorder.timeOrder start l).map ev) := by
  rw [run_eq_runL, run_eq_runL]
  exact Reorder.run_time_order step ev start
    (fun i j => Interferes (ev i) (ev j) ∨ Interferes (ev j) (ev i))
    (fun i j h => h.symm)
    (fun i j h => by
      simp only [not_or] at h
      exact commute_of_indep (ev i) (ev j) h.1 h.2)
    l hl hsched s

end FormalRV.Compile.SysPasses.SyscallOrder
