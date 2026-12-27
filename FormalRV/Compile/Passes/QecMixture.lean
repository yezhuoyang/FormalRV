import FormalRV.Compile.Passes.QecSemantics

/-!
# Mixtures of branches

A per-statement semantics produces one branch per internal measurement outcome, so the eight
statements of a surgery block produce `2^(2·rounds + checks·rounds + 1)` branches where the
source measurement produces two.  They are compared as classical–quantum mixtures: for every
classical configuration, the sum of the quantum parts of the branches in that configuration.
Branches of weight zero contribute nothing, and branches with equal configurations add.

The congruence `mix_flatMap_congr` is what lets a proof replace a long branch list by a short
one with the same mixture and keep computing: every statement of the R1 fragment acts on a
branch through its configuration and an additive map on its quantum part (`Kernel`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.QecSemantics

open Matrix Classical FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker

variable {d : Type*}

/-- The quantum part of a branch: the blocks and the surgery helper. -/
abbrev Q (d : Type*) := Matrix (d × Fin 2) (d × Fin 2) ℂ

@[simp] theorem Config.with_config (c : Config) (q : Q d) : (c.with q).config = c := rfl
@[simp] theorem Config.with_quantum (c : Config) (q : Q d) : (c.with q).quantum = q := rfl
theorem State.config_with (s : State d) : s.config.with s.quantum = s := rfl

/-- The mixture a branch list denotes. -/
noncomputable def mix (L : List (State d)) (c : Config) : Q d :=
  (L.map fun s ↦ if s.config = c then s.quantum else 0).sum

@[simp] theorem mix_nil (c : Config) : mix ([] : List (State d)) c = 0 := rfl

theorem mix_cons (s : State d) (L : List (State d)) (c : Config) :
    mix (s :: L) c = (if s.config = c then s.quantum else 0) + mix L c := by
  simp [mix]

theorem mix_append (L L' : List (State d)) (c : Config) : mix (L ++ L') c = mix L c + mix L' c := by
  simp [mix]

/-- A branch of weight zero contributes nothing. -/
theorem mix_cons_zero (c0 : Config) (L : List (State d)) :
    mix (c0.with (0 : Q d) :: L) = mix L := by
  funext c; rw [mix_cons]; split <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- Two branches with equal configurations add. -/
theorem mix_cons_cons_same (c0 : Config) (x y : Q d) (L : List (State d)) :
    mix (c0.with x :: c0.with y :: L) = mix (c0.with (x + y) :: L) := by
  funext c; simp only [mix_cons, Config.with_config, Config.with_quantum]
  split <;> simp [add_assoc]

/-! ## Kernels -/

/-- A step described by its action on configurations: each output configuration carries an
additive map on the quantum part. -/
abbrev Kernel (d : Type*) := Config → List (Config × (Q d → Q d))

def Kernel.Additive (K : Kernel d) : Prop :=
  ∀ c p, p ∈ K c → ∀ x y, p.2 (x + y) = p.2 x + p.2 y

def Kernel.apply (K : Kernel d) (s : State d) : List (State d) :=
  (K s.config).map fun p ↦ p.1.with (p.2 s.quantum)

/-- On branches whose configuration satisfies `P`, `f` is the step the kernel describes. -/
def ImplementsOn (P : Config → Prop) (f : Step d) (K : Kernel d) : Prop :=
  ∀ s, P s.config → f s = .ok (K.apply s)

/-- `f` is the kernel's step everywhere, and never fails. -/
def Implements (f : Step d) (K : Kernel d) : Prop := ImplementsOn (fun _ ↦ True) f K

theorem collect_implementsOn {P : Config → Prop} {f : Step d} {K : Kernel d}
    (h : ImplementsOn P f K) :
    ∀ L : List (State d), (∀ s ∈ L, P s.config) → collect f L = .ok (L.flatMap K.apply)
  | [], _ => rfl
  | s :: L, hL => by
      simp only [collect, h s (hL s (List.mem_cons_self ..)),
        collect_implementsOn h L (fun t ht ↦ hL t (List.mem_cons_of_mem s ht)),
        List.flatMap_cons]

theorem Kernel.map_zero {K : Kernel d} (hK : K.Additive) {c : Config} {p : Config × (Q d → Q d)}
    (hp : p ∈ K c) : p.2 0 = 0 := by
  have h := hK c p hp 0 0
  simp only [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- What one configuration class contributes to one output configuration. -/
noncomputable def Kernel.weight (K : Kernel d) (c' : Config) (c : Config) (q : Q d) : Q d :=
  ((K c).map fun p ↦ if p.1 = c' then p.2 q else 0).sum

set_option backward.isDefEq.respectTransparency false in
theorem mix_apply (K : Kernel d) (s : State d) (c' : Config) :
    mix (K.apply s) c' = K.weight c' s.config s.quantum := by
  simp only [mix, Kernel.apply, Kernel.weight, List.map_map, Function.comp_def,
    Config.with_config, Config.with_quantum]

theorem Kernel.weight_add {K : Kernel d} (hK : K.Additive) (c' c : Config) (x y : Q d) :
    K.weight c' c (x + y) = K.weight c' c x + K.weight c' c y := by
  simp only [Kernel.weight]
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p hp
  split
  · exact hK c p hp x y
  · simp

theorem Kernel.weight_zero {K : Kernel d} (hK : K.Additive) (c' c : Config) :
    K.weight c' c 0 = 0 := by
  simp only [Kernel.weight]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  split
  · exact Kernel.map_zero hK hp
  · rfl

/-- A zero-weight branch has a zero-weight image. -/
theorem mix_apply_zero {K : Kernel d} (hK : K.Additive) (c0 : Config) :
    mix (K.apply (c0.with (0 : Q d))) = 0 := by
  funext c'; rw [mix_apply]; exact Kernel.weight_zero hK c' c0

/-- **Grouping.**  Summing an additive-in-quantum function over a branch list is summing it over
the configuration classes of the list's mixture. -/
theorem sum_group {K : Kernel d} (hK : K.Additive) (c' : Config) :
    ∀ (L : List (State d)) (F : Finset Config), (∀ s ∈ L, s.config ∈ F) →
      (L.map fun s ↦ K.weight c' s.config s.quantum).sum =
        ∑ c ∈ F, K.weight c' c (mix L c)
  | [], F, _ => by simp [Kernel.weight_zero hK]
  | s :: L, F, hF => by
      rw [List.map_cons, List.sum_cons,
        sum_group hK c' L F (fun t ht ↦ hF t (List.mem_cons_of_mem s ht))]
      simp only [mix_cons, Kernel.weight_add hK, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single s.config]
      · simp
      · intro c _ hc
        rw [ite_eq_right (Ne.symm hc), Kernel.weight_zero hK]
      · intro h; exact absurd (hF s (List.mem_cons_self ..)) h

theorem mix_flatMap (K : Kernel d) (L : List (State d)) (c' : Config) :
    mix (L.flatMap K.apply) c' = (L.map fun s ↦ K.weight c' s.config s.quantum).sum := by
  induction L with
  | nil => rfl
  | cons s L ih => rw [List.flatMap_cons, mix_append, ih, mix_apply]; simp

/-- **Congruence.**  Equal mixtures in, equal mixtures out. -/
theorem mix_flatMap_congr {K : Kernel d} (hK : K.Additive) {L L' : List (State d)}
    (h : mix L = mix L') : mix (L.flatMap K.apply) = mix (L'.flatMap K.apply) := by
  funext c'
  let F : Finset Config := (L.map State.config).toFinset ∪ (L'.map State.config).toFinset
  have hL : ∀ s ∈ L, s.config ∈ F := fun s hs ↦
    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hs))
  have hL' : ∀ s ∈ L', s.config ∈ F := fun s hs ↦
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hs))
  rw [mix_flatMap, mix_flatMap, sum_group hK c' L F hL, sum_group hK c' L' F hL', h]

/-! ## Composition -/

/-- Run `J` after `K` on every output. -/
def Kernel.andThen (K J : Kernel d) : Kernel d := fun c ↦
  (K c).flatMap fun p ↦ (J p.1).map fun q ↦ (q.1, q.2 ∘ p.2)

theorem Kernel.andThen_additive {K J : Kernel d} (hK : K.Additive) (hJ : J.Additive) :
    (K.andThen J).Additive := by
  intro c q hq x y
  simp only [Kernel.andThen, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨p, hp, r, hr, rfl⟩ := hq
  simp only [Function.comp_apply, hK c p hp x y, hJ p.1 r hr]

theorem Kernel.apply_andThen (K J : Kernel d) (s : State d) :
    (K.andThen J).apply s = (K.apply s).flatMap J.apply := by
  simp only [Kernel.apply, Kernel.andThen, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def, Config.with_config, Config.with_quantum]

theorem implements_follow {f g : Step d} {K J : Kernel d} (hf : Implements f K)
    (hg : Implements g J) : Implements (fun s ↦ follow (f s) g) (K.andThen J) := by
  intro s _
  simp only [follow, hf s trivial,
    collect_implementsOn hg _ (fun _ _ ↦ trivial), Kernel.apply_andThen]

/-- The kernel of a quantum-free relabelling (or of `pure`). -/
def Kernel.relabel (σ : Config → Config) : Kernel d := fun c ↦ [(σ c, id)]

theorem Kernel.relabel_additive (σ : Config → Config) : (Kernel.relabel (d := d) σ).Additive := by
  intro c p hp x y
  simp only [Kernel.relabel, List.mem_singleton] at hp
  subst hp; rfl

theorem implements_pure : Implements (pureStep (d := d)) (Kernel.relabel id) := by
  intro s _; rfl

theorem flatMap_relabel_id (L : List (State d)) :
    L.flatMap (Kernel.relabel (d := d) id).apply = L := by
  induction L with
  | nil => rfl
  | cons s L ih => simp only [List.flatMap_cons, ih]; rfl

theorem follow_pure (s : State d) (f : Step d) : follow (pureStep s) f = f s := by
  simp only [follow, pureStep, collect]
  cases f s <;> simp

/-! ## Measurements -/

variable [Fintype d] [DecidableEq d]

noncomputable def Kernel.measure (O : Q d) (σ : Bool → Config → Config) : Kernel d := fun c ↦
  [(σ false c, fun q ↦ extractCheck O q false), (σ true c, fun q ↦ extractCheck O q true)]

theorem extractCheck_add (O x y : Q d) (b : Bool) :
    extractCheck O (x + y) b = extractCheck O x b + extractCheck O y b := by
  simp only [extractCheck, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, discardAncilla_add]

theorem Kernel.measure_additive (O : Q d) (σ : Bool → Config → Config) :
    (Kernel.measure O σ).Additive := by
  intro c p hp x y
  simp only [Kernel.measure, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact extractCheck_add O x y _

theorem implements_measureInto (O : Q d) (σ : Bool → Config → Config) :
    Implements (measureInto O σ) (Kernel.measure O σ) := by
  intro s _; rfl

noncomputable def Kernel.schedule : List (Q d × (Bool → Config → Config)) → Kernel d
  | [] => Kernel.relabel id
  | (O, σ) :: rest => (Kernel.measure O σ).andThen (Kernel.schedule rest)

theorem Kernel.schedule_additive : ∀ sched : List (Q d × (Bool → Config → Config)),
    (Kernel.schedule sched).Additive
  | [] => Kernel.relabel_additive id
  | (O, σ) :: rest => Kernel.andThen_additive (Kernel.measure_additive O σ)
      (Kernel.schedule_additive rest)

theorem implements_measureSeq : ∀ sched : List (Q d × (Bool → Config → Config)),
    Implements (measureSeq sched) (Kernel.schedule sched)
  | [] => implements_pure
  | (O, σ) :: rest => implements_follow (implements_measureInto O σ) (implements_measureSeq rest)

theorem Kernel.schedule_append : ∀ (xs ys : List (Q d × (Bool → Config → Config))) (s : State d),
    (Kernel.schedule (xs ++ ys)).apply s =
      ((Kernel.schedule xs).apply s).flatMap (Kernel.schedule ys).apply
  | [], ys, s => by
      simp only [List.nil_append, Kernel.schedule, Kernel.apply, Kernel.relabel, List.map_cons,
        List.map_nil, id, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
  | (O, σ) :: xs, ys, s => by
      simp only [List.cons_append, Kernel.schedule, Kernel.apply_andThen, List.flatMap_assoc]
      congr 1
      funext t
      exact Kernel.schedule_append xs ys t

/-- A schedule every measurement of which is deterministic `false` on `σq`: one branch, the
destinations all written `false`. -/
theorem schedule_fixed (σq : Q d) :
    ∀ (sched : List (Q d × (Bool → Config → Config))) (c : Config),
      (∀ p ∈ sched, extractCheck p.1 σq false = σq ∧ extractCheck p.1 σq true = 0) →
      mix ((Kernel.schedule sched).apply (c.with σq)) =
        mix [(sched.foldl (fun c p ↦ p.2 false c) c).with σq]
  | [], c, _ => rfl
  | (O, σ) :: rest, c, h => by
      obtain ⟨hf, ht⟩ := h (O, σ) (List.mem_cons_self ..)
      have hrest := fun p hp ↦ h p (List.mem_cons_of_mem _ hp)
      simp only [Kernel.schedule, Kernel.apply_andThen]
      simp only [Kernel.apply, Kernel.measure, List.map_cons, List.map_nil, Config.with_config,
        Config.with_quantum, hf, ht, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.foldl_cons]
      funext c'
      rw [mix_append]
      have hz := congrFun (mix_apply_zero (Kernel.schedule_additive rest) (σ true c)) c'
      simp only [Kernel.apply, Config.with_config, Config.with_quantum] at hz
      rw [hz, Pi.zero_apply, add_zero]
      have := congrFun (schedule_fixed σq rest (σ false c) hrest) c'
      simpa only [Kernel.apply, Config.with_config, Config.with_quantum] using! this

end FormalRV.Compile.Passes.QecSemantics
