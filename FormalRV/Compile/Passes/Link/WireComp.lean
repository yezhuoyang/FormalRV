import FormalRV.Compile.Passes.Link.WireMeas

/-!
# Composing two views

A view reads some wires of a register and traces out the rest.  `view_comp` says that reading a
register through one wiring, and the result through another, is reading it through the composite.
`view_resets_dead` says that resetting wires a wiring does not carry changes nothing it reads.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open Matrix
open FormalRV.Compile.Passes.WireView
open FormalRV.Compile.Passes.Fusion (wireOp_mul_same wireOp_one wireOp_add)

variable {k m m2 : Nat}

/-- Wire `e` carries what `η` reads of the wire `ω` reads there. -/
def Wiring.comp (η : Wiring k m) (ω : Wiring m m2) : Wiring k m2 :=
  ⟨fun e ↦ (ω.src e).bind η.src, fun e f u h1 h2 ↦ by
    obtain ⟨w1, a1, b1⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨w2, a2, b2⟩ := Option.bind_eq_some_iff.mp h2
    have := η.inj _ _ _ b1 b2
    subst this
    exact ω.inj _ _ _ a1 a2⟩

theorem comp_lift (η : Wiring k m) (ω : Wiring m m2) (x : Bits k) (a : Bits m) (b : Bits m2) :
    ω.lift (η.lift x a) b = (Wiring.comp η ω).lift x (ω.lift a b) := by
  funext e
  simp only [Wiring.lift, Wiring.comp]
  cases ω.src e with
  | none => rfl
  | some w => simp only [Option.bind_some]

open Classical in
/-- **A view of a view is a view.** -/
theorem view_comp (η : Wiring k m) (ω : Wiring m m2)
    (R : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    η.view (ω.view R) = (Wiring.comp η ω).view R := by
  -- a wire the composite does not carry reads as zero in both
  have hz : ∀ x : Bits k, (Wiring.comp η ω).ZeroOK x ↔
      η.ZeroOK x ∧ ∀ w u, η.src w = some u → ¬ ω.Live w → x u = 0 := by
    intro x
    constructor
    · refine fun h ↦ ⟨fun u hu ↦ h u ?_, fun w u hw hl ↦ h u ?_⟩
      · rintro ⟨e, he⟩
        obtain ⟨w, _, hw⟩ := Option.bind_eq_some_iff.mp he
        exact hu ⟨w, hw⟩
      · rintro ⟨e, he⟩
        obtain ⟨w', h1, hw'⟩ := Option.bind_eq_some_iff.mp he
        have := η.inj _ _ _ hw hw'
        subst this
        exact hl ⟨e, h1⟩
    · rintro ⟨h1, h2⟩ u hu
      by_cases hl : η.Live u
      · obtain ⟨w, hw⟩ := hl
        exact h2 w u hw fun ⟨e, he⟩ ↦ hu ⟨e, Option.bind_eq_some_iff.mpr ⟨w, he, hw⟩⟩
      · exact h1 u hl
  -- the inner zero condition, for a label that is zero where `η` reads
  have hin : ∀ (x : Bits k) (a : Bits m), η.DeadOK a →
      (ω.ZeroOK (η.lift x a) ↔ (∀ w u, η.src w = some u → ¬ ω.Live w → x u = 0) ∧
        ∀ w, ¬ ω.Live w → a w = 0) := by
    intro x a ha
    constructor
    · refine fun h ↦ ⟨fun w u hw hl ↦ ?_, fun w hl ↦ ?_⟩
      · have := h w hl; simpa [Wiring.lift, hw] using this
      · cases hw : η.src w with
        | none => have := h w hl; simpa [Wiring.lift, hw] using this
        | some u => exact ha w (by simp [hw])
    · rintro ⟨h1, h2⟩ w hl
      cases hw : η.src w with
      | none => simpa [Wiring.lift, hw] using h2 w hl
      | some u => simpa [Wiring.lift, hw] using h1 w u hw hl
  ext i j
  simp only [Wiring.view, Equiv.apply_symm_apply]
  by_cases hx : (Wiring.comp η ω).ZeroOK (bits i) ∧ (Wiring.comp η ω).ZeroOK (bits j)
  swap
  · rw [ite_eq_right hx]
    split
    · rename_i hy
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hd := (Finset.mem_filter.mp ha).2
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact hx ⟨(hz _).mpr ⟨hy.1, ((hin _ a hd).mp h1).1⟩,
        (hz _).mpr ⟨hy.2, ((hin _ a hd).mp h2).1⟩⟩
    · rfl
  · have hi := (hz _).mp hx.1
    have hj := (hz _).mp hx.2
    rw [ite_eq_left hx, ite_eq_left ⟨hi.1, hj.1⟩]
    have hcond : ∀ a, η.DeadOK a → ((ω.ZeroOK (η.lift (bits i) a) ∧ ω.ZeroOK (η.lift (bits j) a)) ↔
        ∀ w, ¬ ω.Live w → a w = 0) := fun a ha ↦ by
      rw [hin _ a ha, hin _ a ha]
      exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hi.2, h⟩, ⟨hj.2, h⟩⟩⟩
    rw [show (∑ a ∈ Finset.univ.filter η.DeadOK,
        if ω.ZeroOK (η.lift (bits i) a) ∧ ω.ZeroOK (η.lift (bits j) a) then
          ∑ b ∈ Finset.univ.filter ω.DeadOK, R (bits.symm (ω.lift (η.lift (bits i) a) b))
            (bits.symm (ω.lift (η.lift (bits j) a) b)) else 0) =
        ∑ a ∈ Finset.univ.filter η.DeadOK,
          if ∀ w, ¬ ω.Live w → a w = 0 then
            ∑ b ∈ Finset.univ.filter ω.DeadOK,
              R (bits.symm ((Wiring.comp η ω).lift (bits i) (ω.lift a b)))
                (bits.symm ((Wiring.comp η ω).lift (bits j) (ω.lift a b))) else 0 from
      Finset.sum_congr rfl fun a ha ↦ by
        rw [if_congr (hcond a (Finset.mem_filter.mp ha).2) rfl rfl]
        simp only [comp_lift]]
    rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.sum_product']
    refine Finset.sum_bij' (fun p _ ↦ ω.lift p.1 p.2)
      (fun c _ ↦ (fun w ↦ if h : ω.Live w then c h.choose else 0,
        fun e ↦ if ω.src e = none then c e else 0)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro e he
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp he
      obtain ⟨w, h1, h2⟩ := Option.bind_eq_some_iff.mp hu
      simpa [Wiring.lift, h1] using hp.1.1 w (by simp [h2])
    · intro c hc
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨⟨fun w hw ↦ ?_, fun w hl ↦ dite_eq_right hl⟩, fun e he ↦ ?_⟩
      · by_cases hl : ω.Live w
        · refine (dite_eq_left hl).trans (hc _ ?_)
          simp only [Wiring.comp, hl.choose_spec, Option.bind_some, hw]
        · exact dite_eq_right hl
      · exact ite_eq_right fun h ↦ by simp [h] at he
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine Prod.ext (funext fun w ↦ ?_) (funext fun e ↦ ?_)
      · by_cases hl : ω.Live w
        · simp only [dite_eq_left hl, Wiring.lift, hl.choose_spec]
        · simp only [dite_eq_right hl]; exact (hp.1.2 w hl).symm
      · cases he : ω.src e with
        | none => simp [Wiring.lift, he]
        | some w => simpa [he] using (hp.2 e (by simp [he])).symm
    · intro c hc
      funext e
      cases he : ω.src e with
      | none => simp [Wiring.lift, he]
      | some w =>
        have hl : ω.Live w := ⟨e, he⟩
        simp only [Wiring.lift, he, dite_eq_left hl]
        rw [ω.inj _ _ _ hl.choose_spec he]
    · rintro ⟨a, b⟩ _; rfl

/-! ## Resetting a wire that is not read -/

theorem sum_ketBra_adj : ∑ c :
    Fin 2, (ketBra 0 c)ᴴ * ketBra 0 c = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ketBra, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]

theorem view_reset_dead (ω : Wiring k m) {e : Fin m} (he : ω.src e = none)
    (R : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : ω.view (reset0 m e R) = ω.view R := by
  simp only [reset0, ω.view_sum]
  have : ∀ c : Fin 2, ω.view (wireOp m e (ketBra 0 c) * R * (wireOp m e (ketBra 0 c))ᴴ) =
      ω.view (R * wireOp m e ((ketBra 0 c)ᴴ * ketBra 0 c)) := fun c ↦ by
    rw [Matrix.mul_assoc, view_wireOp_dead ω he, Matrix.mul_assoc, wireOp_conjTranspose,
      wireOp_mul_same]
  simp only [this]
  rw [Fin.sum_univ_two, ← ω.view_add, ← Matrix.mul_add, ← wireOp_add,
    ← Fin.sum_univ_two (f := fun c ↦
    (ketBra 0 c)ᴴ * ketBra 0 c), sum_ketBra_adj, wireOp_one, Matrix.mul_one]

theorem view_resets_dead (ω : Wiring k m) (R : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    ∀ ws : List (Fin m), (∀ e ∈ ws, ω.src e = none) → ω.view (resets m ws R) = ω.view R
  | [], _ => rfl
  | e :: ws, h => by
      show ω.view (reset0 m e (resets m ws R)) = _
      rw [view_reset_dead ω (h e (List.mem_cons_self ..)),
        view_resets_dead ω R ws fun f hf ↦ h f (List.mem_cons_of_mem _ hf)]

#verify_clean view_comp
#verify_clean view_resets_dead

end FormalRV.Compile.Passes.Link
