import Mathlib.Tactic

/-!
# Dependent operations of different trips keep their order (checker C6, trips)

Design: `docs/design/QEC_TO_SYS_PASSES.md` F32.  OCaml: `Trip_order.c6_trips`.

A loop of `n` trips every `P`: operation `x` of the body runs in trip `k` from
`start x + k * P` to `fin x + k * P`, on the cells `cells x k`.  The checker compares trip `v`
with trip `v + d` for the distances `d` it has to: for every pair `x`, `y` that may share a cell
at distance `d`, `fin x ≤ d * P + start y`.  Beyond a distance `D` with every operation inside
`[t₀, t₀ + D * P]`, no comparison is needed (`far_ordered`).

`trips_ordered`: under those conditions, any two operations of different trips on a common
cell (the earlier trip's operation `x`, the later trip's `y`) are ordered in time.
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Trips

variable {Op Cell : Type}

/-- Two trips' operations conflict: a common cell (writes are folded into `cells`). -/
def Meet (cells : Op → ℕ → Cell → Prop) (x : Op) (k : ℕ) (y : Op) (k' : ℕ) : Prop :=
  ∃ c, cells x k c ∧ cells y k' c

/-- Beyond the trip's extent the order holds by time alone. -/
theorem far_ordered (start fin : Op → ℕ) (P D t₀ : ℕ)
    (hin : ∀ x, t₀ ≤ start x ∧ fin x ≤ t₀ + D * P) (x y : Op) (d : ℕ) (hd : D ≤ d) :
    fin x ≤ d * P + start y := by
  have h1 := (hin x).2; have h2 := (hin y).1
  have : D * P ≤ d * P := Nat.mul_le_mul_right P hd
  omega

/-- The checker's conditions give the order between any two trips. -/
theorem trips_ordered (start fin : Op → ℕ) (cells : Op → ℕ → Cell → Prop) (P : ℕ)
    (hcheck : ∀ x y k d, 1 ≤ d → Meet cells x k y (k + d) → fin x ≤ d * P + start y)
    (x y : Op) (k k' : ℕ) (hk : k < k') (hm : Meet cells x k y k') :
    fin x + k * P ≤ start y + k' * P := by
  obtain ⟨d, rfl⟩ : ∃ d, k' = k + (d + 1) := ⟨k' - k - 1, by omega⟩
  have h := hcheck x y k (d + 1) (by omega) hm
  have : (k + (d + 1)) * P = k * P + (d + 1) * P := by ring
  omega

/-- The checker's two cases together: distances below `D` compared, the rest by time. -/
theorem trips_ordered_bounded (start fin : Op → ℕ) (cells : Op → ℕ → Cell → Prop) (P D t₀ : ℕ)
    (hin : ∀ x, t₀ ≤ start x ∧ fin x ≤ t₀ + D * P)
    (hnear : ∀ x y k d, 1 ≤ d → d < D → Meet cells x k y (k + d) → fin x ≤ d * P + start y)
    (x y : Op) (k k' : ℕ) (hk : k < k') (hm : Meet cells x k y k') :
    fin x + k * P ≤ start y + k' * P := by
  apply trips_ordered start fin cells P _ x y k k' hk hm
  intro x y k d hd hm
  by_cases h : d < D
  · exact hnear x y k d hd h hm
  · exact far_ordered start fin P D t₀ hin x y d (by omega)

/-! ## Times that read the trip index (F34)

The body's times may read the loop index (a duration that depends on it): operation `x` of
trip `k` runs from `start x k + k * P` to `fin x k + k * P`.  The comparison of trip `k` with
trip `k + d` must read trip `k + d`'s own start, `start y (k + d)`. -/

/-- The checker's comparison, with the later trip's own times. -/
theorem trips_ordered_indexed (start fin : Op → ℕ → ℕ) (cells : Op → ℕ → Cell → Prop) (P : ℕ)
    (hcheck : ∀ x y k d, 1 ≤ d → Meet cells x k y (k + d) → fin x k ≤ d * P + start y (k + d))
    (x y : Op) (k k' : ℕ) (hk : k < k') (hm : Meet cells x k y k') :
    fin x k + k * P ≤ start y k' + k' * P := by
  obtain ⟨d, rfl⟩ : ∃ d, k' = k + (d + 1) := ⟨k' - k - 1, by omega⟩
  have h := hcheck x y k (d + 1) (by omega) hm
  have : (k + (d + 1)) * P = k * P + (d + 1) * P := by ring
  omega

/-- Trips that run one after another (`Trip_order.sequential_loop`): every operation of trip
`k + 1` starts after every operation of trip `k` ends, and each operation ends no earlier than it
starts; then every operation of a later trip starts after every operation of an earlier one ends,
whatever their cells. -/
theorem sequential_ordered (start fin : Op → ℕ → ℕ) (P : ℕ)
    (hseq : ∀ x y k, fin x k ≤ P + start y (k + 1))
    (hwf : ∀ x k, start x k ≤ fin x k)
    (x y : Op) (k k' : ℕ) (hk : k < k') :
    fin x k + k * P ≤ start y k' + k' * P := by
  induction k' with
  | zero => omega
  | succ k' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · have h1 := ih h
      have h2 := hwf y k'
      have h3 := hseq y y k'
      have : (k' + 1) * P = k' * P + P := by ring
      omega
    · subst h
      have h3 := hseq x y k
      have : (k + 1) * P = k * P + P := by ring
      omega

end FormalRV.Compile.SysPasses.Trips
