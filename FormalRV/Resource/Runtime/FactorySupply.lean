/-!
# The supply lemma of the resource VM's factory rule

Rule 2 of `docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md`.  A factory free-runs: it makes a state
in its latency `L`, keeps it until a request takes it, and starts the next at that moment.  A
request at time `t` charges one slot over `[t, t + P)`, and the VM checks that at most `F` slots are
held at any instant.  This file proves the check enough, with `P ≥ L` and `F` factories started `L`
before the program.

The model is online.  Request `i` goes to slot `i % F`, which needs only the number of earlier
requests.  A slot's state is ready at `L` on the factories' clock, and after each take at that take
plus `L`.  The program's times are shifted by the warm-up `L`.  `ready_by_request` says every
request finds its slot's state ready; `period_needed` shows `P ≥ L` cannot be dropped.  The requests
are those that ran: a guard that does not run removes a window, which can only lower the count the
VM bounded with every guard taken.

A batch factory of `b` states every `T` is `b` slots of `P = L = T`.  `batch_takes_le` says no batch
is overdrawn, and `batch_taken_is_finished` that the batch a request takes is finished, with the
warm-up of one `T`.  A batch that starts only once the last is consumed is served after a pause of
`T` per batch (`consumed_batch_ready`, `pause_active`).
-/

namespace FormalRV.Resource.Runtime.FactorySupply

/-- How many of the first `n` windows `[t i, t i + P)` hold the instant `x`. -/
def heldAt (t : Nat → Nat) (P n x : Nat) : Nat :=
  (List.range n).countP (fun i => decide (t i ≤ x ∧ x < t i + P))

/-- `m` windows in a row that hold `x` are counted. -/
theorem heldAt_ge_of_run (t : Nat → Nat) (P x i : Nat) :
    ∀ m, (∀ k, k < m → t (i + k) ≤ x ∧ x < t (i + k) + P) → m ≤ heldAt t P (i + m) x := by
  intro m
  induction m with
  | zero => intro _; exact Nat.zero_le _
  | succ m ih =>
    intro h
    have hm := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have hl := h m (Nat.lt_succ_self m)
    have hstep : heldAt t P (i + (m + 1)) x = heldAt t P (i + m) x + 1 := by
      unfold heldAt
      rw [show i + (m + 1) = (i + m) + 1 from rfl, List.range_succ, List.countP_append]
      simp [hl.1, hl.2]
    omega

/-- `heldAt` only grows with `n`. -/
theorem heldAt_mono (t : Nat → Nat) (P x : Nat) {n m : Nat} (h : n ≤ m) :
    heldAt t P n x ≤ heldAt t P m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    refine Nat.le_trans (ih (Nat.le_add_right n k)) ?_
    unfold heldAt
    rw [show n + (k + 1) = (n + k) + 1 from rfl, List.range_succ, List.countP_append]
    exact Nat.le_add_right _ _

/-- At most `F` windows at any instant, for sorted requests: the request `F` later starts a period
later. -/
theorem windows_spaced {t : Nat → Nat} {P F n : Nat} (mono : ∀ i j, i ≤ j → t i ≤ t j)
    (bound : ∀ x, heldAt t P n x ≤ F) {i : Nat} (hi : i + F < n) : t i + P ≤ t (i + F) := by
  apply Decidable.byContradiction
  intro hnot
  have hx : t (i + F) < t i + P := by omega
  have hrun : ∀ k, k < F + 1 → t (i + k) ≤ t (i + F) ∧ t (i + F) < t (i + k) + P := by
    intro k hk
    have h1 : t (i + k) ≤ t (i + F) := mono _ _ (by omega)
    have h2 : t i ≤ t (i + k) := mono _ _ (by omega)
    exact ⟨h1, by omega⟩
  have hcount := heldAt_ge_of_run t P (t (i + F)) i (F + 1) hrun
  have hle := heldAt_mono t P (t (i + F)) (show i + (F + 1) ≤ n by omega)
  have := bound (t (i + F))
  omega

/-- The take before request `i` on its slot is request `i - F`: it has the slot, and nothing between
has. -/
theorem previous_on_slot {F i : Nat} (hi : F ≤ i) :
    (i - F) % F = i % F ∧ ∀ j, i - F < j → j < i → j % F ≠ i % F := by
  constructor
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    simp
  · intro j hlo hhi heq
    have hd : F ∣ i - j := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq heq.symm)
    have hpos : 0 < i - j := by omega
    have hle := Nat.le_of_dvd hpos hd
    omega

/-- When request `i`'s slot has its state ready, on the factories' clock, where request `i` stands
at `t i + L`: at `L` for the slot's first state, and otherwise a latency after the slot's previous
take. -/
def ready (t : Nat → Nat) (L F i : Nat) : Nat :=
  if i < F then L else max L ((t (i - F) + L) + L)

/-- **The supply lemma.**  With `P ≥ L`, sorted requests and at most `F` windows at any instant,
every request finds its slot's state ready. -/
theorem ready_by_request {t : Nat → Nat} {P L F n : Nat} (hL : L ≤ P)
    (mono : ∀ i j, i ≤ j → t i ≤ t j)
    (bound : ∀ x, heldAt t P n x ≤ F) {i : Nat} (hi : i < n) : ready t L F i ≤ t i + L := by
  unfold ready
  by_cases h : i < F
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]
    have hk : (i - F) + F = i := by omega
    have hs := windows_spaced mono bound (i := i - F) (by omega)
    rw [hk] at hs
    omega

/-- `P ≥ L` is needed: one factory, two requests a period `P < L` apart, and the second finds
nothing. -/
theorem period_needed {P L : Nat} (hP : P < L) :
    let t := fun i => i * P
    t 0 + P ≤ t 1 ∧ ¬ ready t L 1 1 ≤ t 1 + L := by
  simp [ready]
  omega

/-- A count of `p` over `range m` is at most `n` when `p` holds only in `[a, a + n)`. -/
theorem countP_le_of_window {p : Nat → Bool} {a n : Nat} (hp : ∀ i, p i = true → a ≤ i ∧ i < a + n)
    (m : Nat) : (List.range m).countP p ≤ min (m - a) n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append]
    by_cases h : p m = true
    · obtain ⟨h1, h2⟩ := hp m h
      simp [h]
      omega
    · simp [h]
      omega

/-- The first index with `p`, if any. -/
theorem exists_least {p : Nat → Bool} : ∀ m, (∃ i, i < m ∧ p i = true) → ∃ i, i < m ∧ p i = true ∧
    ∀ k, k < i → p k = false := by
  intro m
  induction m with
  | zero => rintro ⟨i, hi, _⟩; omega
  | succ m ih =>
    rintro ⟨i, hi, hpi⟩
    by_cases h : ∃ j, j < m ∧ p j = true
    · obtain ⟨a, ha, hpa, hmin⟩ := ih h
      exact ⟨a, by omega, hpa, hmin⟩
    · refine ⟨i, hi, hpi, ?_⟩
      intro k hk
      cases hq : p k with
      | false => rfl
      | true => exact absurd ⟨k, by omega, hq⟩ h

/-- A batch factory: batch `k` is finished at `k * T` on the factories' clock.  A request at `r`
takes batch `r / T`, the latest finished.  With `b` slots of period `T`, requests `b` apart take
different batches. -/
theorem batch_advances {r : Nat → Nat} {T b n : Nat} (hT : 0 < T) (mono : ∀ i j, i ≤ j → r i ≤ r j)
    (bound : ∀ x, heldAt r T n x ≤ b) {i : Nat} (hi : i + b < n) : r i / T < r (i + b) / T := by
  have hs := windows_spaced mono bound hi
  have h1 : (r i + T) / T = r i / T + 1 := Nat.add_div_right (r i) hT
  have h2 : (r i + T) / T ≤ r (i + b) / T := Nat.div_le_div_right hs
  omega

/-- **No batch is overdrawn**: at most `b` of the first `n` requests take one batch. -/
theorem batch_takes_le {r : Nat → Nat} {T b n : Nat} (hT : 0 < T) (mono : ∀ i j, i ≤ j → r i ≤ r j)
    (bound : ∀ x, heldAt r T n x ≤ b) (k : Nat) :
    (List.range n).countP (fun i => decide (r i / T = k)) ≤ b := by
  by_cases h : ∃ i, i < n ∧ decide (r i / T = k) = true
  · obtain ⟨a, ha, hpa, hmin⟩ := exists_least n h
    have hak : r a / T = k := of_decide_eq_true hpa
    -- every request of batch `k` among the first `n` lies in `[a, a + b)`; those at or past `n` are
    -- not counted
    have hwin : ∀ i, decide (r i / T = k ∧ i < n) = true → a ≤ i ∧ i < a + b := by
      intro i hi
      have hi' := of_decide_eq_true hi
      refine ⟨?_, ?_⟩
      · apply Decidable.byContradiction
        intro hlt
        have := hmin i (by omega)
        simp [hi'.1] at this
      · apply Decidable.byContradiction
        intro hge
        have hab : a + b ≤ i := by omega
        have hlt : a + b < n := by omega
        have hadv := batch_advances hT mono bound hlt
        have hle : r (a + b) / T ≤ r i / T := Nat.div_le_div_right (mono _ _ hab)
        omega
    have hcount := countP_le_of_window hwin n
    have heq : (List.range n).countP (fun i => decide (r i / T = k))
        = (List.range n).countP (fun i => decide (r i / T = k ∧ i < n)) := by
      apply List.countP_congr
      intro i hi
      have := List.mem_range.mp hi
      simp [this]
    omega
  · have hzero : (List.range n).countP (fun i => decide (r i / T = k)) = 0 := by
      rw [List.countP_eq_zero]
      intro i hi hp
      exact h ⟨i, List.mem_range.mp hi, hp⟩
    omega

/-- The batch a request takes is finished by the request, and with the warm-up of one `T` it is a
batch that exists: the first is `k = 1`. -/
theorem batch_taken_is_finished {T r : Nat} (hT : 0 < T) (warm : T ≤ r) :
    (r / T) * T ≤ r ∧ 1 ≤ r / T := by
  refine ⟨Nat.div_mul_le_self r T, ?_⟩
  exact (Nat.le_div_iff_mul_le hT).mpr (by omega)

/-! ## A factory that starts its next batch once the last is consumed

Cain–Xu's CCZ factory (Appendix F.1) makes `b` states in `T`, and "as soon as the produced CCZ
states are fully consumed, another batch is produced".  The free-running slots above can serve
schedules this factory cannot.  From a schedule the VM validated, a pause of `T` before the first
request of each batch `k ≥ 1` gives one it can: request `i` (sorted, counted from `0`) moves by
`(i / b) * T`.  `consumed_batch_ready` says batch `k` is finished by each of its requests, counting
from the take of the last state of batch `k - 1`; `pause_active` that one pause raises no peak,
since what is active at an instant afterwards was active together at one instant before.  The
runtime grows by at most `(R - 1) / b` pauses (`Factory_batch`, `service_check batch`). -/

/-- Request `i`'s time after the pauses. -/
def paused (t : Nat → Nat) (T b i : Nat) : Nat := t i + (i / b) * T

/-- Batch `i / b ≥ 1` starts when request `(i / b) * b - 1` takes the last state of the batch
before, and is finished `T` later, by request `i`. -/
theorem consumed_batch_ready {t : Nat → Nat} {T b i : Nat} (hb : 0 < b)
    (mono : ∀ i j, i ≤ j → t i ≤ t j)
    (hi : b ≤ i) : paused t T b ((i / b) * b - 1) + T ≤ paused t T b i := by
  have hk : 1 ≤ i / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hkb : (i / b) * b ≤ i := Nat.div_mul_le_self i b
  have hb1 : b ≤ (i / b) * b := by
    have := Nat.mul_le_mul_right b hk
    omega
  have hj : ((i / b) * b - 1) / b = i / b - 1 := by
    apply Nat.div_eq_of_lt_le
    · have : (i / b - 1) * b = (i / b) * b - b := Nat.sub_mul (i / b) 1 b ▸ by simp
      omega
    · have : (i / b - 1 + 1) * b = (i / b) * b := by
        rw [Nat.sub_add_cancel hk]
      omega
  have ht : t ((i / b) * b - 1) ≤ t i := mono _ _ (by omega)
  unfold paused
  rw [hj]
  have : (i / b - 1) * T + T = (i / b) * T := by
    rw [Nat.sub_mul, Nat.one_mul]
    have : T ≤ (i / b) * T := by
      have := Nat.mul_le_mul_right T hk
      omega
    omega
  omega

/-- The first batch is made during the warm-up: with every request at or after `T`, each of its
requests finds it. -/
theorem first_batch_ready {t : Nat → Nat} {T b i : Nat} (warm : ∀ j, T ≤ t j) :
    T ≤ paused t T b i := by
  unfold paused
  have := warm i
  omega

/-- The pauses before request `i < R` are at most `(R - 1) / b`. -/
theorem paused_le {t : Nat → Nat} {T b R i : Nat} (hi : i < R) :
    paused t T b i ≤ t i + ((R - 1) / b) * T := by
  unfold paused
  have : i / b ≤ (R - 1) / b := Nat.div_le_div_right (by omega)
  have := Nat.mul_le_mul_right T this
  omega

/-- One pause of `T` at the cut `c`: an operation that starts at or after `c` starts `T` later. -/
def moved (c T s : Nat) : Nat := if c ≤ s then s + T else s

/-- The instant before the pause that stands for instant `x` after it. -/
def before (c T x : Nat) : Nat := if c + T ≤ x then x - T else if c ≤ x then c else x

/-- An operation `[s, e]` active at `x` after the pause was active at `before c T x`, an instant
that does not depend on the operation: every set of operations active together afterwards was active
together before. -/
theorem pause_active {c T s e x : Nat} (hse : s ≤ e)
    (h : moved c T s ≤ x ∧ x ≤ moved c T s + (e - s)) : s ≤ before c T x ∧ before c T x ≤ e := by
  unfold moved at h
  unfold before
  by_cases hs : c ≤ s
  · simp only [hs, ite_true] at h
    have : c + T ≤ x := by omega
    simp only [this, ite_true]
    omega
  · simp only [hs, ite_false] at h
    by_cases h1 : c + T ≤ x
    · simp only [h1, ite_true]; omega
    · simp only [h1, ite_false]
      by_cases h2 : c ≤ x
      · simp only [h2, ite_true]; omega
      · simp only [h2, ite_false]; omega

/-- The pause keeps order: an operation that starts after another ends, by any delay `δ`, still
does. -/
theorem pause_keeps_order {c T s₁ e₁ s₂ δ : Nat} (hse : s₁ ≤ e₁) (h : e₁ + δ ≤ s₂) :
    moved c T s₁ + (e₁ - s₁) + δ ≤ moved c T s₂ := by
  unfold moved
  by_cases h1 : c ≤ s₁
  · have : c ≤ s₂ := by omega
    simp only [h1, this, ite_true]; omega
  · simp only [h1, ite_false]
    by_cases h2 : c ≤ s₂
    · simp only [h2, ite_true]; omega
    · simp only [h2, ite_false]; omega

end FormalRV.Resource.Runtime.FactorySupply
