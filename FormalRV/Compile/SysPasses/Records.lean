import Mathlib.Tactic.Linarith

/-!
# The record discipline of a listing (checker L3)

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.7.  OCaml:
`compiler/lib/qec_to_sys/listing/sysc_listing.ml` (`cancel`, `starts_at`).

A decode must read exactly the bits that were written for it.  The checker matches a group of
decode bands against a group of write bands of one register.  Both groups are *chains* from one
base: the next band starts where the chain ends, or is empty there.  The match succeeds when the
two chains end at the same place.

This module states that judgement at one parameter point (every base and length is then a
number) and proves what it gives:

* `Chained.hits` — a chain from `b` to `e` covers each position of `[b, e)` exactly once and no
  other position;
* `group_exact` — two chains from one base to one end cover the same positions, each once: every
  bit a decode of the group reads is written exactly once in the group, and every bit written in
  the group is read by exactly one of its decodes;
* `check_sound` — the Boolean check the compiler runs implies the judgement;
* `batches_chained` — a request split into batches (P6) tiles the requested range exactly.

The compiler proves the side conditions (`len = 0 ∨ lo = b`, equal ends) symbolically, for every
parameter point (`Sysc_prove`); here they are hypotheses.
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Records

/-- A band `[lo, lo + len)` of one record register. -/
abbrev Band := ℕ × ℕ

/-- The number of bands of the list that contain position `x`. -/
def hits : List Band → ℕ → ℕ
  | [], _ => 0
  | (lo, len) :: rest, x => (if lo ≤ x ∧ x < lo + len then 1 else 0) + hits rest x

/-- `Chained b bs e`: the bands, in order, are laid end to end from `b` and end at `e`.  A band
starts where the chain has arrived, or it is empty. -/
inductive Chained : ℕ → List Band → ℕ → Prop
  | nil (b : ℕ) : Chained b [] b
  | cons {b e lo len : ℕ} {rest : List Band} (h : len = 0 ∨ lo = b)
      (t : Chained (b + len) rest e) : Chained b ((lo, len) :: rest) e

theorem Chained.le {b e : ℕ} {bs : List Band} (h : Chained b bs e) : b ≤ e := by
  induction h with
  | nil b => exact le_refl b
  | cons _ _ ih => omega

/-- A chain from `b` to `e` covers exactly `[b, e)`, each position once. -/
theorem Chained.hits {b e : ℕ} {bs : List Band} (h : Chained b bs e) (x : ℕ) :
    Records.hits bs x = if b ≤ x ∧ x < e then 1 else 0 := by
  induction h with
  | nil b =>
      have : ¬ (b ≤ x ∧ x < b) := by omega
      simp [Records.hits, this]
  | @cons b e lo len rest hd t ih =>
      have hle := t.le
      simp only [Records.hits, ih]
      rcases hd with h0 | h0
      · subst h0
        have h1 : ¬ (lo ≤ x ∧ x < lo) := by omega
        simp [h1]
      · subst h0
        by_cases c1 : lo ≤ x ∧ x < lo + len
        · have c2 : ¬ (lo + len ≤ x ∧ x < e) := by omega
          have c3 : lo ≤ x ∧ x < e := by omega
          simp [c1, c3]
        · by_cases c2 : lo + len ≤ x ∧ x < e
          · have c3 : lo ≤ x ∧ x < e := by omega
            simp [c2, c3]
          · have c3 : ¬ (lo ≤ x ∧ x < e) := by omega
            simp [c1, c2, c3]

/-- Two chains from one base to one end cover the same positions, each exactly once. -/
theorem group_exact {b e : ℕ} {reads writes : List Band}
    (hr : Chained b reads e) (hw : Chained b writes e) (x : ℕ) :
    hits reads x = hits writes x := by
  rw [hr.hits, hw.hits]

/-- A bit some decode of the group reads is written exactly once in the group, and read by
exactly one decode of the group. -/
theorem read_bit_written_once {b e : ℕ} {reads writes : List Band}
    (hr : Chained b reads e) (hw : Chained b writes e) {x : ℕ} (hx : 0 < hits reads x) :
    hits writes x = 1 ∧ hits reads x = 1 := by
  have h := hr.hits x
  by_cases c : b ≤ x ∧ x < e
  · rw [hw.hits, hr.hits]; simp [c]
  · rw [ite_eq_right c] at h; omega

/-- A bit written in the group is read by exactly one decode of the group. -/
theorem written_bit_read_once {b e : ℕ} {reads writes : List Band}
    (hr : Chained b reads e) (hw : Chained b writes e) {x : ℕ} (hx : 0 < hits writes x) :
    hits reads x = 1 :=
  (read_bit_written_once hw hr hx).1

/-- The check the compiler runs on a chain, at one parameter point. -/
def check (b : ℕ) : List Band → ℕ → Bool
  | [], e => b == e
  | (lo, len) :: rest, e => (len == 0 || lo == b) && check (b + len) rest e

theorem check_sound : ∀ (bs : List Band) (b e : ℕ), check b bs e = true → Chained b bs e
  | [], b, e, h => by
      have : b = e := by simpa [check] using h
      subst this; exact Chained.nil b
  | (lo, len) :: rest, b, e, h => by
      simp only [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      exact Chained.cons h.1 (check_sound rest (b + len) e h.2)

/-! ## A request split into batches (checker K6)

P6 splits a request of `count` ancillas at `base` into batches of at most `L`: trip `v` requests
`min L (count - v * L)` qubits at `base + v * L`, for `[count ≥ 1] + (count - 1) / L` trips
(`Ancilla_prepare.make`; recognized by `Operation_keys.batch_of`).  The batches are a chain from
`base` to `base + count`: they tile the requested range exactly. -/

/-- Appending a band that starts where the chain ends, or is empty. -/
theorem Chained.snoc {b e lo len : ℕ} {bs : List Band} (h : Chained b bs e)
    (hd : len = 0 ∨ lo = e) : Chained b (bs ++ [(lo, len)]) (e + len) := by
  induction h with
  | nil b => exact Chained.cons hd (Chained.nil _)
  | cons h0 _ ih => exact Chained.cons h0 (ih hd)

/-- Bands `(lo v, len v)` for `v < J` whose starts follow the running sum of the lengths. -/
theorem chained_range (lo len S : ℕ → ℕ) (b : ℕ) (hS0 : S 0 = 0)
    (hS : ∀ v, S (v + 1) = S v + len v) :
    ∀ J, (∀ v, v < J → len v = 0 ∨ lo v = b + S v) →
      Chained b ((List.range J).map (fun v => (lo v, len v))) (b + S J)
  | 0, _ => by simpa [hS0] using Chained.nil b
  | J + 1, h => by
      have ih := chained_range lo len S b hS0 hS J (fun v hv => h v (Nat.lt_succ_of_lt hv))
      have := ih.snoc (h J (Nat.lt_succ_self J))
      simpa [List.range_succ, hS J, Nat.add_assoc] using this

/-- The number of batches. -/
def batchTrips (count L : ℕ) : ℕ := (if 1 ≤ count then 1 else 0) + (count - 1) / L

/-- The batches of a request of `count` qubits at `base`, at most `L` each. -/
def batches (base count L : ℕ) : List Band :=
  (List.range (batchTrips count L)).map (fun v => (base + v * L, min L (count - v * L)))

theorem batches_chained (base count L : ℕ) (hL : 1 ≤ L) :
    Chained base (batches base count L) (base + count) := by
  -- the running sum of the batch sizes is `min count (v * L)`
  have hS : ∀ v, min count ((v + 1) * L) = min count (v * L) + min L (count - v * L) := by
    intro v
    have : (v + 1) * L = v * L + L := Nat.succ_mul v L
    rw [this]; omega
  have key := chained_range (fun v => base + v * L) (fun v => min L (count - v * L))
    (fun v => min count (v * L)) base (by simp) hS (batchTrips count L) (by
      intro v hv
      right
      -- trip v exists, so v * L ≤ count - 1
      have h1 : 1 ≤ count := by
        by_contra hc
        have : count = 0 := by omega
        simp [batchTrips, this] at hv
      have h2 : v ≤ (count - 1) / L := by
        simp only [batchTrips, h1, ite_true] at hv; omega
      have h3 : v * L ≤ count - 1 := by
        calc v * L ≤ ((count - 1) / L) * L := Nat.mul_le_mul_right L h2
          _ ≤ count - 1 := Nat.div_mul_le_self _ _
      have : min count (v * L) = v * L := by omega
      show base + v * L = base + min count (v * L)
      rw [this])
  -- all trips together reach `count`
  have hend : min count (batchTrips count L * L) = count := by
    by_cases h1 : 1 ≤ count
    · have hlt : count - 1 < ((count - 1) / L + 1) * L := by
        have := Nat.lt_div_mul_add (a := count - 1) (b := L) (by omega)
        have e : ((count - 1) / L + 1) * L = (count - 1) / L * L + L := Nat.succ_mul _ L
        omega
      have e2 : batchTrips count L = (count - 1) / L + 1 := by
        simp only [batchTrips, h1, ite_true]; omega
      rw [e2]; omega
    · have : count = 0 := by omega
      simp [this]
  have key' : Chained base (batches base count L) (base + min count (batchTrips count L * L)) := key
  rw [hend] at key'
  exact key'

end FormalRV.Compile.SysPasses.Records
