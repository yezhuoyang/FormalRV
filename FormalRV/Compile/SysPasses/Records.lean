import Mathlib.Tactic.Linarith

/-!
# The record discipline of a listing (checker L3)

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.7.  OCaml: `compiler/lib/sysc_listing.ml`
(`cancel`, `starts_at`).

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
* `check_sound` — the Boolean check the compiler runs implies the judgement.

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
    hits bs x = if b ≤ x ∧ x < e then 1 else 0 := by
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
  · rw [if_neg c] at h; omega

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

end FormalRV.Compile.SysPasses.Records
