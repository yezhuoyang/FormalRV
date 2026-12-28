import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith

/-!
# The allocation layout of the staged compiler (P5) is disjoint

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.5.  OCaml: `compiler/lib/qec_to_sys/sysc_alloc.ml`.

Obligation 3 of the compilation: the parameters of the resources the system calls hand out are
right.  Every group a unit requests (and every call frame it passes down) gets its own band of
the `ancilla` register, and no two bands meet, at every parameter point.

P5 lays groups out with a monotone cursor.  A loop lays each trip at `origin + k * P`, where the
pitch `P` is an upper bound of every trip's width (`Gexpr.bound_over`, proved sound for R1 as
`Compile.Passes.LayoutPitch.extremes_sound`); a call receives the cursor as its frame and advances
it by the callee's width.  This module states the layout at one parameter point (every width is
then a number) and proves:

* `place_disjoint` — the bands of any two distinct allocations are disjoint;
* `place_within` — every band lies between the unit's origin and its final cursor.

Within a call frame the callee's own layout is disjoint by the same theorem, applied to the
callee; the caller sees the frame as one band.  With the group-bounds judgement of `C4`
(every element index is below its group's width), no two live qubits share an index.
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Layout

/-- The allocation structure of a unit at one parameter point. -/
inductive A where
  /-- a group (or a call frame) of the given width -/
  | band (w : ℕ)
  | seq (a b : A)
  /-- `n` trips at pitch `P`; trip `k` lays out `body k` -/
  | loop (n P : ℕ) (body : ℕ → A)

/-- The cursor advance of a layout. -/
def width : A → ℕ
  | .band w => w
  | .seq a b => width a + width b
  | .loop n P _ => n * P

/-- Every loop's pitch bounds every trip's width (the premise P5 establishes). -/
def Pitched : A → Prop
  | .band _ => True
  | .seq a b => Pitched a ∧ Pitched b
  | .loop n P body => ∀ k < n, width (body k) ≤ P ∧ Pitched (body k)

/-- The bands placed from origin `o`: each band is `[start, start + w)`. -/
def bands (o : ℕ) : A → List (ℕ × ℕ)
  | .band w => [(o, w)]
  | .seq a b => bands o a ++ bands (o + width a) b
  | .loop n P body => (List.range n).flatMap (fun k => bands (o + k * P) (body k))

/-- Two bands are disjoint when one ends before the other starts (empty bands meet nothing). -/
def Disjoint (x y : ℕ × ℕ) : Prop := x.2 = 0 ∨ y.2 = 0 ∨ x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1

/-- Every band lies between the origin and the final cursor. -/
theorem place_within (a : A) (ha : Pitched a) (o : ℕ) :
    ∀ x ∈ bands o a, o ≤ x.1 ∧ x.1 + x.2 ≤ o + width a := by
  induction a generalizing o with
  | band w => intro x hx; simp [bands] at hx; subst hx; simp [width]
  | seq a b iha ihb =>
      intro x hx
      simp only [bands, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨h1, h2⟩ := iha ha.1 o x hx; exact ⟨h1, by simp only [width]; omega⟩
      · obtain ⟨h1, h2⟩ := ihb ha.2 (o + width a) x hx
        exact ⟨by omega, by simp only [width] at *; omega⟩
  | loop n P body ih =>
      intro x hx
      simp only [bands, List.mem_flatMap, List.mem_range] at hx
      obtain ⟨k, hk, hx⟩ := hx
      obtain ⟨hw, hp⟩ := ha k hk
      obtain ⟨h1, h2⟩ := ih k hp (o + k * P) x hx
      refine ⟨by omega, ?_⟩
      simp only [width]
      have : (k + 1) * P ≤ n * P := Nat.mul_le_mul_right P hk
      nlinarith

/-- Any two distinct placed bands are disjoint. -/
theorem place_disjoint (a : A) (ha : Pitched a) (o : ℕ) :
    (bands o a).Pairwise Disjoint := by
  induction a generalizing o with
  | band w => simp [bands]
  | seq a b iha ihb =>
      simp only [bands]
      rw [List.pairwise_append]
      refine ⟨iha ha.1 o, ihb ha.2 (o + width a), ?_⟩
      intro x hx y hy
      obtain ⟨_, hx2⟩ := place_within a ha.1 o x hx
      obtain ⟨hy1, _⟩ := place_within b ha.2 (o + width a) y hy
      exact Or.inr (Or.inr (Or.inl (by omega)))
  | loop n P body ih =>
      simp only [bands]
      rw [List.pairwise_flatMap]
      refine ⟨fun k hk => ih k (ha k (List.mem_range.mp hk)).2 (o + k * P),
        List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range⟩
      -- trips k < k' are disjoint: trip k ends by o + (k+1) P ≤ o + k' P
      intro k k' hk hk' hlt x hx y hy
      obtain ⟨hwk, hpk⟩ := ha k (List.mem_range.mp hk)
      obtain ⟨_, hpk'⟩ := ha k' (List.mem_range.mp hk')
      obtain ⟨_, hx2⟩ := place_within (body k) hpk (o + k * P) x hx
      obtain ⟨hy1, _⟩ := place_within (body k') hpk' (o + k' * P) y hy
      have : (k + 1) * P ≤ k' * P := Nat.mul_le_mul_right P hlt
      exact Or.inr (Or.inr (Or.inl (by nlinarith)))

end FormalRV.Compile.SysPasses.Layout
