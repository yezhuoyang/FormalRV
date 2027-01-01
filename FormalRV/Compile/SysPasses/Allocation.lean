import Mathlib.Data.List.Pairwise
import Mathlib.Order.Basic

/-!
# Ancilla allocations never overlap (checker C5)

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.8.  OCaml: `Allocation_overlap.c5`.

A unit at one parameter point, as C5 reads it: an allocation is a band `[base, base + len)` of
ancilla addresses (a request, a magic workspace, a callee's frame); a block runs its items in
order; a loop runs its body once per trip, the trip index shifting its addresses.  `bands`
lists every band an execution allocates.

C5 gives every statement an extent, the lowest address it may allocate and the highest end,
and checks that the items of a block are separated in order (every end of one at most every
start of the next) and that the trips of a loop are separated (trip `v` ends by where trip
`v + 1` starts).  `bands_disjoint`: under those checks, any two bands an execution allocates are
disjoint.  With K5 (one base per group) and C4b (every element within its group), two distinct
live ancillas then have distinct addresses.

The OCaml check proves its conditions symbolically, for every valuation; this module is the
statement at one valuation.
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Allocation

/-- A unit at one parameter point.  `loop n body`: trip `k` runs `body k`. -/
inductive Prog where
  | alloc (base len : ℕ)
  | seq (a b : Prog)
  | loop (n : ℕ) (body : ℕ → Prog)

/-- The bands an execution allocates, as (base, length). -/
def bands : Prog → List (ℕ × ℕ)
  | .alloc b l => [(b, l)]
  | .seq a b => bands a ++ bands b
  | .loop n body => (List.range n).flatMap (fun k => bands (body k))

/-- Two bands are disjoint. -/
def Disjoint (x y : ℕ × ℕ) : Prop := x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1

/-- Every band of `p` lies within `[lo, hi)`. -/
def Within (lo hi : ℕ) (p : Prog) : Prop := ∀ x ∈ bands p, lo ≤ x.1 ∧ x.1 + x.2 ≤ hi

/-- C5's checks, with the extents it computes: an extent `[lo, hi)` for every statement, the
items of a sequence separated in order, the trips of a loop separated in order. -/
inductive Checked : Prog → ℕ → ℕ → Prop
  | alloc (b l : ℕ) : Checked (.alloc b l) b (b + l)
  | seq {a b : Prog} {la ha lb hb : ℕ} (hA : Checked a la ha) (hB : Checked b lb hb)
      (hsep : ha ≤ lb) (hla : la ≤ lb) (hhb : ha ≤ hb) : Checked (.seq a b) la hb
  | loop {n : ℕ} {body : ℕ → Prog} (lo hi : ℕ → ℕ) (hT : ∀ k < n, Checked (body k) (lo k) (hi k))
      (hsep : ∀ k, k + 1 < n → hi k ≤ lo (k + 1)) (hmono : ∀ k < n, lo k ≤ hi k)
      (L H : ℕ) (hL : ∀ k < n, L ≤ lo k) (hH : ∀ k < n, hi k ≤ H) : Checked (.loop n body) L H

/-- An extent bounds its statement's bands. -/
theorem within_of_checked : {p : Prog} → {lo hi : ℕ} → Checked p lo hi → Within lo hi p
  | _, _, _, .alloc b l => by intro x hx; simp [bands] at hx; subst hx; simp
  | _, _, _, .seq hA hB hsep hla hhb => by
      intro x hx
      simp only [bands, List.mem_append] at hx
      rcases hx with hx | hx
      · have := within_of_checked hA x hx; omega
      · have := within_of_checked hB x hx; omega
  | _, _, _, .loop lo hi hT _ _ L H hL hH => by
      intro x hx
      simp only [bands, List.mem_flatMap, List.mem_range] at hx
      obtain ⟨k, hk, hx⟩ := hx
      have := within_of_checked (hT k hk) x hx
      have := hL k hk; have := hH k hk
      omega

/-- The trips of a checked loop are ordered: a trip before another ends by where it starts. -/
theorem trips_ordered {n : ℕ} (lo hi : ℕ → ℕ) (hsep : ∀ k, k + 1 < n → hi k ≤ lo (k + 1))
    (hmono : ∀ k < n, lo k ≤ hi k) : ∀ j k, j < k → k < n → hi j ≤ lo k := by
  intro j k hjk hk
  induction k with
  | zero => omega
  | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | h
      · have h1 := ih h (by omega)
        have h2 := hmono k (by omega)
        have h3 := hsep k hk
        omega
      · subst h; exact hsep j hk

/-- C5 is sound: any two bands of one execution, at different positions, are disjoint. -/
theorem bands_disjoint : {p : Prog} → {lo hi : ℕ} → Checked p lo hi →
    (bands p).Pairwise Disjoint
  | _, _, _, .alloc b l => by simp [bands]
  | _, _, _, .seq hA hB hsep _ _ => by
      simp only [bands]
      refine List.pairwise_append.mpr ⟨bands_disjoint hA, bands_disjoint hB, ?_⟩
      intro x hx y hy
      have := within_of_checked hA x hx
      have := within_of_checked hB y hy
      left; omega
  | _, _, _, .loop lo hi hT hsep hmono _ _ _ _ => by
      simp only [bands]
      rw [List.pairwise_flatMap]
      refine ⟨fun k hk => bands_disjoint (hT k (List.mem_range.mp hk)), ?_⟩
      refine List.pairwise_lt_range.imp_of_mem ?_
      intro j k hj hk hjk x hx y hy
      have hj' := List.mem_range.mp hj; have hk' := List.mem_range.mp hk
      have := within_of_checked (hT j hj') x hx
      have := within_of_checked (hT k hk') y hy
      have := trips_ordered lo hi hsep hmono j k hjk hk'
      left; omega

end FormalRV.Compile.SysPasses.Allocation
