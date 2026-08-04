import FormalRV.Shor.ProgramAdapters.SignedValueInvariant

/-!
# ★★★★★★ `hval` FOR MODULAR ACCUMULATION — the design fixed, and the arithmetic PROVED

## The flaw in `hval_of_accumulation`, and the fix

`SignedValueInvariant.hval_of_accumulation` takes

    hstep : ∀ n k, (Mp k).pm (enc e (acc n)) = enc e (acc (n + 1))

quantified over ALL `k`.  That says **every gadget advances the accumulator identically**, which is
false as soon as the list contains distinct gadgets — and the paper's `loop4` is exactly a list of
distinct gadgets, one per window, each adding its own `C_{j,k}`.  Instantiating the old rule on the
real program would have forced every window to contribute the same value.

The repair gives each gadget its OWN advance function, and takes the final accumulator to be the
fold of them:

    hstep : ∀ a k, (Mp k).pm (enc e a) = enc e (adv k a)
    ⇒ (fold of maps).pm (enc e a₀) = enc e (l.foldl (fun a k => adv k a) a₀)

`hstep` now quantifies over the accumulator VALUE rather than a step counter — weaker to prove and
stronger to use.  `hval_of_accumulation` survives as the degenerate case; new work should use §1.

★ The cleanliness obligation is NOT hidden: `hstep`'s right-hand side is `enc e _`, so requiring the
gadget to land back in canonical form — every ancilla returned — is part of the hypothesis in plain
sight.  That is the formal content of the paper's `del_by_equal_to(0)`.

## And the arithmetic that makes it `hval` for `loop4`

§2 proves the closed form of the paper's own accumulation:

    l.foldl (fun x k => (x + c k) % M) a  =  (a + Σ_{k ∈ l} c k) % M

which is `main.tex:384-397`'s `Ṽ = (Σ_j Σ_k r_{j,k} C_{j,k}) mod (N ≫ t)` — the residue-arithmetic
dot product the whole circuit exists to compute.  §3 composes the two: **a list of modular-add
gadgets satisfies `hval` against that sum.**  That is the reason the output register ends holding
`(s + Ṽ(e)) mod M`, and it is proved here rather than assumed.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo

set_option autoImplicit false

/-! ## §1. THE REPAIRED RULE — each gadget gets its own advance -/

/-- The general form, over an arbitrary base map: needed because a `foldl` induction cannot keep the
base fixed. -/
theorem hval_of_advance_gen (Mp : Nat → SMap) (enc : Nat → Nat → (Nat → Bool)) (e : Nat)
    (adv : Nat → Nat → Nat)
    (hstep : ∀ a k, (Mp k).pm (enc e a) = enc e (adv k a)) :
    ∀ (l : List Nat) (m₀ : SMap) (a₀ a : Nat), m₀.pm (enc e a₀) = enc e a →
      (l.foldl (fun x k => x.comp (Mp k)) m₀).pm (enc e a₀)
        = enc e (l.foldl (fun b k => adv k b) a) := by
  intro l
  induction l with
  | nil => intro m₀ a₀ a h; exact h
  | cons k ks ih =>
      intro m₀ a₀ a h
      refine ih (m₀.comp (Mp k)) a₀ (adv k a) ?_
      show (Mp k).pm (m₀.pm (enc e a₀)) = _
      rw [h]; exact hstep a k

/-- **★★★★★★ `hval` FOR A LIST OF DISTINCT GADGETS.**

Gadget `k` maps the canonical state with accumulator `a` to the canonical state with accumulator
`adv k a`; the list's composite performs the fold of the advances. -/
theorem hval_of_advance (Mp : Nat → SMap) (enc : Nat → Nat → (Nat → Bool)) (e : Nat)
    (adv : Nat → Nat → Nat)
    (hstep : ∀ a k, (Mp k).pm (enc e a) = enc e (adv k a)) (l : List Nat) (a₀ : Nat) :
    (l.foldl (fun x k => x.comp (Mp k)) SMap.id).pm (enc e a₀)
      = enc e (l.foldl (fun b k => adv k b) a₀) :=
  hval_of_advance_gen Mp enc e adv hstep l SMap.id a₀ a₀ rfl

/-! ## §2. ★★★★★★ THE MODULAR ACCUMULATION, IN CLOSED FORM

`main.tex:384-397`'s `Ṽ`, as an equation about the fold the circuit performs. -/

/-- **Accumulating mod `M` gives the sum mod `M`.**  `loop4` is exactly this fold, one step per
window, so this is `hval`'s arithmetic content. -/
theorem foldl_modAdd (M : Nat) (hM : 0 < M) (c : Nat → Nat) :
    ∀ (l : List Nat) (a : Nat), a < M →
      l.foldl (fun x k => (x + c k) % M) a = (a + (l.map c).sum) % M := by
  intro l
  induction l with
  | nil => intro a ha; simpa using (Nat.mod_eq_of_lt ha).symm
  | cons k ks ih =>
      intro a ha
      have hlt : (a + c k) % M < M := Nat.mod_lt _ hM
      show ks.foldl (fun x j => (x + c j) % M) ((a + c k) % M) = _
      rw [ih ((a + c k) % M) hlt]
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.mod_add_mod, Nat.add_assoc]

/-- The accumulator stays in range, which is what the next gadget's `hstep` needs. -/
theorem foldl_modAdd_lt (M : Nat) (hM : 0 < M) (c : Nat → Nat) (l : List Nat) (a : Nat)
    (ha : a < M) : l.foldl (fun x k => (x + c k) % M) a < M := by
  rw [foldl_modAdd M hM c l a ha]
  exact Nat.mod_lt _ hM

/-! ## §3. ★★★★★★ THE TWO COMPOSED — `hval` AGAINST THE PAPER'S SUM

A list of gadgets each of which adds its own constant mod `M` satisfies `hval` against
`(a₀ + Σ c k) mod M`.  With `c k = r_{j,k}·C_{j,k}` this is `Ṽ`. -/

theorem hval_modAccum (Mp : Nat → SMap) (enc : Nat → Nat → (Nat → Bool)) (e : Nat)
    (M : Nat) (hM : 0 < M) (c : Nat → Nat)
    (hstep : ∀ a k, (Mp k).pm (enc e a) = enc e ((a + c k) % M))
    (l : List Nat) (a₀ : Nat) (ha₀ : a₀ < M) :
    (l.foldl (fun x k => x.comp (Mp k)) SMap.id).pm (enc e a₀)
      = enc e ((a₀ + (l.map c).sum) % M) := by
  rw [hval_of_advance Mp enc e (fun k a => (a + c k) % M) hstep l a₀]
  congr 1
  exact foldl_modAdd M hM c l a₀ ha₀

/-! ## §4. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROLS -/

/-- NON-VACUITY of §2 at a non-degenerate instance: three windows contributing `3, 4, 5` into a
mod-`7` accumulator starting at `1` give `(1+12) mod 7 = 6`. -/
theorem foldl_modAdd_witness :
    ([0, 1, 2] : List Nat).foldl (fun x k => (x + (k + 3)) % 7) 1 = 6 := by rfl

/-- **★ THE MODULUS IS LOAD-BEARING** — the same three windows without the reduction give `13`, so
§2 is not silently the plain sum and the `% M` in `hval` carries content. -/
theorem foldl_modAdd_is_not_plain_sum :
    ([0, 1, 2] : List Nat).foldl (fun x k => x + (k + 3)) 1 = 13
      ∧ ([0, 1, 2] : List Nat).foldl (fun x k => (x + (k + 3)) % 7) 1 ≠ 13 := by
  -- ⚠ no `decide` in a real theorem (project rule): rewrite by §4's computed value, then `omega`.
  exact ⟨rfl, by rw [foldl_modAdd_witness]; omega⟩

/-- **★ THE PER-GADGET ADVANCE IS LOAD-BEARING** — two gadgets with DIFFERENT advances reach a
different accumulator than either would alone, so §1's repair (per-gadget `adv`, not a single step
function) is not cosmetic: the old `∀ n k` form could not state this. -/
theorem advance_is_per_gadget :
    ([0, 1] : List Nat).foldl (fun a k => (a + (k + 1)) % 10) 0 = 3
      ∧ ([0, 0] : List Nat).foldl (fun a k => (a + (k + 1)) % 10) 0 = 2 := by
  refine ⟨rfl, rfl⟩

#verify_clean hval_of_advance_gen
#verify_clean hval_of_advance
#verify_clean foldl_modAdd
#verify_clean foldl_modAdd_lt
#verify_clean hval_modAccum
#verify_clean foldl_modAdd_witness
#verify_clean foldl_modAdd_is_not_plain_sum
#verify_clean advance_is_per_gadget

end FormalRV.Shor.ProgramAdapters.SignedBasis
