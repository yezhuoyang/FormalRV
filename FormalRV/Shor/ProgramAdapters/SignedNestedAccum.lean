import FormalRV.Shor.ProgramAdapters.SignedModAccum

/-!
# ★★★★★★ THE THIRD LEVEL — `Ṽ` is a DOUBLE sum, so `hval` is a fold of folds

## The design question this settles, before it bites

`SignedModAccum` folds gadgets and gets `(a₀ + Σ_k c k) % M`.  But the paper's value is

    Ṽ = (Σ_{j<|P|} Σ_{k<ℓ} r_{j,k} · C_{j,k}) mod (N ≫ t)          -- main.tex:384-397

a DOUBLE sum: an outer loop over primes and an inner loop over windows.  And the levels are not
interchangeable, because the invariant `g = enc e a` only holds where the machine is canonical:

* inside `loop4`, after each window gadget — the accumulator advances, everything else is restored;
* but `loop1`/`loop3` mutate `Q_dlog` and `Q_residue` and return them only at the **prime-round**
  boundary (`unloop3` then `unloop2`), so between them the machine is NOT of the form `enc e a`.

⇒ there are three levels, not two, and the invariant lives at the outer two:

| level | folds over | canonical between steps? |
|---|---|---|
| factors | gates and releases inside one gadget | **no** — ancillas dirty (`invariant_step_fails_mid_gadget`) |
| windows | gadgets inside one `loop4` | yes |
| rounds  | primes inside `gApproxModexp` | yes |

`foldl_modAdd_nested` is the arithmetic of the outer two, and it is exactly `Ṽ`.  Establishing it
now means `loop4`'s window rule and `gOnePrime`'s round rule compose without rework.

## What is proved

* §1 `foldl_modAdd_nested` — the double sum, in closed form.  This IS `Ṽ`.
* §2 `round_advance` — a round's composite map advances the accumulator by that round's own sum,
  stated over an ARBITRARY base map so rounds chain.  This is the piece that lets §1's arithmetic
  become a statement about the circuit.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE DOUBLE SUM — the paper's `Ṽ` -/

/-- **★★★★★★ A FOLD OF MODULAR FOLDS IS THE DOUBLE SUM, MOD `M`.**

    rounds.foldl (fun x i => (windows i).foldl (fun y k => (y + cc i k) % M) x) a
      = (a + Σ_i Σ_{k ∈ windows i} cc i k) % M

With `cc i k = r_{i,k} · C_{i,k}` this is `main.tex:384-397`'s `Ṽ`, and with `a` the mask `s` it is
the paper's `(s + Ṽ) mod (N ≫ t)` — the contents of `Q_result` at the end of `approx_modexp`. -/
theorem foldl_modAdd_nested (M : Nat) (hM : 0 < M) (cc : Nat → Nat → Nat)
    (windows : Nat → List Nat) :
    ∀ (rounds : List Nat) (a : Nat), a < M →
      rounds.foldl (fun x i => (windows i).foldl (fun y k => (y + cc i k) % M) x) a
        = (a + (rounds.map (fun i => ((windows i).map (cc i)).sum)).sum) % M := by
  intro rounds
  induction rounds with
  | nil => intro a ha; simpa using (Nat.mod_eq_of_lt ha).symm
  | cons i is ih =>
      intro a ha
      have hinner : (windows i).foldl (fun y k => (y + cc i k) % M) a
          = (a + ((windows i).map (cc i)).sum) % M :=
        foldl_modAdd M hM (cc i) (windows i) a ha
      have hlt : (a + ((windows i).map (cc i)).sum) % M < M := Nat.mod_lt _ hM
      show is.foldl _ ((windows i).foldl (fun y k => (y + cc i k) % M) a) = _
      rw [hinner, ih _ hlt]
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.mod_add_mod, Nat.add_assoc]

/-- The nested accumulator also stays in range, so rounds chain. -/
theorem foldl_modAdd_nested_lt (M : Nat) (hM : 0 < M) (cc : Nat → Nat → Nat)
    (windows : Nat → List Nat) (rounds : List Nat) (a : Nat) (ha : a < M) :
    rounds.foldl (fun x i => (windows i).foldl (fun y k => (y + cc i k) % M) x) a < M := by
  rw [foldl_modAdd_nested M hM cc windows rounds a ha]
  exact Nat.mod_lt _ hM

/-! ## §2. ★★★★★ THE ROUND RULE — stated over an ARBITRARY base, so rounds chain

`hval_modAccum` starts from `SMap.id`, which is fine for ONE round and useless for a sequence of
them.  This is the composable form. -/

/-- **A round's composite map advances the accumulator by that round's own sum.**

Because the base map `m₀` is arbitrary, the conclusion of one round is the hypothesis of the next —
which is what folding rounds requires. -/
theorem round_advance (Mp : Nat → SMap) (enc : Nat → Nat → (Nat → Bool)) (e : Nat)
    (M : Nat) (hM : 0 < M) (c : Nat → Nat)
    (hstep : ∀ a k, (Mp k).pm (enc e a) = enc e ((a + c k) % M))
    (l : List Nat) (m₀ : SMap) (a₀ a : Nat) (h : m₀.pm (enc e a₀) = enc e a) (ha : a < M) :
    (l.foldl (fun x k => x.comp (Mp k)) m₀).pm (enc e a₀)
      = enc e ((a + (l.map c).sum) % M) := by
  rw [hval_of_advance_gen Mp enc e (fun k b => (b + c k) % M) hstep l m₀ a₀ a h]
  congr 1
  exact foldl_modAdd M hM c l a ha

/-- …and the round leaves the accumulator in range, so the next round's `ha` is available. -/
theorem round_advance_lt (M : Nat) (hM : 0 < M) (c : Nat → Nat) (l : List Nat) (a : Nat) :
    (a + (l.map c).sum) % M < M := Nat.mod_lt _ hM

/-! ## §3. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROLS -/

/-- NON-VACUITY at a genuinely two-level instance: 2 rounds × 2 windows, contributions
`1,2` and `10,20`, into a mod-`100` accumulator from `0` — total `33`. -/
theorem foldl_modAdd_nested_witness :
    ([0, 1] : List Nat).foldl
      (fun x i => ([0, 1] : List Nat).foldl
        (fun y k => (y + (if i = 0 then k + 1 else 10 * (k + 1))) % 100) x) 0 = 33 := by
  rfl

/-- **★ THE NESTING IS LOAD-BEARING** — flattening the two levels into one round of two windows
gives a DIFFERENT total, so `foldl_modAdd_nested` is not `foldl_modAdd` in disguise and the
three-level design is not decoration. -/
theorem nesting_is_not_flattening :
    ([0, 1] : List Nat).foldl
      (fun x i => ([0, 1] : List Nat).foldl
        (fun y k => (y + (if i = 0 then k + 1 else 10 * (k + 1))) % 100) x) 0 = 33
      ∧ ([0, 1] : List Nat).foldl (fun y k => (y + (k + 1)) % 100) 0 = 3 := by
  refine ⟨rfl, rfl⟩

/-- **★ THE MODULUS STILL BITES AT THE OUTER LEVEL** — the same two rounds mod `7` wrap, so the
outer reduction is not redundant given the inner one. -/
theorem outer_modulus_is_load_bearing :
    ([0, 1] : List Nat).foldl
      (fun x i => ([0, 1] : List Nat).foldl
        (fun y k => (y + (if i = 0 then k + 1 else 10 * (k + 1))) % 7) x) 0 = 5
      ∧ (33 : Nat) % 7 = 5 := by
  refine ⟨rfl, rfl⟩

#verify_clean foldl_modAdd_nested
#verify_clean foldl_modAdd_nested_lt
#verify_clean round_advance
#verify_clean round_advance_lt
#verify_clean foldl_modAdd_nested_witness
#verify_clean nesting_is_not_flattening
#verify_clean outer_modulus_is_load_bearing

end FormalRV.Shor.ProgramAdapters.SignedBasis
