import FormalRV.Shor.ProgramAdapters.SignedEndToEnd

/-!
# ★★★★★★ `hval` FOR A FOLD — by INVARIANT, not by computing the composite

## The global view that picks the tool

`hval` asks for `m.pm (enc e s) = enc e ((s + V e) % M)` where `m` is the fold of a factor list's
maps.  Computing that fold explicitly does not scale: the paper's program is `|P|` prime rounds each
with four windowed loops, so the composite `pm` is a term nobody will ever read, and every gadget
would need its own bespoke calculation.

The scalable form is the one every imperative correctness proof uses: **an invariant, advanced one
step at a time.**  `foldl_comp_pm_invariant` is that rule, and it is the last piece of general
machinery this layer needs — `hval` for any factor list follows from a per-step fact.

## ⚠ THE GRANULARITY TRAP — stated here so it is not discovered late

The natural invariant is

    Q n g   :=   g = enc e (acc n)          -- "the machine is in canonical state with accumulator acc n"

and it is **FALSE between the factors of a single gadget**: mid-gadget the ancillas are dirty, the
carry wires hold intermediate values, and the machine is simply not of the form `enc e _`.  It
becomes true again only at gadget BOUNDARIES, where the ancillas have been returned.

⇒ `foldl_comp_pm_invariant` must be instantiated with `M k` = the k-th **GADGET's composite map**,
not the k-th factor's.  The rule itself is granularity-agnostic — it is the INVARIANT that is not —
and `invariant_step_fails_mid_gadget` below exhibits the failure concretely so the trap is a theorem
rather than a comment.

This is why `SignedFactorList` gives a gadget its `BranchAction` as a fold over factors, and this
module then folds over GADGETS: two levels, and the invariant lives only at the outer one.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open Matrix

set_option autoImplicit false

/-! ## §1. THE INVARIANT RULE -/

/-- **★★★★★★ `hval` FOR A FOLD, BY INVARIANT.**

If a predicate `Q` indexed by a step counter is advanced by every map in the list, then the fold's
permutation carries `Q n` to `Q (n + length)`.

This is the rule that makes `hval` a per-step obligation instead of a composite computation. -/
theorem foldl_comp_pm_invariant (Mp : Nat → SMap) (Q : Nat → (Nat → Bool) → Prop)
    (hstep : ∀ n k g, Q n g → Q (n + 1) ((Mp k).pm g)) :
    ∀ (l : List Nat) (n : Nat) (m₀ : SMap) (f : Nat → Bool),
      Q n (m₀.pm f) →
      Q (n + l.length) ((l.foldl (fun a k => a.comp (Mp k)) m₀).pm f) := by
  intro l
  induction l with
  | nil => intro n m₀ f h; simpa using h
  | cons k ks ih =>
      intro n m₀ f h
      have h' : Q (n + 1) ((m₀.comp (Mp k)).pm f) := hstep n k (m₀.pm f) h
      have := ih (n + 1) (m₀.comp (Mp k)) f h'
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- The form `hval` is actually stated in: start at the identity map, end with an equality. -/
theorem foldl_comp_pm_eq_of_invariant (Mp : Nat → SMap) (Q : Nat → (Nat → Bool) → Prop)
    (hstep : ∀ n k g, Q n g → Q (n + 1) ((Mp k).pm g)) (l : List Nat) (f : Nat → Bool)
    (h0 : Q 0 f) (target : Nat → Bool)
    (hfinal : ∀ g, Q l.length g → g = target) :
    (l.foldl (fun a k => a.comp (Mp k)) SMap.id).pm f = target :=
  hfinal _ (by simpa using foldl_comp_pm_invariant Mp Q hstep l 0 SMap.id f (by simpa using h0))

/-! ## §2. THE ACCUMULATOR INSTANCE — the shape `hval` needs

`Q n g := g = enc e (acc n)`: the machine is in canonical form with the accumulator at step `n`. -/

/-- **★★★★★ `hval` FROM A PER-GADGET ACCUMULATION STEP.**

If gadget `k` advances the canonical state's accumulator from `acc n` to `acc (n+1)`, then the whole
list carries `enc e (acc 0)` to `enc e (acc l.length)`.

⚠ `hstep` is stated at GADGET granularity — see the header, and
`invariant_step_fails_mid_gadget` below. -/
theorem hval_of_accumulation (Mp : Nat → SMap) (enc : Nat → Nat → (Nat → Bool)) (e : Nat)
    (acc : Nat → Nat)
    (hstep : ∀ n k, (Mp k).pm (enc e (acc n)) = enc e (acc (n + 1)))
    (l : List Nat) :
    (l.foldl (fun a k => a.comp (Mp k)) SMap.id).pm (enc e (acc 0)) = enc e (acc l.length) := by
  refine foldl_comp_pm_eq_of_invariant Mp (fun n g => g = enc e (acc n)) ?_ l _ rfl _ ?_
  · intro n k g hg; rw [hg]; exact hstep n k
  · intro g hg; exact hg

/-! ## §3. ⚠ THE GRANULARITY TRAP, AS A THEOREM

The invariant `g = enc e (acc n)` is not preserved by an ARBITRARY factor — only by one that
returns the machine to canonical form.  Here is a factor that breaks it: a single `X` on a wire the
encoding does not vary. -/

/-- A one-wire encoding that never touches wire `1`. -/
def encFlat : Nat → Nat → (Nat → Bool) := fun _ s => update (fun _ => false) 0 (decide (s % 2 = 1))

/-- **★ THE TRAP, EXHIBITED.**  A factor that flips wire `1` — an ancilla the encoding pins to
`false` — takes a canonical state OUT of canonical form, so the accumulator invariant fails at that
step no matter what `acc` is.  Mid-gadget factors do exactly this.

⇒ instantiate `hval_of_accumulation` at gadget boundaries, never per factor. -/
theorem invariant_step_fails_mid_gadget (e : Nat) (a : Nat) :
    ∀ b : Nat, update (encFlat e a) 1 true ≠ encFlat e b := by
  intro b h
  have := congrFun h 1
  simp [encFlat, update] at this

/-! ## §4. NON-VACUITY — the accumulation rule fires on a real accumulation -/

/-- NON-VACUITY: at the one-bit register, a list of `n` "add 1 mod 2" gadgets really does advance the
accumulator `n` times.  The step is genuine (the map is not the identity) and the conclusion is the
accumulated value, so `hval_of_accumulation` is not vacuously applicable. -/
theorem hval_of_accumulation_witness (e : Nat) (l : List Nat) :
    ((l.foldl (fun a k =>
        a.comp ⟨fun _ => false, fun g => update g 0 (!g 0)⟩) SMap.id)).pm (encFlat e 0)
      = encFlat e (l.length % 2) := by
  have hstep : ∀ n k : Nat,
      (⟨fun _ => false, fun g => update g 0 (!g 0)⟩ : SMap).pm (encFlat e (n % 2))
        = encFlat e ((n + 1) % 2) := by
    intro n _
    funext i
    by_cases hi : i = 0 <;> rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
      simp [encFlat, update, hi, h, Nat.add_mod]
  have := hval_of_accumulation (fun _ => ⟨fun _ => false, fun g => update g 0 (!g 0)⟩)
    encFlat e (fun n => n % 2) hstep l
  simpa using this

/-- …and the step really moves the value, so §4 is not the identity in disguise. -/
theorem accumulation_step_moves_the_value (e : Nat) :
    encFlat e 0 ≠ encFlat e 1 := by
  intro h
  have := congrFun h 0
  simp [encFlat, update] at this

#verify_clean foldl_comp_pm_invariant
#verify_clean foldl_comp_pm_eq_of_invariant
#verify_clean hval_of_accumulation
#verify_clean invariant_step_fails_mid_gadget
#verify_clean hval_of_accumulation_witness
#verify_clean accumulation_step_moves_the_value

end FormalRV.Shor.ProgramAdapters.SignedBasis
