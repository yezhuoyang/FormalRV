import FormalRV.Shor.ProgramAdapters.SignedNestedAccum

/-!
# ★★★★★★ THE ENCODING MUST BE INJECTIVE — a gap between the Lean and the prose, closed

## What I found on re-reading

`SignedMaskedState.maskedFinal_by_outcome` proves

    maskedFinal = ∑_{v<M} ∑_{e ∈ R(v)} c • |enc e v⟩

and I have been reading it as "`|ψ₂⟩` has EQUAL amplitudes on exactly `R(v)`" (`main.tex:532-538`).
The equation is true as stated — it is a reindexing of a finite sum, and `Finset.sum_nbij'` needs
nothing about `enc`.  **But the reading needs more than the equation.**  If `enc` is not injective,
two distinct index pairs `(e,v) ≠ (e',v')` denote the SAME basis vector, their terms ADD, and the
resulting state has an amplitude of `2c` somewhere — not the uniform superposition the analysis
assumes.  `enc_collision_doubles_the_amplitude` (§3) exhibits exactly that.

⚠ So `maskedFinal_by_outcome` is a theorem about the INDEXED SUM, and only under `EncInjective` is
it a theorem about the STATE.  That distinction is the sort of thing that reads as pedantry until
the analysis layer quotes "uniform over `R(v)`" and it is not true.

## What is added

* `EncInjective` — distinct `(e, v)` in range give distinct basis states.
* `maskedFinal_indices_injective` — under it, the regrouped sum's index map really is injective, so
  no two terms share a basis vector and the coefficients ARE the amplitudes.
* a concrete injective encoding (§2), so the hypothesis is not vacuous;
* the collision counterexample (§3), so it is not free.

`output_fibre_inj` (already proved) is the OTHER half of the same concern: it rules out two MASK
values colliding into one output.  Together they say the state is uniform: no collision from the
mask, none from the encoding.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo

set_option autoImplicit false

/-! ## §1. THE PROPERTY, AND WHAT IT BUYS -/

/-- **The encoding separates distinct (exponent, output) pairs.**  Bounded to the ranges the circuit
actually uses — an unbounded version would be false for any finite register. -/
def EncInjective (enc : Nat → Nat → (Nat → Bool)) (E M : Nat) : Prop :=
  ∀ e v e' v', e < E → v < M → e' < E → v' < M →
    enc e v = enc e' v' → e = e' ∧ v = v'

/-- **★★★★★ UNDER `EncInjective`, THE REGROUPED SUM'S TERMS ARE PAIRWISE DISTINCT.**

So the coefficients in `maskedFinal_by_outcome` really are the amplitudes, and `|ψ₂⟩` really is
uniform on `R(v)`.  Without this the equation still holds and the reading does not. -/
theorem maskedFinal_indices_injective (enc : Nat → Nat → (Nat → Bool)) (E W M : Nat)
    (V : Nat → Nat) (hinj : EncInjective enc E M) :
    ∀ q q' : Nat × Nat,
      q ∈ (Finset.range M ×ˢ Finset.range E).filter (fun q => InWindow W M (V q.2) q.1) →
      q' ∈ (Finset.range M ×ˢ Finset.range E).filter (fun q => InWindow W M (V q.2) q.1) →
      enc q.2 q.1 = enc q'.2 q'.1 → q = q' := by
  intro q q' hq hq' h
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq hq'
  obtain ⟨he, hv⟩ := hinj q.2 q.1 q'.2 q'.1 hq.1.2 hq.1.1 hq'.1.2 hq'.1.1 h
  exact Prod.ext hv he

/-! ## §2. A CONCRETE INJECTIVE ENCODING — so §1 is not vacuous

Two disjoint one-bit bands: wire `0` carries the exponent's low bit, wire `1` the output's.  Small,
but genuinely injective on its range, which is what the hypothesis asks. -/

/-- Exponent on wire `0`, output on wire `1`, everything else clear. -/
def encTwoBand : Nat → Nat → (Nat → Bool) :=
  fun e v => fun q => if q = 0 then decide (e = 1) else if q = 1 then decide (v = 1) else false

/-- NON-VACUITY: `encTwoBand` is injective on `E = M = 2`. -/
theorem encTwoBand_injective : EncInjective encTwoBand 2 2 := by
  intro e v e' v' he hv he' hv' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [encTwoBand, if_pos rfl] at h0
  simp only [encTwoBand, if_neg (by norm_num : (1:Nat) ≠ 0), if_pos rfl] at h1
  constructor
  · interval_cases e <;> interval_cases e' <;> simp_all
  · interval_cases v <;> interval_cases v' <;> simp_all

/-- …and it genuinely separates: the four states are pairwise different. -/
theorem encTwoBand_separates : encTwoBand 0 0 ≠ encTwoBand 1 0 ∧ encTwoBand 0 0 ≠ encTwoBand 0 1 := by
  constructor
  · intro h; have := congrFun h 0; simp [encTwoBand] at this
  · intro h; have := congrFun h 1; simp [encTwoBand] at this

/-! ## §3. ★ THE ATTRIBUTABLE NEGATIVE CONTROL — a collision doubles an amplitude -/

/-- A degenerate encoding that ignores the exponent entirely. -/
def encCollapsed : Nat → Nat → (Nat → Bool) :=
  fun _ v => fun q => if q = 1 then decide (v = 1) else false

/-- **★ WITHOUT INJECTIVITY THE READING FAILS.**

`encCollapsed` maps the distinct pairs `(0,0)` and `(1,0)` to the SAME basis state, so a two-term
sum over them is `2c • |·⟩`, not two amplitudes of `c`.  The regrouping equation is untouched; the
claim "uniform on `R(v)`" is destroyed.

⇒ `EncInjective` is load-bearing for the READING of `maskedFinal_by_outcome`, and this is why it is
now a stated hypothesis rather than an unexamined assumption. -/
theorem enc_collision_doubles_the_amplitude {dim : Nat} (c : ℂ) :
    encCollapsed 0 0 = encCollapsed 1 0
      ∧ (c • f_to_vec dim (encCollapsed 0 0) + c • f_to_vec dim (encCollapsed 1 0))
          = (2 * c) • f_to_vec dim (encCollapsed 0 0) := by
  refine ⟨rfl, ?_⟩
  rw [show encCollapsed 1 0 = encCollapsed 0 0 from rfl, ← add_smul]
  congr 1
  ring

/-- …and `encCollapsed` really is outside `EncInjective`, so §3 is attributable to the property and
not to some other difference between the two encodings. -/
theorem encCollapsed_not_injective : ¬ EncInjective encCollapsed 2 2 := by
  intro h
  have := (h 0 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl).1
  exact absurd this (by norm_num)

#verify_clean maskedFinal_indices_injective
#verify_clean encTwoBand_injective
#verify_clean encTwoBand_separates
#verify_clean enc_collision_doubles_the_amplitude
#verify_clean encCollapsed_not_injective

end FormalRV.Shor.ProgramAdapters.SignedBasis
