import FormalRV.Shor.ProgramAdapters.SignedReleaseKraus

/-!
# ★★★★★★ CLOSING `hclean`, AND REDUCING `hval` TO THE REPO'S EXISTING VALUE COLUMN

`SignedMaskedState.preparesMaskedState_of_phaseClean` carries two obligations:

* `hval`   — the composite permutation adds `V e` into the output register mod `M`;
* `hclean` — the composite sign vanishes on the support.

This module discharges `hclean` outright for the reversible fragment, and turns `hval` into a
statement about `Gate.applyNat` — which is the shape **every gadget value theorem in this repo
already has**.

## The one lemma that does it, and it already existed

`Arithmetic/Correctness.lean:229`:

    uc_eval_toUCom_acts_on_basis (dim) (g : Gate) (h_wt : Gate.WellTyped dim g) (f) :
      uc_eval (Gate.toUCom dim g) * f_to_vec dim f = f_to_vec dim (Gate.applyNat g f)

Read against the signed rail, that says a well-typed `Gate` has

    SignedBasisAction (Gate.toUCom dim g)  (fun _ => false)  (Gate.applyNat g)

— sign identically `false`, permutation exactly `Gate.applyNat`.  Nothing needed proving; it needed
noticing.  `signed_of_gate` is the two-line restatement, and everything below follows.

## What this closes, precisely

**`hclean`: CLOSED for the reversible fragment**, unconditionally and on any support.  Not reduced,
not hypothesised — `preparesMaskedState_of_gate` below has NO `hclean` argument at all.

**`hval`: REDUCED to `Gate.applyNat`**, i.e. to the existing value column.  It is still an
obligation — the 41 contracts — but it is now stated in the vocabulary those contracts already use,
instead of about an abstract `π`.

## ⚠ WHAT IT DOES NOT CLOSE, AND WHY THAT IS EXACTLY RIGHT

`Gate` is `{I, X, CX, CCX, seq}` — it has **no Z and no measurement**.  So this covers the
reversible arithmetic and nothing else, and the residue is precisely the two sign sources this rail
was built for:

1. the vent's `Z` / `CZ` phaseup — `signed_Z_sign_is_not_always_false` shows its sign is genuinely
   non-trivial, so it can never be covered by a `σ = fun _ => false` theorem;
2. the measured releases — `kraus_branches_are_opposite_on_set_wire` shows the `−` branch is the
   NEGATIVE of the `+` branch, so likewise.

And those two are designed to cancel each other: that is Gidney's optimization #4, and it is the
single remaining phase obligation (`SignedRelease`'s `hvent`).
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open Matrix

set_option autoImplicit false

/-! ## §1. A `Gate` IS A SIGN-FREE SIGNED ACTION -/

/-- **★★★★★★ THE RESTATEMENT.**  A well-typed `Gate`'s unitary acts on basis vectors with sign
identically `false` and permutation exactly `Gate.applyNat`.

This is `uc_eval_toUCom_acts_on_basis` (`Arithmetic/Correctness.lean:229`) read on the signed rail.
Its value is not that it is hard, but that it joins two columns that had never met: every existing
`Gate.applyNat` gadget theorem is now a `π` for this rail, and every such gadget is phase-clean by
construction. -/
theorem signed_of_gate (dim : Nat) (g : Gate) (h_wt : Gate.WellTyped dim g) :
    SignedBasisAction (Gate.toUCom dim g) (fun _ => false) (Gate.applyNat g) := by
  intro f
  rw [uc_eval_toUCom_acts_on_basis dim g h_wt f]
  simp [sgn]

/-- Bundled form, for the fold rules of `SignedLoop`. -/
theorem signedBy_of_gate (dim : Nat) (g : Gate) (h_wt : Gate.WellTyped dim g) :
    SignedBy (Gate.toUCom dim g) ⟨fun _ => false, Gate.applyNat g⟩ :=
  signed_of_gate dim g h_wt

/-! ## §2. ★★★★★★ `hclean` IS CLOSED FOR THE REVERSIBLE FRAGMENT

Note the shape: `hclean` does not appear as a hypothesis below.  It has been discharged, not
carried. -/

/-- **★★★★★★ `hval` AND NOTHING ELSE.**

A well-typed `Gate` whose `Gate.applyNat` adds `V e` into the output register mod `M` PREPARES THE
MASKED STATE — the paper's `|ψ̃₁⟩`.  There is **no phase hypothesis**: `signed_of_gate` supplies
`σ = fun _ => false`, so `PhaseCleanOn` is immediate on every support.

⇒ for the reversible half of Gidney's circuit, the entire remaining obligation is a `Gate.applyNat`
value statement, which is the form the repo's gadget contracts are already written in. -/
theorem preparesMaskedState_of_gate (dim : Nat) (g : Gate) (h_wt : Gate.WellTyped dim g)
    (enc : Nat → Nat → (Nat → Bool)) (E W M : Nat) (V : Nat → Nat) (c : ℂ)
    (hval : ∀ p ∈ Finset.range E ×ˢ Finset.range W,
      Gate.applyNat g (enc p.1 p.2) = enc p.1 ((p.2 + V p.1) % M)) :
    PreparesMaskedState (Gate.toUCom dim g) enc E W M V c :=
  preparesMaskedState_of_phaseClean (signed_of_gate dim g h_wt) enc E W M V c hval
    (fun _ _ => rfl)

/-- …and the post-measurement form: the survivors are exactly the paper's `R(v)`, all with the same
coefficient.  Again with no phase hypothesis. -/
theorem gate_maskedFinal_by_outcome (dim : Nat) (g : Gate) (h_wt : Gate.WellTyped dim g)
    (enc : Nat → Nat → (Nat → Bool)) (E W M : Nat) (V : Nat → Nat) (c : ℂ)
    (hM : 0 < M) (hWM : W ≤ M)
    (hval : ∀ p ∈ Finset.range E ×ˢ Finset.range W,
      Gate.applyNat g (enc p.1 p.2) = enc p.1 ((p.2 + V p.1) % M)) :
    uc_eval (Gate.toUCom dim g) * maskedInit dim enc E W c
      = ∑ v ∈ Finset.range M, ∑ e ∈ consistentSet E W M V v, c • f_to_vec dim (enc e v) := by
  rw [preparesMaskedState_of_gate dim g h_wt enc E W M V c hval]
  exact maskedFinal_by_outcome dim enc E W M V c hM hWM

/-! ## §3. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROLS -/

/-- The one-bit output encoding: wire `0` carries the output value mod 2, everything else clear. -/
def encBit : Nat → Nat → (Nat → Bool) :=
  fun _ s => update (fun _ => false) 0 (decide (s % 2 = 1))

/-- NON-VACUITY: `hval` is satisfiable NON-DEGENERATELY — `Gate.X 0` really does add `1 mod 2` into
the one-bit output register, at `E = 1, W = 2, M = 2, V ≡ 1`.  The gate MOVES the value; this is not
an identity witness. -/
theorem hval_witness :
    ∀ p ∈ Finset.range 1 ×ˢ Finset.range 2,
      Gate.applyNat (Gate.X 0) (encBit p.1 p.2) = encBit p.1 ((p.2 + 1) % 2) := by
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨h1, h2⟩ := hp
  interval_cases h : p.2 <;>
    · funext i
      by_cases hi : i = 0 <;> simp [encBit, Gate.applyNat, update, hi]

/-- **★ ATTRIBUTABLE NEGATIVE CONTROL 1 — the closure does NOT reach the vent.**

`Gate` has no `Z`, and the vent's sign is genuinely non-trivial, so no `σ = fun _ => false` theorem
can cover it.  Restated here so the boundary of §2 is a theorem rather than a remark. -/
theorem gate_closure_misses_the_vent (n : Nat) :
    ¬ PhaseCleanOn (fun f => f n) (Finset.univ : Finset (Fin 1))
        (fun _ => fun k => decide (k = n)) :=
  signed_Z_sign_is_not_always_false n

/-- **★ ATTRIBUTABLE NEGATIVE CONTROL 2 — nor the measured releases.**

The `−` branch of a release is the NEGATIVE of the `+` branch on a set wire, so it too is outside a
sign-free account.  These two controls together say exactly which part of Gidney's circuit §2
closes, and which part is left to the vent equation. -/
theorem gate_closure_misses_the_release (dim j : Nat) (hj : j < dim) (f : Nat → Bool)
    (hf : f j = true) :
    FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kMinus dim j * f_to_vec dim f
      = -(FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kPlus dim j * f_to_vec dim f) :=
  kraus_branches_are_opposite_on_set_wire dim j hj f hf

#verify_clean signed_of_gate
#verify_clean signedBy_of_gate
#verify_clean preparesMaskedState_of_gate
#verify_clean gate_maskedFinal_by_outcome
#verify_clean hval_witness
#verify_clean gate_closure_misses_the_vent
#verify_clean gate_closure_misses_the_release

end FormalRV.Shor.ProgramAdapters.SignedBasis
