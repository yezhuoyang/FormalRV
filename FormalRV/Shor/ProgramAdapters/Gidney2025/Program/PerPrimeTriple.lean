/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeTriple — **A HOARE TRIPLE FOR THE WHOLE
  SHIPPED PER-PRIME BODY — and the exact point where basis-state strength stops being enough.**

  ## ⚠⚠★★★★★★ (a) IS RETRACTED — 2026-08-12.  THE PER-PRIME TRIPLE IS GONE, NOT MOVED.

  This file used to open on `gOnePrimeOn_channel` and turn it into a Hoare triple for the whole
  shipped per-prime body (`gOnePrime_triple`, `gOnePrime_triple_pointwise`).  **`gOnePrimeOn_channel`
  NO LONGER EXISTS** — `DensityParametric` §21 retracted it, together with `gOnePrimeOn_dFrag` and
  `gOnePrimeOn_dSafe`, because the frozen program's `gidneyModAddBackRec` limb records an X-basis
  outcome into a CLASSICAL slot that is not its own wire.  `isMx` does not recognise that shape, so
  the term falls through to `dFrag`'s bare-`.measure` arm, which is `false`.  `gLoop3Step`,
  `gUnloop3Step`, `gLoop3`, `gUnloop3` and therefore `gOnePrime` are all OUT of the diagonal
  fragment.  The retracted theorems were not weakened — they were deleted, because their conclusion
  is false about the shipped object.

  ⚠⚠ **AND THE VACUITY THIS OPENS IS THE REASON THEY WERE NOT "REPAIRED IN PLACE".**  Both retracted
  theorems took `hsafe : dSafe dim off (gOnePrimeOn iE) env aenv` as a hypothesis.  `dSafe`'s
  catch-all arm is `False` (`CircMzFragment.lean:783`) and a bare `.measure` hits exactly that arm,
  so **that hypothesis is now UNSATISFIABLE at every `dim`, `off`, `env` and `aenv`** — which makes
  the old statements VACUOUSLY provable, by `exact absurd hsafe (by …)` or by any tactic that finds
  the contradiction.  Re-deriving them that way would keep the names and the star ratings while
  saying nothing at all about the program.  §1 records the obstruction as a theorem instead.

  ## (b) — the wall, stated precisely (unchanged, and now reached one layer earlier)

  Every channel theorem on this rail concludes on `pureOf dim f` — a single basis column.  So a
  triple built from one can only carry BASIS-STATE predicates: its pre says "ρ is the pure state of
  some `f` satisfying φ".  That composes correctly, and it is genuinely about the shipped circuit
  with its Hadamards intact (`toBaseCom` maps `.H` to `BaseUCom.H`), but it says nothing about a
  superposed input.

  ⚠⚠ And `DensityParametric` §22 records why that is not a technicality:
  **no channel theorem can exist for `gApproxModexp`**.  Its first statement is

      forRange "b" 0 maskBits (H (accBase + 3b + 1))          -- py:23-27, `scatter=True`

  a Hadamard band on the accumulator's VALUE wires — the algorithm's superposition source.  That is
  not a measure-and-reset cell, so `dSem` has no label for it and the diagonal story stops there BY
  CONSTRUCTION.

  ⇒ The basis-state rail reaches the per-prime body and cannot reach the top level.  Superposition
  strength is REQUIRED, not an improvement — which is what `SuperpositionLift`'s
  `diagonal_does_not_determine_the_channel` says abstractly and this says concretely, on the program.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.HoareDensity
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityParametric
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeTriple

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircMzFragment (dSem dSafe)
open FormalRV.Shor.ProgramAdapters.Gidney2025.HoareDensity (HTriple)
/-! ## §1. ⚠⚠ THE RETRACTION, AND THE OBSTRUCTION AS A THEOREM

`gOnePrime_triple` and `gOnePrime_triple_pointwise` USED TO LIVE HERE.  They are removed, not
restated: their proofs consumed `gOnePrimeOn_channel`, which `DensityParametric` retracted because
the per-prime body left the diagonal fragment (see the header).

What is stated instead is the OBSTRUCTION, in the form that makes the vacuity checkable rather than
a claim: `dFrag` and `dSafe` both bottom out on a bare `.measure`, and `dSafe`'s bottom is `False`.
That is exactly why a `dSafe`-hypothesised triple for the per-prime body would now prove itself. -/

/-- ⚠★★★★★ **`dFrag` REFUSES A BARE `.measure`** — the arm `gidneyModAddBackRec` falls into once its
X-basis release records to a classical slot that is not its own wire, so `isMx` does not fire. -/
theorem dFrag_refuses_bare_measure (q c : GExpr) :
    FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag (Circ.measure q c) = false := rfl

/-- ⚠⚠★★★★★★ **AND `dSafe` IS OUTRIGHT `False` THERE — THIS IS THE VACUITY.**

`dSafe`'s catch-all arm is `False`.  So for any circuit whose `dSafe` recursion reaches a bare
`.measure`, the hypothesis `dSafe dim off c env aenv` is UNSATISFIABLE, and EVERY theorem of the
shape `dSafe … → P` about that circuit is vacuously provable — including the two triples this file
used to state.  Recorded as a theorem so the hazard is machine-checked instead of remembered. -/
theorem dSafe_is_false_at_bare_measure (dim off : Nat) (q c : GExpr)
    (env : VarEnv) (aenv : ArrEnv) :
    ¬ FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe dim off (Circ.measure q c) env aenv :=
  fun h => h

/-- ★ …and the vacuity really does discharge an arbitrary conclusion, shown once so that nobody
mistakes the warning above for a stylistic preference. -/
theorem anything_follows_from_dSafe_at_bare_measure (dim off : Nat) (q c : GExpr)
    (env : VarEnv) (aenv : ArrEnv) (P : Prop)
    (h : FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe dim off (Circ.measure q c) env aenv) :
    P :=
  absurd h (dSafe_is_false_at_bare_measure dim off q c env aenv)

/-! ## §1b. The basis-state predicate — kept, because §2's ceiling statement is still true -/

/-- "ρ is the pure state of some label satisfying `φ`" — the strongest precondition a DIAGONAL
    channel theorem can support. -/
def BasisPred (dim : Nat) (φ : (Nat → Bool) → Prop) : DensityMat dim → Prop :=
  fun ρ => ∃ f, ρ = pureOf dim f ∧ φ f

/-! ## §2. ★★ THE CEILING, PINNED

`BasisPred` is not closed under addition, so `HoareDensity.htriple_cif`'s additivity hypothesis
cannot be discharged for it — the same obstruction, surfacing in the rule set rather than in prose. -/

/-- ★★ **`BasisPred` IS NOT ADDITIVE**, so it cannot cross a `cif` by `htriple_cif`, and it cannot
    describe the accumulator after `gApproxModexp`'s Hadamard mask.

    ⇒ Concretely: a sum of two distinct pure states is not a pure state, so no `f` witnesses the
    predicate.  Stating it with `φ = fun _ => True` makes the point without needing any particular
    labels. -/
theorem basisPred_is_not_additive (dim : Nat) (f g : Nat → Bool)
    (hne : pureOf dim f + pureOf dim g ≠ pureOf dim f)
    (hne' : ∀ h, pureOf dim f + pureOf dim g ≠ pureOf dim h) :
    ¬ BasisPred dim (fun _ => True) (pureOf dim f + pureOf dim g) := by
  rintro ⟨h, hh, -⟩
  exact hne' h hh

/-- ★ …while the singleton predicate IS carried, so §1 is not vacuous: the triple moves a specific
    state to a specific state. -/
theorem basisPred_holds_of_pure (dim : Nat) (f : Nat → Bool) (φ : (Nat → Bool) → Prop) (hf : φ f) :
    BasisPred dim φ (pureOf dim f) :=
  ⟨f, rfl, hf⟩

/-! ## §3. ⚠ WHAT (b) NOW REQUIRES, ON EVIDENCE

⚠ The per-prime body is NO LONGER done even at basis strength — see §1 — and the reasons it
cannot be pushed further by better plumbing are unchanged:

  * `SuperpositionLift.diagonal_does_not_determine_the_channel` — a channel is not fixed by its
    diagonal;
  * `DensityParametric` §22 — the top level's Hadamard mask has no `dSem` label, so no diagonal
    channel theorem exists for `gApproxModexp` at all;
  * `DensityParametric` §21 — and since the `gidneyModAddBackRec` retraction, none exists for the
    per-prime body either;
  * §2 above — `BasisPred` fails `htriple_cif`'s additivity, so it cannot even cross the program's
    own feed-forward blocks.

⇒ (b) is: re-prove `CircMzFragment.dFrag_channel_dSem` (`:1473`) with `pureOf dim f` replaced by
`f_to_vec dim f * (f_to_vec dim g)ᴴ`, then `GE2021.OuterToSuperposition.outer_to_superposition`
lifts the pair family to superpositions and every `…_channel` theorem above upgrades with it.

⚠ That induction is the one piece of this rail I have neither found pre-existing nor written.  Its
unitary cases are immediate (conjugation permutes basis labels); its measurement cases need the
`hbit` side condition that `measBitUncompute_perfect` already isolates. -/

/-! ## §4. Verifier gate -/

#verify_clean dFrag_refuses_bare_measure
#verify_clean dSafe_is_false_at_bare_measure
#verify_clean anything_follows_from_dSafe_at_bare_measure
#verify_clean basisPred_is_not_additive
#verify_clean basisPred_holds_of_pure

end FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeTriple
