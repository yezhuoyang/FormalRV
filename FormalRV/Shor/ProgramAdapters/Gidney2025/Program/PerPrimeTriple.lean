/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeTriple — **A HOARE TRIPLE FOR THE WHOLE
  SHIPPED PER-PRIME BODY — and the exact point where basis-state strength stops being enough.**

  ## (a) — the leaf conversion, at its most valuable point

  `DensityParametric` proves a channel theorem for EVERY gadget on the per-prime path, up to and
  including the whole body: `gOnePrimeOn_channel` (`:4345`), where
  `gOnePrimeOn iE := Circ.expand envD 7 (gOnePrime iE)` (`:4159`) is the shipped call, expanded.

  ⇒ So composing gLoop1 ; gLoop2 ; gLoop3 ; gLoop4 ; gUnloop3 ; gUnloop2 by `htriple_seq` is
  unnecessary — the composite already has its channel, and `htriple_of_channel` turns it into a
  triple in three lines.  §1 does that.

  ## (b) — and here is the wall, stated precisely

  Every one of those channel theorems concludes on `pureOf dim f` — a single basis column.  So the
  triple in §1 can only carry BASIS-STATE predicates: its pre says "ρ is the pure state of some `f`
  satisfying φ".  That composes correctly, and it is genuinely about the shipped circuit with its
  Hadamards intact (`toBaseCom` maps `.H` to `BaseUCom.H`), but it says nothing about a superposed
  input.

  ⚠⚠ And `DensityParametric` §22 (`:4352`) records why that is not a technicality:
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
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric
  (gOnePrimeOn gOnePrimeOn_channel)

/-! ## §1. The basis-state predicate, and the triple -/

/-- "ρ is the pure state of some label satisfying `φ`" — the strongest precondition a DIAGONAL
    channel theorem can support. -/
def BasisPred (dim : Nat) (φ : (Nat → Bool) → Prop) : DensityMat dim → Prop :=
  fun ρ => ∃ f, ρ = pureOf dim f ∧ φ f

/-- **★★★★★★ THE SHIPPED PER-PRIME BODY SATISFIES A HOARE TRIPLE.**

    On a basis-state input labelled `f` with `φ f`, the whole of `gOnePrime` — all six loops, as
    `Circ.expand envD 7` produces them — leaves the basis state labelled `dSem … f`.

    ★ This is (a) completed at its most useful point: no `htriple_seq` chain down the six loops was
    needed, because `DensityParametric` already proves the composite's channel.

    ⚠ It is BASIS-STATE strength.  See the header for why that ceiling is structural, not a gap in
    this file. -/
theorem gOnePrime_triple (dim off : Nat) (hd : 0 < dim) (iE : GExpr)
    (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off (gOnePrimeOn iE) env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv
      (BasisPred dim φ)
      (gOnePrimeOn iE)
      (BasisPred dim (fun g => ∃ f, φ f ∧ g = dSem aenv off (gOnePrimeOn iE) env f)) := by
  obtain ⟨C, hC, hchan⟩ := gOnePrimeOn_channel dim off hd iE env aenv hsafe
  refine ⟨C, hC, ?_⟩
  rintro ρ ⟨f, rfl, hf⟩
  exact ⟨dSem aenv off (gOnePrimeOn iE) env f, hchan f, ⟨f, hf, rfl⟩⟩

/-- **★★★★ THE POST IS A REAL POSTCONDITION.**  Specialised to a singleton pre, the post pins the
    output label exactly — so the triple transports a known input to a known output rather than to
    "some basis state". -/
theorem gOnePrime_triple_pointwise (dim off : Nat) (hd : 0 < dim) (iE : GExpr)
    (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off (gOnePrimeOn iE) env aenv)
    (f₀ : Nat → Bool) :
    HTriple dim off env aenv
      (fun ρ => ρ = pureOf dim f₀)
      (gOnePrimeOn iE)
      (fun ρ => ρ = pureOf dim (dSem aenv off (gOnePrimeOn iE) env f₀)) := by
  obtain ⟨C, hC, hchan⟩ := gOnePrimeOn_channel dim off hd iE env aenv hsafe
  exact ⟨C, hC, fun ρ hρ => by rw [hρ]; exact hchan f₀⟩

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

The per-prime body is done at basis strength and cannot be pushed further by better plumbing:

  * `SuperpositionLift.diagonal_does_not_determine_the_channel` — a channel is not fixed by its
    diagonal;
  * `DensityParametric` §22 — the top level's Hadamard mask has no `dSem` label, so no diagonal
    channel theorem exists for `gApproxModexp` at all;
  * §2 above — `BasisPred` fails `htriple_cif`'s additivity, so it cannot even cross the program's
    own feed-forward blocks.

⇒ (b) is: re-prove `CircMzFragment.dFrag_channel_dSem` (`:1473`) with `pureOf dim f` replaced by
`f_to_vec dim f * (f_to_vec dim g)ᴴ`, then `GE2021.OuterToSuperposition.outer_to_superposition`
lifts the pair family to superpositions and every `…_channel` theorem above upgrades with it.

⚠ That induction is the one piece of this rail I have neither found pre-existing nor written.  Its
unitary cases are immediate (conjugation permutes basis labels); its measurement cases need the
`hbit` side condition that `measBitUncompute_perfect` already isolates. -/

/-! ## §4. Verifier gate -/

#verify_clean gOnePrime_triple
#verify_clean gOnePrime_triple_pointwise
#verify_clean basisPred_is_not_additive
#verify_clean basisPred_holds_of_pure

end FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeTriple
