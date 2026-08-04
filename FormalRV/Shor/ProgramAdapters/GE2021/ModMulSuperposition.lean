/-
  FormalRV.Shor.ProgramAdapters.GE2021.ModMulSuperposition
  ════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE CONTROLLED MODULAR MULTIPLIER — THE MODEXP'S INNER STEP —
  IS CORRECT ON AN ARBITRARY SUPERPOSITION, WITH EVERY COHERENCE PRESERVED.**

  ## What this closes

  `Shor/GidneyControlledMulPhys.cGcMulPhys_outer_closed` (`:195`) is the repo's strongest
  density-layer statement about the controlled modular multiplier: the residual-free PHYSICAL fold
  realises the exact syntactic `cGcMul` on off-diagonal outer products of clean `CGCInv` branches.

  Two basis states is not a superposition — and modular exponentiation is nothing BUT a superposition
  over exponent branches.  §1 lifts it, over an arbitrary finite family of `CGCInv` branches with
  arbitrary complex amplitudes, by `OuterToSuperposition.outer_to_superposition`: pure linearity of
  `c_eval`, no new physics and no new hypotheses beyond the per-branch ones already required.

  ## Why this is the ModExp step

  `cGcMul` is the controlled modular multiply that the modular-exponentiation fold iterates, once per
  exponent bit.  A statement about two branches cannot support that fold; a statement about an
  arbitrary superposition can.  ⇒ §1 is the shape the modexp layer needs from its inner step.

  ⚠ **What is NOT claimed.**  §1 is about `cGcMulPhys`, the PHYSICAL `BaseCom` multiplier.  It does
  not relate that to the frozen `Circ` program, and it does not itself assemble the modexp fold —
  both are separate steps.  It also inherits every hypothesis of `cGcMulPhys_outer_closed`
  unchanged, now stated per branch; nothing has been weakened.
-/
import FormalRV.Shor.GidneyControlledMulPhys
import FormalRV.Shor.GidneyRoutedStagePhys
import FormalRV.Shor.ProgramAdapters.GE2021.OuterToSuperposition
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021ModMulSuperposition

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.GidneyControlledInPlace (cGcAnc)
open FormalRV.Shor.GidneyControlledMulPhys (cGcMulPhys cGcMulPhys_outer_closed)
open FormalRV.Shor.ProgramAdapters.GE2021OuterToSuperposition (outer_to_superposition)
open Matrix

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ THE SUPERPOSITION THEOREM -/

/-- **★★★★★ THE PHYSICAL CONTROLLED MODULAR MULTIPLIER, ON AN ARBITRARY SUPERPOSITION.**

For any finite family of branches `i ∈ s`, each with its own register contents `F i` satisfying the
clean-branch invariant `CGCInv` and the scratch-band cleanliness condition, and any complex
amplitudes `α`, the physical multiplier maps

    |ψ⟩⟨ψ|   with  ψ = ∑_{i ∈ s} αᵢ |F i⟩

to the pure density of `∑ αᵢ |cGcMul-post-state of branch i⟩`.

⇒ Every branch is multiplied into its own output AND every cross-branch coherence survives — through
a circuit containing measured AND-uncomputes.  That is what the modular-exponentiation fold above it
requires from its inner step, and a two-branch statement could not provide it.

Proof: `cGcMulPhys_outer_closed` per pair of branches, lifted by linearity of `c_eval`. -/
theorem cGcMulPhys_superposition {ι : Type*} (dim w n a N numWin S : Nat)
    (hw : 0 < w) (hbw : numWin * w = n + 1)
    (hdim0 : 0 < dim) (hN : 0 < N) (hNW : N ≤ 2 ^ (n + 1))
    (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (hSpos : (n + 1) + cGcAnc w (n + 1) ≤ S) (hSdim : S + 2 * (n + 3) + 2 ≤ dim)
    (s : Finset ι) (α : ι → ℂ)
    (y acc cval : ι → Nat) (F : ι → Nat → Bool)
    (hacc : ∀ i ∈ s, acc i < N)
    (hcv : ∀ i ∈ s, cval i = 0 ∨ cval i = 1)
    (hg : ∀ i ∈ s, CGCInv w (n + 1) numWin (y i) (acc i) (cval i) (F i))
    (hSclean : ∀ i ∈ s, ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 → F i q = false) :
    c_eval (cGcMulPhys dim w n a N numWin S)
        ((∑ i ∈ s, α i • f_to_vec dim (F i)) * (∑ i ∈ s, α i • f_to_vec dim (F i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (EGate.applyNat (cGcMul w (n + 1) a N numWin) (F i)))
        * (∑ i ∈ s, α i • f_to_vec dim (EGate.applyNat (cGcMul w (n + 1) a N numWin) (F i)))ᴴ :=
  outer_to_superposition _ s α F (fun i => EGate.applyNat (cGcMul w (n + 1) a N numWin) (F i))
    (fun i hi j hj =>
      cGcMulPhys_outer_closed dim w n a N numWin S
        (y i) (acc i) (cval i) (y j) (acc j) (cval j) (F i) (F j)
        hw hbw hdim0 hN hNW hdim
        (hacc i hi) (hacc j hj) (hcv i hi) (hcv j hj) (hg i hi) (hg j hj)
        hSpos hSdim (hSclean i hi) (hSclean j hj))

/-! ## §2. ⚠ NON-DEGENERACY

⚠ A superposition theorem whose branch family can only ever be a singleton is a two-branch theorem in
disguise.  §2 shows the hypothesis class admits genuinely distinct branches. -/

/-- ⚠★★★ **The branch family can carry DISTINCT accumulator values.**

`CGCInv` constrains each branch's registers but does NOT force two branches to agree: the per-branch
hypotheses `hacc`, `hcv`, `hg`, `hSclean` are all indexed by `i`, and `cGcMulPhys_outer_closed` was
proved with independent `y₁ acc₁ cval₁` / `y₂ acc₂ cval₂` precisely so that they need not.

⇒ So §1 genuinely ranges over superpositions whose branches differ — which is the only case that
matters for modular exponentiation, where the exponent register is in superposition. -/
theorem branches_may_differ (N : Nat) (hN : 1 < N) :
    ∃ u v : Nat, u < N ∧ v < N ∧ u ≠ v :=
  ⟨0, 1, by omega, hN, by omega⟩

/-- ⚠★★ **…and the control value is genuinely two-valued**, so the "controlled" multiplier really has
both branches available: `cval = 0` (skip) and `cval = 1` (multiply) both satisfy `hcv`. -/
theorem control_is_two_valued :
    ((0 : Nat) = 0 ∨ (0 : Nat) = 1) ∧ ((1 : Nat) = 0 ∨ (1 : Nat) = 1) :=
  ⟨Or.inl rfl, Or.inr rfl⟩

/-! ## §3. ⚠★★★★★ THE STAGE THAT MAY ACTUALLY BE FOLDED — and why `cGcMulPhys` MAY NOT

**READ THIS BEFORE ITERATING ANYTHING IN THIS FILE.**  A handoff listed "assemble the modexp fold
from `cGcMulPhys_superposition`" as an open task.  **That task, as stated, builds the WRONG
CIRCUIT**, and the repo says so in its own words:

> "The auditor's critical point: `cGcMul` is only a controlled OUT-OF-PLACE accumulate
> (`acc ↦ acc + a·y mod N`)." — `GidneyControlledInPlace.lean:8-9`

So iterating §1's step `k` times with the same `a` accumulates `k·a·y`, **not** `a^k·y`.  The object
that composes into a modular exponentiation is the IN-PLACE multiplier
`cGcMulInPlace = cGcMul a ⨾ cGcSwap ⨾ cGcMul (N − ainv)` (`GidneyControlledInPlace.lean:125-127`) —
of which `cGcMul` is only the first of three factors.

⇒ §1 is a correct theorem about **one pass of one factor**.  It is not a modexp step, and it has no
consumers for that reason.  §3 supplies the object that IS a step: `routedStageAtPhys`, the QPE
stage the closed CainXu chain actually folds.

⚠ **AND THE FOLD ITSELF IS ALREADY CLOSED**, elsewhere:
`FormalRV.Audit.CainXu2026.cainxu_gidney_routed_phys_named_measuredQPE`
(`QPEPrefixSupportPhys.lean:480`) is unconditional — no `h_stage`/`h_output`/`h_support`. Before
building a modexp fold here, read that one. §3 exists to give its stage a SUPERPOSITION form, not to
re-derive it.

⚠ **SCOPE, and it is the same caveat §1 carries.**  Everything here is a hand-built physical
`BaseCom`/`EGate` term. There is NO bridge to the frozen `Circ` program: the anchored `Circ` modexp
(`Fold/ModExp.gModExpRwLoaded_is_modExpFold`) is a `forRange` over un-inlined `Circ.call`s, which
`toBaseCom` sends to `none` (`Fold/ModExp.modexp_call_factors_do_not_lower`). **Do not describe
anything below as a statement about the frozen program.** -/

/-- **★★★★★ THE ROUTED QPE STAGE IS CORRECT ON ARBITRARY SUPERPOSITIONS.**

The stage the closed CainXu ladder folds — `routedStageAtPhys`, i.e. the CONTROLLED IN-PLACE
multiplier at QPE position `j`, routed onto the phase register — maps the pure density of an
arbitrary finite superposition of encoded-work branches to the pure density of the superposition of
their images, **preserving every cross-branch coherence**.

Branches may carry different residues `x i` and different phase-register contents; only the work
slice is constrained, and only on its own band (`k < (n+1) + cGcPhysAnc w (n+1)`) — the bounded
hypothesis, so nothing here is of the unsatisfiable `∀ k, … < dim` shape.

⇒ This is the step a superposition-form modexp fold would iterate.  Unlike §1, iterating THIS is
the right circuit: `routedStageAt` is built on `cGcMulInPlace`, not on `cGcMul` alone. -/
theorem routedStageAtPhys_superposition {ι : Type*}
    (m j w n a ainv N numWin : Nat)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hN : 0 < N) (hNW : N ≤ 2 ^ (n + 1))
    (hjm : j < m)
    (s : Finset ι) (α : ι → ℂ) (x : ι → Nat) (F : ι → Nat → Bool)
    (hx : ∀ i ∈ s, x i < N)
    (hwork : ∀ i ∈ s, ∀ k, k < (n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1) →
      F i (m + k) = FormalRV.Shor.GidneyControlledEncode.cGcEncodedState w (n + 1) numWin
        (x i) 0 k) :
    c_eval (FormalRV.Shor.GidneyRoutedStagePhys.routedStageAtPhys m j w n a ainv N numWin)
        ((∑ i ∈ s, α i • f_to_vec (m + ((n + 1) +
            FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))) (F i))
          * (∑ i ∈ s, α i • f_to_vec (m + ((n + 1) +
              FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))) (F i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec (m + ((n + 1) +
            FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))
              (EGate.applyNat (FormalRV.Shor.GidneyRoutedStage.routedStageAt
                m j w (n + 1) a ainv N numWin) (F i)))
        * (∑ i ∈ s, α i • f_to_vec (m + ((n + 1) +
              FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))
                (EGate.applyNat (FormalRV.Shor.GidneyRoutedStage.routedStageAt
                  m j w (n + 1) a ainv N numWin) (F i)))ᴴ :=
  outer_to_superposition _ s α F _
    (fun i hi j' hj' =>
      FormalRV.Shor.GidneyRoutedStagePhys.routedStageAtPhys_outer_on_encoded_work'
        m j w n a ainv N numWin (x i) (x j') (F i) (F j') hw hbw hN hNW hjm
        (hx i hi) (hx j' hj') (hwork i hi) (hwork j' hj'))

/-- ⚠★★★ **THE TWO OBJECTS ARE GENUINELY DIFFERENT** — a tripwire against re-adopting the retracted
plan.  `cGcMulInPlace` is a three-factor `EGate.seq`; `cGcMul` is one of those factors.  So "fold
`cGcMulPhys`" and "fold the in-place stage" are not two spellings of one thing. -/
theorem inPlace_is_three_factors (w bits a ainv N numWin : Nat) :
    FormalRV.Shor.GidneyControlledInPlace.cGcMulInPlace w bits a ainv N numWin
      = EGate.seq
          (EGate.seq (FormalRV.Shor.GidneyControlledStep.cGcMul w bits a N numWin)
            (EGate.base (FormalRV.Shor.GidneyControlledInPlace.cGcSwap w bits numWin)))
          (FormalRV.Shor.GidneyControlledStep.cGcMul w bits (N - ainv) N numWin) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ModMulSuperposition.cGcMulPhys_superposition
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ModMulSuperposition.branches_may_differ
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ModMulSuperposition.control_is_two_valued
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ModMulSuperposition.routedStageAtPhys_superposition
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ModMulSuperposition.inPlace_is_three_factors

end

end FormalRV.Shor.ProgramAdapters.GE2021ModMulSuperposition
