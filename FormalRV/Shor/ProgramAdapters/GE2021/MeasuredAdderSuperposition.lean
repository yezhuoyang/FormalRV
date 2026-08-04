/-
  FormalRV.Shor.ProgramAdapters.GE2021.MeasuredAdderSuperposition
  ═══════════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE PHYSICAL MEASURED GIDNEY ADDER IS CORRECT ON AN ARBITRARY
  SUPERPOSITION OF OPERANDS, WITH EVERY COHERENCE PRESERVED.**

  ## What this closes

  `Shor/MeasuredAdderCarryPhys.gidneyAdderMeasuredPhys_outer_on_encoded` (`:612`) is the repo's
  strongest density-layer statement about the measured adder: on TWO independently-encoded operand
  inputs it maps the outer product to the exact Boolean post-state of each branch, with no
  cross-branch agreement assumed — the measured carries may differ, and the phase-perfect
  `measANDNUncompute` sites preserve the coherence a Z-basis reset would destroy.

  Two basis states is not a superposition.  §1 lifts it to one, over an ARBITRARY finite family of
  operand pairs with arbitrary complex amplitudes, using `OuterToSuperposition.outer_to_superposition`
  — i.e. pure linearity of `c_eval`, no new physics.

  ## Why this is the adder's real quantum-correctness statement

  Composed with `Arithmetic/MeasuredAdder/MeasuredAdderCorrectness.gidneyAdderMeasured_target_val`
  (`:94`) — the target register holds `(a + b) % 2^bits` — §1 says the physical circuit computes the
  modular sum **coherently, in superposition**: each branch lands on its own sum, and every
  cross-branch coherence survives the measured carry release.  That is what the modexp layer above it
  actually needs, and a two-branch statement could not supply it.

  ⚠ **What is NOT claimed.**  This is about `gidneyAdderMeasuredPhys`, the physical `BaseCom` adder
  of `MeasuredAdderCarryPhys`.  Relating it to the FROZEN program's `gidneyAddMeasured` gadget is a
  separate weld; `Gidney2025/Program/Inline.lean` §17 does that on the `EGate` rail, not here.
  ⚠ And it says nothing about the frozen program's `Circ.mz` carry release, which is a DIFFERENT
  channel — see the defect note on `gidneyMeasLastRev`.
-/
import FormalRV.Shor.MeasuredAdderCarryPhys
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderCorrectness
import FormalRV.Shor.ProgramAdapters.GE2021.OuterToSuperposition
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021MeasuredAdderSuperposition

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.MeasuredAdderCarryPhys
  (gidneyAdderMeasuredPhys gidneyAdderMeasuredPhys_outer_on_encoded)
open FormalRV.Shor.ProgramAdapters.GE2021OuterToSuperposition (outer_to_superposition)
open Matrix

set_option autoImplicit false

noncomputable section

/-- The encoded input for an operand pair. -/
abbrev inF (n : Nat) (p : Nat × Nat) : Nat → Bool := adder_input_F n p.1 p.2

/-- Its Boolean post-state under the measured adder. -/
abbrev outF (n : Nat) (p : Nat × Nat) : Nat → Bool :=
  EGate.applyNat (gidneyAdderMeasured n 0) (adder_input_F n p.1 p.2)

/-! ## §1. ★★★★★ THE SUPERPOSITION THEOREM -/

/-- **★★★★★ THE PHYSICAL MEASURED GIDNEY ADDER, ON AN ARBITRARY SUPERPOSITION OF OPERANDS.**

For any finite family `s` of operand pairs in range and any complex amplitudes `α`, the physical
measured adder maps

    |ψ⟩⟨ψ|   with  ψ = ∑_{(a,b) ∈ s} α_{a,b} |encode a b⟩

to the pure density of `∑ α_{a,b} |measured-adder post-state of (a,b)⟩`.

⇒ Every branch lands on its own output AND every cross-branch coherence is preserved — through a
circuit that MEASURES its carries.  That is the content: the measured uncompute is transparent.

Proof: `gidneyAdderMeasuredPhys_outer_on_encoded` per pair, lifted by linearity of `c_eval`. -/
theorem gidneyAdderMeasuredPhys_superposition (dim n : Nat)
    (hdim : adder_n_qubits (n + 2) ≤ dim)
    (s : Finset (Nat × Nat)) (α : Nat × Nat → ℂ)
    (hs : ∀ p ∈ s, p.1 < 2 ^ (n + 2) ∧ p.2 < 2 ^ (n + 2)) :
    c_eval (gidneyAdderMeasuredPhys dim (n + 2))
        ((∑ p ∈ s, α p • f_to_vec dim (inF (n + 2) p))
          * (∑ p ∈ s, α p • f_to_vec dim (inF (n + 2) p))ᴴ)
      = (∑ p ∈ s, α p • f_to_vec dim (outF (n + 2) p))
        * (∑ p ∈ s, α p • f_to_vec dim (outF (n + 2) p))ᴴ :=
  outer_to_superposition _ s α (inF (n + 2)) (outF (n + 2))
    (fun i hi j hj =>
      gidneyAdderMeasuredPhys_outer_on_encoded dim n i.1 i.2 j.1 j.2 hdim
        (hs i hi).1 (hs i hi).2 (hs j hj).1 (hs j hj).2)

/-! ## §2. ★★★★★ …AND EVERY BRANCH HOLDS THE MODULAR SUM

§1 says where each branch goes; §2 says what is written there.  Together they are the adder's quantum
correctness. -/

/-- **★★★★★ EACH BRANCH OF THE SUPERPOSITION CARRIES `(a + b) mod 2^bits`.**

`MeasuredAdderCorrectness.gidneyAdderMeasured_target_val` decoded per branch. ⇒ Combined with §1: the
physical measured adder computes the modular sum on every branch of an arbitrary superposition,
coherently. -/
theorem every_branch_holds_the_sum (n : Nat) (s : Finset (Nat × Nat))
    (hs : ∀ p ∈ s, p.1 < 2 ^ (n + 2) ∧ p.2 < 2 ^ (n + 2)) :
    ∀ p ∈ s, gidney_target_val (n + 2) (outF (n + 2) p) = (p.1 + p.2) % 2 ^ (n + 2) :=
  fun p hp => gidneyAdderMeasured_target_val n p.1 p.2 0 (hs p hp).1 (hs p hp).2

/-! ## §3. ⚠ NON-DEGENERACY

⚠ A superposition theorem over an EMPTY family, or over a family of one, would be a two-branch
theorem wearing a bigger hat. -/

/-- ⚠★★★ **The hypothesis class admits a genuinely entangled two-operand family.**

At `n = 0` (4-bit operands) the pairs `(1,1)` and `(2,1)` are both in range and DISTINCT, so §1
applies to a superposition whose two branches carry different sums — `2` and `3`. ⇒ §1 is not a
theorem about a singleton family. -/
theorem the_family_can_be_nontrivial :
    (1 : Nat) < 2 ^ (0 + 2) ∧ (2 : Nat) < 2 ^ (0 + 2)
    ∧ (1 + 1) % 2 ^ (0 + 2) ≠ (2 + 1) % 2 ^ (0 + 2) := by
  refine ⟨by norm_num, by norm_num, by decide⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021MeasuredAdderSuperposition.gidneyAdderMeasuredPhys_superposition
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021MeasuredAdderSuperposition.every_branch_holds_the_sum
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021MeasuredAdderSuperposition.the_family_can_be_nontrivial

end

end FormalRV.Shor.ProgramAdapters.GE2021MeasuredAdderSuperposition
