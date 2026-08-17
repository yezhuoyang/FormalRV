/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.FibreFloorTransfer
  ═════════════════════════════════════════════════════════════
  ★★★★★ **THE ANALYTIC FLOOR, AS A TRANSFER — no circuit, no program, no QFT.**

  ⚠ **ONLY ONE GE2021 CIRCUIT MAY EXIST IN THIS REPO: the COHERENT-QFT one**
  (`Shor/Program/GE2021IdealQFT.ge2021IdealQFTFullShor`).  The semi-classical / recycled program and
  every proof path over it are being retired, because GE2021 **costs** the recycled circuit while
  **analysing** the ideal one (`main.tex:533`: *"when we analyze the success probabilities … we assume
  the use of an ideal QFT"*), and formalising the circuit the analysis actually assumes is what
  exposes the paper's space undercount.  Keeping both objects alive lets them be silently swapped and
  destroys that result.

  ## What this module is

  The one piece of the retired column that was never about a circuit at all.

      any P whose values on the good controls are `fibreControlMass`  ⟹  `1/8 ≤ ∑ good, P`

  `fibreControlMass` is circuit-free — built from `ehInput` and `ehModexpGroupTarget` — and
  `ehFibreGoodMass_ge_eighth` proves the bound from `EHNoWrap S` plus three width identifications,
  naming no circuit whatsoever.

  ⇒ So this transfers verbatim to the coherent program: whatever `P` turns out to be, the floor step
  is done.  It is kept precisely because it survives the retirement unchanged.

  ⚠ SCOPE.  This proves NOTHING about any program.  Its hypothesis is the entire content, and §2
  shows the hypothesis is not automatic.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFibrePhysicsOnly
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamFibreFloorTransfer

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly (fibreControlMass)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE TRANSFER -/

/-- **★★★★★★ ANY DISTRIBUTION WHOSE GOOD-CONTROL VALUES ARE `fibreControlMass` CLEARS `1/8`.**

`P` is an arbitrary real-valued function on controls; `h` is the only link to the Ekerå–Håstad
analysis.  No circuit and no program occurs in the statement.

⇒ The floor step of the end-to-end argument, stated so it is independent of which circuit the repo
carries.  When the coherent program's record-band distribution is identified, this is the last step. -/
theorem goodMass_ge_eighth_of_values_are_fibre
    (S : EHWeldSetting) (a b t : Nat)
    (hA : a = S.ℓ + S.m) (hB : b = S.ℓ) (ht : t = S.bits) (hnw : EHNoWrap S)
    (P : Fin (2 ^ (a + b)) → ℝ)
    (h : ∀ x ∈ goodPairControls S a b, P x = fibreControlMass S a b t x) :
    (1 / 8 : ℝ) ≤ ∑ x ∈ goodPairControls S a b, P x := by
  have hsum : (∑ x ∈ goodPairControls S a b, P x)
      = ∑ x ∈ goodPairControls S a b, fibreControlMass S a b t x :=
    Finset.sum_congr rfl (fun x hx => h x hx)
  rw [hsum,
    ← FormalRV.Audit.GidneyEkera2021.RecycledFibrePhysicsOnly.ehFibreGoodMass_eq_sum_fibreControlMass]
  exact FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.ehFibreGoodMass_ge_eighth S a b t
    hA hB ht hnw

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamFibreFloorTransfer.goodMass_ge_eighth_of_values_are_fibre

/-! ## §2. ⚠ CONTROL -/

/-- ⚠★★★★ **THE HYPOTHESIS IS NOT AUTOMATIC** — two real-valued functions on controls need not agree,
    so §1 is a transfer and not a source of the bound. -/
theorem the_transfer_hypothesis_is_not_automatic :
    ¬ (∀ (P Q : Fin (2 ^ 1) → ℝ) (x : Fin (2 ^ 1)), P x = Q x) := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) ⟨0, by norm_num⟩
  norm_num at this

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021SeamFibreFloorTransfer.the_transfer_hypothesis_is_not_automatic

end

end FormalRV.Shor.ProgramAdapters.GE2021SeamFibreFloorTransfer
