import FormalRV.Audit.CainXu2026.Semantic.Readout.Outcomes.HoareSuccessConditions
import FormalRV.Audit.CainXu2026.Semantic.Readout.Outcomes.HoareSuccessTables
import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareFourierReference
import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareStraddledRecoverBound
import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareIQFTRequires
import FormalRV.Audit.CainXu2026.Semantic.Preparation.HoarePreparationRequires

/-!
# Cain–Xu numerical success bound

This module proves `fourier_success_of_top`: from Cain–Xu's parsed input clauses, the per-bit inverse QFT of
the arithmetic reference reads an outcome from which Ekerå's lattice step recovers the short logarithm with
probability at least `1 − ehTail − 2^{−ehB}`. `goodWord` is the recoverable exponent-word predicate on the
exact source word split. The circuit-to-reference handoff is proved separately from the gadget contracts.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareSuccessBound
open scoped BigOperators Classical
open FormalRV.Framework Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisReadoutEvent
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open HoareSuccessConditions HoareFourierReference HoareArithmeticReference
open ProgramProof (cxDefs cxTopReq)

/-- The recoverable exponent-word predicate uses the exact source word split. -/
def goodWord (v : String → Nat) (word : Nat) : Prop :=
  Recoverable (v "ehL") (v "ehM") (v "ehD") (v "ehA") (v "ehR0")
    (bitWord (Nat.testBit word) (v "nA"))
    (bitWord (fun j ↦ Nat.testBit word (v "nA" + j)) (v "ehL"))

theorem fourier_success_of_top (F : Nat) (c : Ctx) (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) :
    1 - ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") - 1 / 2 ^ v "ehB" ≤
      ∑ word ∈ Finset.range (2 ^ (v "nA" + v "ehL")),
        if goodWord v word then
          (bandReadsProb (v "dim")
            ((List.range (v "nA" + v "ehL")).map (fun j ↦ v "expWire" + j))
            word (fourierDensity v T)).re else 0 := by
  have hs := scalars_of_top (F + 5) c v hv htop
  have hg := HoareModExpInputLayout.topGeometry_of_top F c v hv htop
  have hp := (HoarePreparationRequires.conditions_of_top (F + 2) c v hv htop).1
  have hw := HoareArithmeticAdmission.windows_of_top F c v hv htop
  have hq := HoareIQFTRequires.conditions_of_top (F + 4) c v hv htop
  obtain ⟨hpp, hqq, hpq, hNpq, hD⟩ := factorization_of_top (F + 3) c v hv htop
  have hperiod := period_of_top (F + 5) c v hv htop
  have ht : SProp'.holds cxDefs (F + 5) c
      (.cmp .eq (.var "tSize") (.pow (.lit 2) (.add (.var "wExp") (.var "wMul")))) := by
    unfold cxTopReq at htop
    simp only [SProp'.holds] at htop ⊢
    tauto
  have hts : v "tSize" = 2 ^ (v "wExp" + v "wMul") := eq_of_holds _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (hv "tSize"))
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "wExp"))
        (valN_var _ _ _ _ _ (hv "wMul")))) ht
  have htable := HoareSuccessTables.table_entries_of_top F c v T hv hT htop
  rw [hg.gap, hg.piece] at htable
  have hfw := hs.first_word
  have hfw5 := hs.first_width
  have hout := HoareStraddledRecoverBound.pure_iqft_selected_ge_recoverableS
    (v "dim") (v "bits") (v "cm") (v "N") (v "g") (v "gInv")
    (GidneyEkera2021.HoareSuccessRequires.factorN false (2 * (v "ehD" + 2 ^ v "ehM" + 1)) (v "N"))
    (GidneyEkera2021.HoareSuccessRequires.factorN true (2 * (v "ehD" + 2 ^ v "ehM" + 1)) (v "N"))
    (v "ehD") (v "wExp") (v "wMul") (v "pBase") (v "wBase") (v "expWire")
    (v "numMults") (v "numWinMul") (v "tSize") (v "ctrlWire") (v "ehL") (v "ehM") (v "nA")
    (v "nA" + v "ehL") (v "ehA") (v "ehR0") (v "ehB") T hfw rfl
    (by have := hg.cm_positive; have := hg.padding; omega) hs.modulus_gt_one
    hpp hqq hpq hNpq hs.modulus_odd hD hs.coprime hs.inverse hp.coset_capacity
    (by simpa [Nat.mul_comm] using! hw.1) (le_of_eq hts.symm)
    (by simpa [hg.width] using! hw.2) (by simpa [hg.width] using! hg.data_work)
    (by have := hg.work_ancilla; have := hg.ancilla_zone; have := hg.zone_scratch
        have := hg.scratch_order; have := hg.scratch_exponent; rw [hg.width] at *; omega)
    hp.exponent_before_control hp.control_fits htable hs.short_word_positive hq.cover
    hs.sum_bound hperiod hfw5 hs.radius_positive hs.short_positive hs.short_bound
    hs.padding_budget
  let U := GidneyEkera2021.SemanticProof.giqftMat (v "dim") 1 (v "expWire") (v "nA" + v "ehL")
    (v "nA")
  let a : Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ := arithmeticVector v T
  have hd : fourierDensity v T = (U * a) * (U * a)ᴴ := by
    change (U * (a * aᴴ)) * Uᴴ = _
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hd]
  simpa only [goodWord, U, a, arithmeticVector, arithmeticFamily,
    HoarePreparationModExp.preparationAmplitude] using! hout

#verify_clean fourier_success_of_top
end FormalRV.Audit.CainXu2026.HoareSuccessBound
