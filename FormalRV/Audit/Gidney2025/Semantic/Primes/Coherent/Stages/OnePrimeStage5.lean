import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStage3b
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Labels.OnePrimeLab4

/-!
# Spectator locality of the reverse third loop's labels

This module shows that the reverse third loop's member labels are spectator-local off its record band, slot,
flag, workspace, residue rail and dlog rail (`SpectU3`): its input and output labels read the spectator word
there (`tpInIn_spect`, `tpOutIn_spect`) and ignore it elsewhere (`tpInIn_reg`, `tpOutIn_reg`). The keyed
stage over the readings of the forward records is assembled in `OnePrimeStage5b` and `OnePrimeStage5c`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareUnloop3Coherent (tpIn tpOut tpInIn tpOutIn tpInIn_ite tpOutIn_ite slotA topW RWn
  recWires oldN S0R)
open HoareUnloop3StepLowering (flag)
open HoareUnloop3RoundsCells (withU2)
open HoareLoop3Coherent (keyL)
open HoareLoop4LawNumeric (bind_values)
open HoareDlogTables (Tables)

/-- the reverse third loop's spectator wires -/
def SpectU3 (w : String → Nat) (q : Nat) : Prop :=
  q < w "dim" ∧ (q < w "cb" ∨ w "cb" + topW w ≤ q) ∧ q ≠ slotA w ∧ q ≠ flag w ∧
    ¬ (w "helpBase" + 2 ≤ q ∧ q < w "helpBase" + 2 + 3 * (w "ell" + 1) ∧
      (q - (w "helpBase" + 2)) % 3 = 0) ∧
    ¬ (w "helpBase" + 1 ≤ q ∧ q < w "helpBase" + 1 + 3 * (w "ell" + 1) ∧
      (q - (w "helpBase" + 1)) % 3 = 0) ∧
    ¬ (w "helpBase" ≤ q ∧ q < w "helpBase" + 3 * (w "ell" + 1) ∧ (q - w "helpBase") % 3 = 0) ∧
    ¬ (w "ppBase" ≤ q ∧ q < w "ppBase" + 2 ^ (2 * w "w3")) ∧
    ¬ (w "addrBase" ≤ q ∧ q < w "addrBase" + 2 * w "w3") ∧
    ¬ (w "resBase" + 1 ≤ q ∧ q < w "resBase" + 1 + 3 * RWn w ∧
      (q - (w "resBase" + 1)) % 3 = 0) ∧
    ¬ (w "dlogBase" + 1 ≤ q ∧ q < w "dlogBase" + 1 + 3 * (w "W3a" * w "w3") ∧
      (q - (w "dlogBase" + 1)) % 3 = 0)

section spect
variable (T : Tables) (w : String → Nat)

theorem tpInIn_spect (z d q : Nat) (hq : SpectU3 w q) : tpInIn T w z d q = z.testBit q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hq
  rw [tpInIn_ite, ite_eq_right h3, ite_eq_right (by omega), ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7,
    ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_right h11, ite_eq_left ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]

theorem tpInIn_reg (z z' d q : Nat) (hq : ¬ SpectU3 w q) : tpInIn T w z d q = tpInIn T w z' d q := by
  rw [tpInIn_ite, tpInIn_ite]
  repeat (refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_))
  refine ite_congr rfl (fun h0 ↦ ?_) (fun _ ↦ rfl)
  exfalso; apply hq
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem tpOutIn_spect (z d q : Nat) (hq : SpectU3 w q) : tpOutIn T w z d q = z.testBit q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hq
  rw [tpOutIn_ite, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9,
    ite_eq_right h10, ite_eq_right h11]
  split_ifs with ha hb
  · rw [Nat.testBit_shiftRight]; congr 1; omega
  · rw [Nat.sub_zero]
  · exfalso; omega

theorem tpOutIn_reg (hcb : w "cb" ≤ w "dim") (z z' d q : Nat) (hq : ¬ SpectU3 w q) :
    tpOutIn T w z d q = tpOutIn T w z' d q := by
  rw [tpOutIn_ite, tpOutIn_ite]
  repeat (refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_))
  refine ite_congr rfl (fun hE ↦ ?_) (fun _ ↦ ite_congr rfl (fun h0 ↦ ?_) (fun _ ↦ rfl))
  all_goals
    exfalso; apply hq
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

end spect

#verify_clean tpInIn_reg
#verify_clean tpOutIn_reg

end FormalRV.Audit.Gidney2025.OnePrimeFramed
