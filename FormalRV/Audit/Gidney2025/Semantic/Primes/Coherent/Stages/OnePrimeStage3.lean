import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStages2
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Labels.OnePrimeLab3

/-!
# Spectator locality of the third loop's labels

This module prepares the third loop as a branching stage of the branch invariant. Its member labels are
spectator-local off its record span, saved band, workspace and dlog rail (`Spect3`; `lab0_spect3`,
`outLab_spect3`); its given records are written on that region (`L3Geo`, `given_not_spect`); and the row's
`ensures` names the spectator wires and the given records (`outWires_of_spect`, `given_outWires`). The
branching stage itself is `l3_stage` in `OnePrimeStage3b`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3Coherent (lab0 lab0_ite outLab givenW keyBranch keyL S0 savedN spanN endN mzB
  outWires draft l3Defs rowFuel BrInv)
open HoareLoop4LawNumeric (bind_values)

/-- the third loop's spectator wires: below `dim`, off its record span, saved band, workspace
and dlog rail -/
def Spect3 (w : String → Nat) (q : Nat) : Prop :=
  q < w "dim" ∧ (q < w "cb" ∨ endN w ≤ q) ∧
    ¬ (w "recBase" ≤ q ∧ q < w "recBase" + savedN w) ∧
    ¬ (w "ppBase" ≤ q ∧ q < w "ppBase" + 2 ^ (2 * w "w3")) ∧
    ¬ (w "addrBase" ≤ q ∧ q < w "addrBase" + 2 * w "w3") ∧
    ¬ (w "helpBase" ≤ q ∧ q < w "helpBase" + (w "addrBase" - w "helpBase")) ∧
    ¬ (w "resBase" ≤ q ∧ q < w "resBase" + (w "helpBase" - w "resBase")) ∧
    ¬ (w "dlogBase" + 1 ≤ q ∧ q < w "dlogBase" + 1 + 3 * (w "W3a" * w "w3") ∧
      (q - (w "dlogBase" + 1)) % 3 = 0)

/-- where the third loop's layout puts its given records and readout -/
structure L3Geo (w : String → Nat) : Prop where
  nodup : (givenW w).Nodup
  mz_lo : w "cb" ≤ mzB w
  mz_hi : mzB w + (w "ell" + 1) ≤ endN w
  given : ∀ q ∈ givenW w,
    (w "recBase" ≤ q ∧ q < w "recBase" + savedN w) ∨ (w "cb" ≤ q ∧ q < mzB w)
  saved : ∀ q, w "recBase" ≤ q → q < w "recBase" + savedN w → q ∈ givenW w
  given_dim : ∀ q ∈ givenW w, q < w "dim"
  res_help : w "resBase" + 3 * (w "ell" + 1) ≤ w "helpBase"
  help_addr : w "helpBase" ≤ w "addrBase"
  dlog_dim : w "dlogBase" + 1 + 3 * (w "W3a" * w "w3") ≤ w "dim"
  cb_dim : w "cb" ≤ w "dim"

section spect
variable (w : String → Nat)

theorem lab0_spect3 (z d q : Nat) (hq : Spect3 w q) : lab0 w z d q = z.testBit q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq
  unfold endN at h2
  rw [lab0_ite, ite_eq_right h3, ite_eq_right (by omega), ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7,
    ite_eq_right h8, ite_eq_left ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]

theorem lab0_reg3 (z z' d q : Nat) (hq : ¬ Spect3 w q) : lab0 w z d q = lab0 w z' d q := by
  rw [lab0_ite, lab0_ite]
  repeat (refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_))
  refine ite_congr rfl (fun h0 ↦ ?_) (fun _ ↦ rfl)
  exfalso; apply hq
  refine ⟨by omega, by show q < w "cb" ∨ w "cb" + spanN w ≤ q; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    assumption

variable {w} (G : L3Geo w)
include G

theorem given_not_spect (q : Nat) (hq : q ∈ givenW w) : ¬ Spect3 w q := by
  have := G.mz_lo; have := G.mz_hi
  rintro ⟨h1, h2, h3, -⟩
  rcases G.given q hq with h | h
  · exact h3 h
  · omega

theorem outLab_spect3 (py r z d q : Nat) (hq : Spect3 w q) : outLab w py r z d q = z.testBit q := by
  have := G.mz_lo; have := G.mz_hi; have := G.res_help; have := G.help_addr
  have hg : q ∉ givenW w := fun hm ↦ given_not_spect G q hm hq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq
  rw [outLab_ite w G.nodup, ite_eq_right (by omega), ite_eq_right hg]
  simp (disch := omega) only [ite_eq_right]
  split_ifs with ha hb
  · rw [Nat.testBit_div_two_pow]; congr 1; omega
  · rw [Nat.sub_zero]
  · exfalso; omega

theorem outLab_reg3 (py r z z' d q : Nat) (hq : ¬ Spect3 w q) :
    outLab w py r z d q = outLab w py r z' d q := by
  have := G.mz_lo; have := G.mz_hi; have := G.res_help; have := G.help_addr; have := G.cb_dim
  rw [outLab_ite w G.nodup, outLab_ite w G.nodup]
  repeat (refine ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ ?_))
  refine ite_congr rfl (fun hE ↦ ?_) (fun _ ↦ ite_congr rfl (fun h0 ↦ ?_) (fun _ ↦ rfl))
  all_goals
    exfalso; apply hq
    refine ⟨by omega, by omega, fun hs ↦ absurd (G.saved q hs.1 hs.2) ‹_›, by omega, by omega,
      by omega, by omega, by omega⟩

theorem words3_reg (f f' : Nat → Bool) (h : ∀ q, q < w "dim" → ¬ Spect3 w q → f q = f' q) :
    (canon3 w f).2 = (canon3 w f').2 := by
  have := G.dlog_dim
  show bitWord _ _ = bitWord _ _
  exact FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun k hk ↦
    h _ (by omega) (fun hs ↦ hs.2.2.2.2.2.2.2 ⟨by omega, by omega, by omega⟩))

omit G in
/-- the spectator wires are named by the row's `ensures` -/
theorem outWires_of_spect (q : Nat) (hq : Spect3 w q) : q ∈ outWires w := by
  obtain ⟨h1, h2, -⟩ := hq
  unfold outWires
  simp only [List.mem_append]
  rcases h2 with h2 | h2
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inl ((FormalRV.QParamSpec.BasisRail.mem_stride1 _ _ _).mpr ⟨Nat.zero_le _, by omega⟩)))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr ((FormalRV.QParamSpec.BasisRail.mem_stride1 _ _ _).mpr ⟨h2, by omega⟩)))))))))))

theorem given_outWires (q : Nat) (hq : q ∈ givenW w) : q ∈ outWires w := by
  unfold outWires
  simp only [List.mem_append]
  exact Or.inl (Or.inr hq)

end spect

#verify_clean lab0_spect3
#verify_clean lab0_reg3
#verify_clean outLab_spect3
#verify_clean outLab_reg3

end FormalRV.Audit.Gidney2025.OnePrimeFramed
