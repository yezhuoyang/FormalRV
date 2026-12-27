import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxRun1

/-!
# Prime-loop and tail labels on the approximate modexp's run

This module reads the labels of the prime loop and the tail along the approximate modexp's run on its
input family: the mask goes through its framed row, then the prime loop and the tail act as stages of the
branch invariant through their framed pair rows, and once the primes' and the tail's records are
forgotten the state is the output family. `p_in_labA` and `p_out_labA` read the prime loop's input and
output labels at a masked label, the output carrying the last dlog word and the accumulated residue
modulo `trunc`; `t_in_labA` and `t_out_labA` read the tail's, whose output has the dlog register clean
once the tail's windows clear it.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.ApproxFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareLoop3Coherent (BrInv)
open OnePrimeFramed (pW dAf)
open PrimesFramed (labU glab RegU vk pre dAf_vk dAf_vk_zero pre_zero labU_reg labU_spect wordsQ SxQ
  PT mem_PT pR loopC pFuel p_stage p_geo pFuel_pos)
open TailFramed (dA tl RegT wordsT tl_reg tl_spect tR t_stage)
open HoareTailRow (tailWidth calleeValues)
open ScatterBandFramed (wire)
open FormalRV.QParam.Ex1W (hBandComW)
open HoareDlogTables (Tables)

/-! ### The labels through the prime loop and the tail -/

section labels
variable (TB : Tables) (u : String → Nat) (L : ALay u)
include L

theorem wordsQ_labA (z y s : Nat) (hy : y < 2 ^ u "m") (hs : s < 2 ^ u "maskBits") :
    wordsQ u (labA u z y 0 s) = (y, s) := by
  have G := L.G
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.mb_f
  unfold wordsQ
  rw [FormalRV.QParamSpec.Hoare.bitWord_congr (fun j ↦ labA u z y 0 s (u "expBase" + j))
      (fun j ↦ y.testBit j) _ (fun j hj ↦ ?_),
    FormalRV.QParamSpec.Hoare.bitWord_congr
      (fun j ↦ labA u z y 0 s (u "accBase" + 1 + 3 * j))
      (fun j ↦ s.testBit j) _ (fun j hj ↦ ?_),
    HoareUnloop3StepCells.bitWord_testBit_mod, HoareUnloop3StepCells.bitWord_testBit_mod,
    Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hs]
  all_goals
    beta_reduce
    try simp only [labA]
    first
      | (rw [ite_eq_left ⟨by omega, by omega⟩]; congr 1; omega)
      | (rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
          ite_eq_left ⟨by omega, by omega⟩]; congr 1; omega)

/-- the prime loop's input label, read at a masked label, is that label -/
theorem p_in_labA (z y s q : Nat) (hs : s < 2 ^ u "maskBits") (hq : q < u "dim") :
    glab TB u 0 (bitWord (labA u z y 0 s) (u "dim"), (y, s)) q = labA u z y 0 s q := by
  unfold glab
  dsimp only
  rw [dAf_vk_zero, pre_zero, Nat.add_zero, Nat.mod_eq_of_lt (lt_of_lt_of_le hs L.G.mb_trunc)]
  by_cases hR : RegU u (u "cb") (u "recBase") q
  · rw [labU_reg u (u "cb") (u "recBase") (u "cb") (u "recBase") _ z _ _ _ q le_rfl le_rfl hR]
    exact labU_labA u L z y 0 s q hR
  · rw [labU_spect u _ _ _ _ _ _ q hR, testBit_bitWord _ _ _ hq]

/-- the prime loop's output label, read at a masked label, is the label with the last dlog word
and the accumulated residue modulo `trunc` -/
theorem p_out_labA (z y s q : Nat) (hq : q < u "dim") :
    glab TB u (u "P") (bitWord (labA u z y 0 s) (u "dim"), (y, s)) q =
      labA u z y (dAf TB (vk u (u "P")) y) ((s + pre TB u (u "P") y) % u "trunc") q := by
  unfold glab
  dsimp only
  by_cases hR : RegU u (u "cb") (u "recBase") q
  · rw [labU_reg u (u "cb") (u "recBase") (u "cb") (u "recBase") _ z _ _ _ q le_rfl le_rfl hR]
    exact labU_labA u L z y _ _ q hR
  · rw [labU_spect u _ _ _ _ _ _ q hR, testBit_bitWord _ _ _ hq]
    refine labA_off u _ _ _ _ _ _ q (fun h ↦ hR ?_)
    unfold RegU
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

omit L in
theorem wordsT_labA (z y d e : Nat) (hy : y < 2 ^ u "m") :
    wordsT (tv u) (labA u z y d e) = y := by
  unfold wordsT
  simp (disch := decide) only [tv_ne]
  rw [FormalRV.QParamSpec.Hoare.bitWord_congr _ (fun j ↦ y.testBit j) _
      (fun j hj ↦ ?_), HoareUnloop3StepCells.bitWord_testBit_mod, Nat.mod_eq_of_lt hy]
  unfold labA
  rw [ite_eq_left ⟨by omega, by omega⟩]
  congr 1; omega

/-- the tail's input label, read at a label after the primes, is that label -/
theorem t_in_labA (tanf : Nat → Nat) (z y e q : Nat) (hq : q < u "dim") :
    tl TB (tv u) tanf 0 (bitWord (labA u z y (dAf TB (vk u (u "P")) y) e) (u "dim"), y) q =
      labA u z y (dAf TB (vk u (u "P")) y) e q := by
  by_cases hR : RegT (tv u) q
  · rw [tl_reg _ _ _ _ _ z _ _ hR, tl_labA TB u L tanf 0 z z y e q hR, dA_tv]
    rfl
  · rw [tl_spect _ _ _ _ _ _ _ hR, testBit_bitWord _ _ _ hq]

/-- the tail's output label, read at a label after the primes, is the label with the dlog
register clean, once the tail's windows clear it -/
theorem t_out_labA (tanf : Nat → Nat) (z y e q : Nat) (hq : q < u "dim")
    (hdl : HoareLoop1Coherent.dl (calleeValues (tv u)) tanf (tv u "W1") (dA TB (tv u) y) y = 0) :
    tl TB (tv u) tanf (tv u "W1") (bitWord (labA u z y (dAf TB (vk u (u "P")) y) e) (u "dim"), y) q =
      labA u z y 0 e q := by
  by_cases hR : RegT (tv u) q
  · rw [tl_reg _ _ _ _ _ z _ _ hR, tl_labA TB u L tanf _ z z y e q hR, hdl]
  · rw [tl_spect _ _ _ _ _ _ _ hR, testBit_bitWord _ _ _ hq]
    refine labA_dlog u _ _ _ _ q ?_ hR
    rw [dAf_vk]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

end labels

end FormalRV.Audit.Gidney2025.ApproxFramed
