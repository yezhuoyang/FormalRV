import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwProg
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwRecover

/-!
# The runway top row's bound from its decoded `requires`

The retained state after the rows of `ge2021Ideal` with runways is the parsed inverse QFT applied to
the actual runway family `rwV5`. This module proves that this family is the vector-level family
(`rwV5_eq`) and that the decoded top `requires` bounds the probability of reading an outcome
recoverable by Ekerå's lattice step by at least `1 − ehTail − 2^{−ehB}` (`rw_top_bound`).
-/

set_option autoImplicit false

/-! ## The runway top row's bound, from its decoded `requires`

The retained state after the rows is the parsed inverse QFT applied to the actual runway family
`rwV5`. That family is normalised and, after the inverse QFT, reads an outcome recoverable by
Ekerå's lattice step with probability at least `1 − ehTail − 2^{−ehB}`; every premise comes from
the decoded top `requires`. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway
open scoped BigOperators Classical
open Matrix
open FormalRV.Core
open FormalRV.QParamSpec.Meaning (bandReadsProb)
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract

theorem rwP_mul_ge {bits G : Nat} (hG : 0 < G) : bits ≤ (bits + G - 1) / G * G := by
  have h1 := Nat.div_add_mod (bits + G - 1) G
  have h2 := Nat.mod_lt (bits + G - 1) hG
  rw [Nat.mul_comm]
  omega

/-- the actual runway family in the chain's amplitude is the vector-level family -/
theorem rwV5_eq (dim : Nat) (T : Nat → Nat)
    (P G L cm N wE wM nW tSize pb wb xw nM ctrl nE : Nat) :
    rwV5 dim T P G L cm N wE wM nW tSize pb wb xw nM ctrl nE =
      ∑ x ∈ ixSet (P * cm) nE,
        ((1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ nE) •
          word dim (rtwN pb wb xw nE ctrl (P * L) (physT T P G L cm N wE wM nW tSize nM x)) := by
  unfold rwV5
  simp only [topB4_eq]

/-- the decoded top `requires` bounds the recoverable-outcome probability of the rows'
state -/
theorem rw_top_bound (v : String → Nat) (T tb : Nat → Nat) (R : Runway.RwTopReq v T tb) :
    let P := (v "bits" + v "gSep" - 1) / v "gSep"
    let act := rwV5 (v "dim") T P (v "gSep") (v "pieceLen") (v "cm") (v "N") (v "wExp") (v "wMul")
      (v "numWinMul") (v "tSize") (v "pBase") (v "wBase") (v "expWire") (v "numMults") (v "ctrl")
      (v "nA" + v "ehL")
    let U := SemanticProof.giqftMat (v "dim") 1 (v "expWire") (v "nA" + v "ehL") (v "nA")
    (∑ i, Complex.normSq (act i 0)) = 1 ∧
    1 - ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") - 1 / 2 ^ v "ehB" ≤
      ∑ w ∈ Finset.range (2 ^ (v "nA" + v "ehL")),
      if Recoverable (v "ehL") (v "ehM") (v "ehD") (v "ehA") (v "ehR0")
          (bitWord (Nat.testBit w) (v "nA"))
          (bitWord (fun i ↦ Nat.testBit w (v "nA" + i)) (v "ehL"))
      then (bandReadsProb (v "dim") ((List.range (v "nA" + v "ehL")).map
        (fun i ↦ v "expWire" + i)) w ((U * act) * (U * act)ᴴ)).re else 0 := by
  intro P act U
  have hb := R.bits
  have hcm := R.cm
  have hcg := R.cmG
  have hG : 0 < v "gSep" := by omega
  have hL := R.piece
  have hN : 1 < v "N" := by have := R.g1; have := R.gN; omega
  have hP1 : 1 ≤ P := Nat.div_pos (by omega) hG
  have hPG : v "bits" ≤ P * v "gSep" := rwP_mul_ge hG
  have hPLle : P * v "pieceLen" ≤ P * (v "pieceLen" + 1) :=
    Nat.mul_le_mul_left P (by omega)
  have hpw : v "pBase" + P * (v "pieceLen" + 1) ≤ v "wBase" := R.pw
  have hwo : v "wBase" + P * (v "pieceLen" + 1) ≤ v "outBase" := R.wo
  have hoz : v "outBase" + P * (v "pieceLen" + 1) ≤ v "addrZone" := R.oz
  have hzx := R.zx
  have hzx' : v "addrZone" ≤ v "expWire" := le_trans (Nat.le_add_right _ _) R.zx
  have hxc := R.xc
  have hcd := R.cd
  have hnA : v "nA" = v "ehL" + v "ehM" := R.nAeq
  have hexp : v "nA" + v "ehL" ≤ v "numMults" * v "wExp" := by
    rw [R.nMc]; exact rwP_mul_ge R.wE
  obtain ⟨p, q, hpp, hqq, hpq, hNpq, hD⟩ := R.factors
  have hcop : (v "g").Coprime (v "N") := Nat.coprime_of_mul_modEq_one (v "gInv") R.ginv
  have hcap : v "N" ≤ 2 ^ (P * v "gSep") :=
    le_of_lt (lt_of_lt_of_le R.Nbits (Nat.pow_le_pow_right (by omega) hPG))
  have hcover : vwWidthN P (v "gSep") (v "pieceLen") ≤ v "numWinMul" * v "wMul" := by
    have h := R.nWc
    have h1 := Nat.div_add_mod (vwWidthN P (v "gSep") (v "pieceLen") + v "wMul" - 1) (v "wMul")
    have h2 := Nat.mod_lt (vwWidthN P (v "gSep") (v "pieceLen") + v "wMul" - 1) R.wM
    rw [← h] at h1
    rw [Nat.mul_comm] at h1
    have := R.wM
    omega
  have htab : ∀ k < v "numMults", ∀ pass < 2, ∀ j < v "numWinMul",
      ∀ a < 2 ^ (v "wExp" + v "wMul"),
        T (((2 * k + pass) * v "numWinMul" + j) * v "tSize" + a) =
          Runway.tableRwN P (v "N") (v "g") (v "gInv") (v "wExp") (v "wMul") (v "gSep")
            (v "pieceLen")
            (v "ehL" + v "ehM") ((v "ehL" + v "ehM") + v "ehL") k pass j a := by
    intro k hk pass hpass j hj a ha
    rw [← hnA]
    exact R.table k hk pass hpass j hj a (by rw [R.ts]; exact ha)
  have hact : act = ∑ x ∈ ixSet (P * v "cm") (v "nA" + v "ehL"),
      ((1 / (2 ^ (P * v "cm") : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ (v "nA" + v "ehL")) •
        word (v "dim") (rtwN (v "pBase") (v "wBase") (v "expWire") (v "nA" + v "ehL")
          (v "ctrl") (P * v "pieceLen") (physT T P (v "gSep") (v "pieceLen") (v "cm") (v "N")
            (v "wExp") (v "wMul") (v "numWinMul") (v "tSize") (v "numMults") x)) :=
    rwV5_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨?_, ?_⟩
  · rw [hact]
    exact (rw_vector_error T (nA := v "nA") (nE := v "nA" + v "ehL") (n := v "nA" + v "ehL")
      hL hP1 hG
      (by omega) (by omega) hN hcap R.wrap R.ginv hcover
      (fun k hk pass hpass j hj a ha ↦ R.table k hk pass hpass j hj a (by rw [R.ts]; exact ha))
      (by omega : v "pBase" + P * v "pieceLen" ≤ v "wBase") (by omega) (by omega) hcd _
      (normSq_amp (P * v "cm") (v "nA" + v "ehL"))).2.1
  · have h := rw_pure_selected_ge_recoverable (v "dim") P (v "gSep") (v "pieceLen") (v "cm")
      (v "N") (v "g") (v "gInv") p q (v "ehD") (v "wExp") (v "wMul") (v "numMults")
      (v "numWinMul") (v "tSize") (v "pBase") (v "wBase") (v "expWire") (v "ctrl") (v "ehL")
      (v "ehM") (v "ehA") (v "ehR0") (v "ehB") T hL hP1 hG (by omega) (by omega) hN hpp hqq hpq
      hNpq R.odd hD hcop R.ginv hcap R.wrap hcover htab (by omega) (by omega) (by omega) hcd
      (by have := R.ehL; omega) (by omega) R.ehD (by rw [← hnA]; exact R.guard)
      (by rw [← hnA]; exact R.nA5) R.ehA R.ehR0 R.ehR0M R.budget
    dsimp only at h
    rw [hact]
    simp only [U, hnA]
    rw [show v "ehL" + v "ehM" + v "ehL" = v "ehL" + v "ehM" + v "ehL" from rfl]
    exact h

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rw_top_bound
