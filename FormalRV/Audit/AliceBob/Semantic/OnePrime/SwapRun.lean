import FormalRV.Audit.AliceBob.Semantic.OnePrime.ParkBit
import FormalRV.Audit.AliceBob.Semantic.OnePrime.Swap
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Labels.OnePrimeLab2

/-!
# The swap of `abOnePrime` on the unit's master label

`abOnePrime` calls `accYSwapG(1, dlogBase+3*cl+1, 3, dlogBase+3*(D+1)+1, 3)` after `abReduce` and
again before `abUnreduce`. The call exchanges rail 1 of position `cl` of the discrete-logarithm
register with rail 1 of the register's top position `D + 1`. The master label `oneLab` holds the
word `d` on rail 1 of that register, so the exchange replaces `d` by `parkBit cl (D + 1) d`, the
word with its bits `cl` and `D + 1` exchanged, and changes nothing else.

- `one_rail1`: wire `dlogBase + 3*k + 1` of the master label holds bit `k` of the dlog word.
- `swap_oneLab`: the master label with the two wires exchanged is the master label at the word
  `parkBit cl (D + 1) d`, on every wire.
- `swap_run`: the swap command carries a branch invariant whose labels are master labels to the
  invariant with the same records, forgotten wires and amplitudes, whose labels hold the
  exchanged dlog words. `swap_run_back` is the same stage read on labels that already hold
  exchanged words: by the involution `parkBit_parkBit` it gives the words back.

The label's record list `Wl` and the invariant's records `W` are separate lists. The label's
arguments other than the dlog word are arbitrary functions of the reading and the member, so the
stage applies after `abReduce` and before `abUnreduce` alike.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025.OnePrimeFramed (oneLab OPGeo one_off_dlog)
open FormalRV.Audit.Gidney2025.HoareLoop3Coherent (BrInv brInv_congr)

section label
variable (v : String → Nat) (h : OPGeo v) (Wl : List Nat)
  (hWl : ∀ q ∈ Wl, ¬ (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * (v "D" + 2)))
  (z y d e r m : Nat)
include h hWl

/-- wire `dlogBase + 3*k + 1` of the master label holds bit `k` of the dlog word -/
theorem one_rail1 (k : Nat) (hk : k < v "D" + 2) :
    oneLab v Wl z y d e r m (v "dlogBase" + 3 * k + 1) = d.testBit k := by
  have := h.exp_dlog
  have hn : v "dlogBase" + 3 * k + 1 ∉ Wl := fun hm ↦ hWl _ hm ⟨by omega, by omega⟩
  unfold oneLab
  rw [ite_eq_right hn, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega)]
  congr 1
  omega

/-- The master label with rail 1 of position `cl` and rail 1 of the top position `D + 1`
exchanged is the master label at the dlog word with its bits `cl` and `D + 1` exchanged. -/
theorem swap_oneLab (q : Nat) :
    swapLab (v "dlogBase" + 3 * v "cl" + 1) (v "dlogBase" + 3 * (v "D" + 1) + 1)
        (oneLab v Wl z y d e r m) q =
      oneLab v Wl z y (parkBit (v "cl") (v "D" + 1) d) e r m q := by
  have hcl := h.clD
  have hexp := h.exp_dlog
  by_cases h1 : q = v "dlogBase" + 3 * v "cl" + 1
  · rw [h1, swapLab_left, one_rail1 v h Wl hWl z y d e r m (v "D" + 1) (by omega),
      one_rail1 v h Wl hWl z y _ e r m (v "cl") (by omega), testBit_parkBit_left]
  · by_cases h2 : q = v "dlogBase" + 3 * (v "D" + 1) + 1
    · rw [h2, swapLab_right, one_rail1 v h Wl hWl z y d e r m (v "cl") (by omega),
        one_rail1 v h Wl hWl z y _ e r m (v "D" + 1) (by omega), testBit_parkBit_right]
    · rw [swapLab_off _ h1 h2]
      by_cases hq : v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * (v "D" + 2)
      · have hn : q ∉ Wl := fun hm ↦ hWl q hm hq
        have hx : ¬ (v "expBase" ≤ q ∧ q < v "expBase" + v "m") := by omega
        unfold oneLab
        simp only [ite_eq_right hn, ite_eq_right hx, ite_eq_left hq]
        by_cases hr : (q - v "dlogBase") % 3 = 1
        · rw [ite_eq_left hr, ite_eq_left hr, testBit_parkBit_off (by omega) (by omega)]
        · rw [ite_eq_right hr, ite_eq_right hr]
      · exact one_off_dlog v Wl z y d e r m _ q hq

end label

section run
variable (v : String → Nat) (h : OPGeo v) (Wl W B : List Nat)
  (hWl : ∀ q ∈ Wl, ¬ (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * (v "D" + 2)))
  (hW : ∀ w ∈ W, w < v "dim") (hB : ∀ w ∈ B, w < v "dim") (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w)
  (hWd : ∀ q ∈ W, ¬ (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * (v "D" + 2)))
  (hBd : ∀ q ∈ B, ¬ (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * (v "D" + 2)))
  {ι : Type} (S : Finset ι) (amp : Nat → ι → ℂ) (zf yf dw ef rf mf : Nat → ι → Nat)
  (rho : DensityMat (v "dim"))
include h hWl hW hB hWB hWd hBd

/-- The swap on a family of master labels: the records, the forgotten wires and the amplitudes are
kept, and every dlog word has its bits `cl` and `D + 1` exchanged. -/
theorem swap_run
    (I : BrInv W B S amp (fun m x ↦ oneLab v Wl (zf m x) (yf m x) (dw m x) (ef m x) (rf m x)
      (mf m x)) rho) :
    BrInv W B S amp (fun m x ↦ oneLab v Wl (zf m x) (yf m x)
        (parkBit (v "cl") (v "D" + 1) (dw m x)) (ef m x) (rf m x) (mf m x))
      (c_eval (swapCom (v "dim") (v "dlogBase" + 3 * v "cl" + 1)
        (v "dlogBase" + 3 * (v "D" + 1) + 1)) rho) := by
  have hcl := h.clD
  have := h.dlog_acc; have := h.acc_res; have := h.res_help; have := h.help_addr
  have := h.addr_top; have := h.top_dim
  have I1 := swap_stage (v "dlogBase" + 3 * v "cl" + 1) (v "dlogBase" + 3 * (v "D" + 1) + 1)
    (by omega) (by omega) (by omega) W B hW hB hWB
    (fun hm ↦ hWd _ hm ⟨by omega, by omega⟩) (fun hm ↦ hWd _ hm ⟨by omega, by omega⟩)
    (fun hm ↦ hBd _ hm ⟨by omega, by omega⟩) (fun hm ↦ hBd _ hm ⟨by omega, by omega⟩)
    S amp _ rho I
  exact brInv_congr I1 hW (fun _ _ _ _ ↦ rfl)
    (fun m _ x _ q _ ↦ swap_oneLab v h Wl hWl _ _ _ _ _ _ q)

/-- The swap on a family of master labels that hold exchanged dlog words gives the words back. -/
theorem swap_run_back
    (I : BrInv W B S amp (fun m x ↦ oneLab v Wl (zf m x) (yf m x)
      (parkBit (v "cl") (v "D" + 1) (dw m x)) (ef m x) (rf m x) (mf m x)) rho) :
    BrInv W B S amp (fun m x ↦ oneLab v Wl (zf m x) (yf m x) (dw m x) (ef m x) (rf m x)
        (mf m x))
      (c_eval (swapCom (v "dim") (v "dlogBase" + 3 * v "cl" + 1)
        (v "dlogBase" + 3 * (v "D" + 1) + 1)) rho) := by
  have I1 := swap_run v h Wl W B hWl hW hB hWB hWd hBd S amp zf yf
    (fun m x ↦ parkBit (v "cl") (v "D" + 1) (dw m x)) ef rf mf rho I
  simp only [parkBit_parkBit] at I1
  exact I1

end run

#verify_clean one_rail1
#verify_clean swap_oneLab
#verify_clean swap_run
#verify_clean swap_run_back

end FormalRV.Audit.AliceBob.Semantic.OnePrime
