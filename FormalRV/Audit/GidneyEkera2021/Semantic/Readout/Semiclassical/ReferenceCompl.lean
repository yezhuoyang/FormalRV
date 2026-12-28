import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Semiclassical.Reference
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwRecoverCompl

/-!
# The recycled readout's recoverable outcome, through the complement

`qpe_bound` with `Runway.rw_pure_selected_ge_recoverableJ_compl` in place of the budgeted runway
theorem: the final branch family reads a recoverable outcome with probability at least
`1 − (√ehTail + √(2δ))²`, `δ = 2·nM·(P·nW + J0 + 1)/2^cm`. No padding guard is needed.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Audit.GidneyEkera2021
open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParam.GateLang
open FormalRV.QParamSpec (revN)
open FormalRV.QParamSpec.QftInv (ph)
open FormalRV.Audit.Shared.FullState (hadS topB4 iqftK)
open FormalRV.Audit.Shared.Runway (ixSet rtwN rtw_bit physT rsStateN rsStepN rmPN rmWN rm_bounds
  cosetEnc cosetEnc_lt)
open FormalRV.Audit.Shared.WordContract (word setRegN getRegN testBit_setRegN)
open Matrix

section Bound

open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.QParamSpec.BasisRail (bitWord)
open FormalRV.QParamSpec.Hoare (bandReadsProb_forgetRest_eq)
open FormalRV.Audit.SharedGadgets.SemanticProof (giqftCom giqftMat c_eval_giqftCom)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (giqft_lower)

/-- **The final branch family reads a recoverable outcome with probability at least
`1 − (√ehTail + √(2δ))²`**: any state whose retained part, the records `Bf` off the readout
forgotten, is the branch family after all `nE = (ℓ + m) + ℓ` bits. -/
theorem qpe_bound_compl {dim : Nat} (T : Nat → Nat) {K p1 p2 xw wE R0 : Nat}
    {P G L cm N g gInv p q d wM nM nW tSize ℓ m A r₀ J0 : Nat} (c : Ctx)
    (LY : QPELayout p1 p2 (P * L) xw wE R0 (ℓ + m + ℓ)) (hK : K < 2 ^ dim)
    (h1 : p1 + P * L ≤ dim) (h2 : p2 + P * L ≤ dim) (hx : xw + wE ≤ dim)
    (hfit : R0 + (ℓ + m + ℓ) ≤ dim)
    (hL : L = G + cm) (hP : 0 < P) (hG : 0 < G) (hGL : G < L) (hL2 : L < 2 * G) (hN1 : 1 < N)
    (hpp : p.Prime) (hqq : q.Prime) (hpq : p ≠ q) (hNpq : N = p * q) (hodd : N % 2 = 1)
    (hD : 2 * (d + 2 ^ m + 1) = p + q)
    (hg : g.Coprime N) (hInv : g * gInv % N = 1 % N)
    (hcap : N ≤ 2 ^ (P * G)) (hwrap : P = 1 ∨ 2 ^ ((P - 1) * G + cm + 1) ≤ J0 * N)
    (hcover : FormalRV.Audit.Shared.Runway.vwWidthN P G L ≤ nW * wM)
    (hT : ∀ k < nM, ∀ pass < 2, ∀ j < nW, ∀ a < 2 ^ (wE + wM),
      T (((2 * k + pass) * nW + j) * tSize + a) =
        SharedGadgets.Runway.tableRwN P N g gInv wE wM G L (ℓ + m) ((ℓ + m) + ℓ) k pass j a)
    (hℓ : 0 < ℓ) (hexp : (ℓ + m) + ℓ ≤ nM * wE) (hsum : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ m)
    (ρ : DensityMat dim) (Bf : List Nat) (hBlt : ∀ w ∈ Bf, w < dim)
    (hBf : ∀ w ∈ Bf, w < R0 ∨ R0 + (ℓ + m + ℓ) ≤ w)
    (hfam : forgetRest dim Bf ρ = ∑ r ∈ Finset.range (2 ^ (ℓ + m + ℓ)),
      qpePhi dim K p1 p2 (P * L) xw wE R0 (ℓ + m + ℓ) (qpeRegs T P G L cm N wE wM nW tSize nM)
          (P * cm) (ℓ + m) (ℓ + m + ℓ) r *
        (qpePhi dim K p1 p2 (P * L) xw wE R0 (ℓ + m + ℓ)
          (qpeRegs T P G L cm N wE wM nW tSize nM) (P * cm) (ℓ + m) (ℓ + m + ℓ) r)ᴴ) :
    Runway.rwComplBound (ehTail ℓ m A r₀) (2 * nM * (P * nW + J0 + 1)) cm ≤
      ∑ w ∈ Finset.range (2 ^ (ℓ + m + ℓ)),
        if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit w) (ℓ + m))
            (bitWord (fun j ↦ Nat.testBit w ((ℓ + m) + j)) ℓ)
        then (bandReadsProb dim ((List.range (ℓ + m + ℓ)).map (fun j ↦ R0 + j)) w ρ).re
        else 0 := by
  -- the virtual layout of the reference
  obtain ⟨xwV, hxwV⟩ : ∃ x, x = 2 * (P * L) := ⟨_, rfl⟩
  obtain ⟨ctrlV, hctrlV⟩ : ∃ x, x = xwV + (ℓ + m + ℓ) := ⟨_, rfl⟩
  obtain ⟨dimV, hdimV⟩ : ∃ x, x = ctrlV + 1 := ⟨_, rfl⟩
  have hJ := Runway.rw_pure_selected_ge_recoverableJ_compl dimV P G L cm N g gInv p q d wE
    wM nM nW
    tSize 0 (P * L) xwV ctrlV ℓ m A r₀ J0 T hL hP hG hGL hL2 hN1 hpp hqq hpq hNpq hodd hD hg
    hInv hcap hwrap hcover hT (by omega) (by omega) (by omega) (by omega) hℓ hexp hsum hguard
    hℓm hA hr0 hr
  dsimp only at hJ
  have hdis : ∀ w ∈ Bf, ∀ q ∈ (List.range (ℓ + m + ℓ)).map (fun j ↦ R0 + j), q ≠ w := by
    intro w hw q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have := List.mem_range.mp hj
    have := hBf w hw
    omega
  have hread : ∀ w, w < 2 ^ (ℓ + m + ℓ) →
      bandReadsProb dim ((List.range (ℓ + m + ℓ)).map (fun j ↦ R0 + j)) w ρ =
        bandReadsProb dimV ((List.range (ℓ + m + ℓ)).map (fun j ↦ xwV + j)) w
          ((giqftMat dimV 1 xwV (ℓ + m + ℓ) (ℓ + m) * ∑ x ∈ ixSet (P * cm) (ℓ + m + ℓ),
              ((1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ (ℓ + m + ℓ)) •
                word dimV (rtwN 0 (P * L) xwV (ℓ + m + ℓ) ctrlV (P * L)
                  (physT T P G L cm N wE wM nW tSize nM x))) *
            (giqftMat dimV 1 xwV (ℓ + m + ℓ) (ℓ + m) * ∑ x ∈ ixSet (P * cm) (ℓ + m + ℓ),
              ((1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ (ℓ + m + ℓ)) •
                word dimV (rtwN 0 (P * L) xwV (ℓ + m + ℓ) ctrlV (P * L)
                  (physT T P G L cm N wE wM nW tSize nM x)))ᴴ) := by
    intro w hw
    rw [← bandReadsProb_forgetRest_eq _ Bf hBlt hdis w ρ, hfam]
    exact qpe_records_read_ge T (pbV := 0) (wbV := P * L) c hL LY hK h1 h2 hx hfit (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w hw
  refine le_of_le_of_eq hJ (Finset.sum_congr rfl (fun w hw ↦ ?_))
  rw [hread w (Finset.mem_range.mp hw)]

end Bound

#verify_clean qpe_bound_compl

end FormalRV.Audit.Shared.Semiclassical
