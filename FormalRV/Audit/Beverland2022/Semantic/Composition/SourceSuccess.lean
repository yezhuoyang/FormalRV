import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Semiclassical.ReferenceCompl

/-!
# Beverland 2022: the noiseless source's success, from the final branch family

The paper prices one run and adopts a noiseless source success of `1`. What the source reads is the
recycled-window readout that Zhou2025 and Jacinto2026 share, at one piece (`P = 1`, `gSep = bits`,
`pieceLen = bits + cm`). `bv_source_success_of_family` states the success this gives: a state whose
retained part is the final branch family reads an outcome recoverable by Ekerå's lattice step with
probability at least `1 − (√ehTail + √(2K/2^cm))²`, `K = 2·numMults·(numWinMul + 2)`.
`bound_at_assumed` is that number at our assumed point (`Resource/Inputs/Assumed`): `0.9958`.

The family equation `hfam` is a hypothesis here. `Composition/Chain` discharges it from the actions
of the prefix's and the windows' statements (`bv_source_success_of_actions`, through Zhou2025's
`Driver.zh_chain` at one piece), and `Composition/Program` for the parsed program itself
(`bv_source_success`): it lowers to those statements (`Composition/Lower.bv_prog_lower`) and their
rows give the actions. `Composition/Point` reads the point off the parsed `requires`
(`bv_source_success_of_requires`) and evaluates it at the assumed point
(`bv_source_success_at_assumed`, at least `0.9958`). Left: the `requires` of `beverlandRecycled`
carry no factorisation, logarithm or period guard, so those, the paper instance's, are hypotheses.
-/

set_option autoImplicit false
set_option exponentiation.threshold 5000

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Audit.GidneyEkera2021
open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail (bitWord)
open FormalRV.Audit.Shared.Semiclassical (qpePhi qpeRegs QPELayout qpe_bound_compl)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open Matrix

/-- **A state holding the final branch family reads a recoverable outcome with probability at
least `1 − (√ehTail + √(2K/2^cm))²`**, at one piece. `qpe_bound_compl` at `P = 1`, `J0 = 1`. -/
theorem bv_source_success_of_family {dim : Nat} (T : Nat → Nat) {K p1 p2 xw wE R0 : Nat}
    {bits cm N g gInv p q d wM nM nW tSize ℓ m A r₀ : Nat} (c : Ctx)
    (LY : QPELayout p1 p2 (1 * (bits + cm)) xw wE R0 (ℓ + m + ℓ)) (hK : K < 2 ^ dim)
    (h1 : p1 + 1 * (bits + cm) ≤ dim) (h2 : p2 + 1 * (bits + cm) ≤ dim) (hx : xw + wE ≤ dim)
    (hfit : R0 + (ℓ + m + ℓ) ≤ dim)
    (hG : 0 < bits) (hcm0 : 0 < cm) (hcmb : cm < bits) (hN1 : 1 < N)
    (hpp : p.Prime) (hqq : q.Prime) (hpq : p ≠ q) (hNpq : N = p * q) (hodd : N % 2 = 1)
    (hD : 2 * (d + 2 ^ m + 1) = p + q)
    (hg : g.Coprime N) (hInv : g * gInv % N = 1 % N)
    (hcap : N ≤ 2 ^ (1 * bits))
    (hcover : FormalRV.Audit.Shared.Runway.vwWidthN 1 bits (bits + cm) ≤ nW * wM)
    (hT : ∀ k < nM, ∀ pass < 2, ∀ j < nW, ∀ a < 2 ^ (wE + wM),
      T (((2 * k + pass) * nW + j) * tSize + a) =
        SharedGadgets.Runway.tableRwN 1 N g gInv wE wM bits (bits + cm) (ℓ + m) ((ℓ + m) + ℓ) k pass
          j a)
    (hℓ : 0 < ℓ) (hexp : (ℓ + m) + ℓ ≤ nM * wE) (hsum : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ m)
    (ρ : DensityMat dim) (Bf : List Nat) (hBlt : ∀ w ∈ Bf, w < dim)
    (hBf : ∀ w ∈ Bf, w < R0 ∨ R0 + (ℓ + m + ℓ) ≤ w)
    (hfam : forgetRest dim Bf ρ = ∑ r ∈ Finset.range (2 ^ (ℓ + m + ℓ)),
      qpePhi dim K p1 p2 (1 * (bits + cm)) xw wE R0 (ℓ + m + ℓ)
          (qpeRegs T 1 bits (bits + cm) cm N wE wM nW tSize nM)
          (1 * cm) (ℓ + m) (ℓ + m + ℓ) r *
        (qpePhi dim K p1 p2 (1 * (bits + cm)) xw wE R0 (ℓ + m + ℓ)
          (qpeRegs T 1 bits (bits + cm) cm N wE wM nW tSize nM) (1 * cm) (ℓ + m) (ℓ + m + ℓ) r)ᴴ) :
    Runway.rwComplBound (ehTail ℓ m A r₀) (2 * nM * (1 * nW + 1 + 1)) cm ≤
      ∑ w ∈ Finset.range (2 ^ (ℓ + m + ℓ)),
        if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit w) (ℓ + m))
            (bitWord (fun j ↦ Nat.testBit w ((ℓ + m) + j)) ℓ)
        then (bandReadsProb dim
          ((List.range (ℓ + m + ℓ)).map (fun j ↦ R0 + j)) w ρ).re
        else 0 :=
  qpe_bound_compl T c LY hK h1 h2 hx hfit rfl one_pos hG (by omega) (by omega) hN1 hpp hqq hpq hNpq
    hodd hD hg hInv hcap (Or.inl rfl) hcover hT hℓ hexp hsum hguard hℓm hA hr0 hr ρ Bf hBlt hBf hfam

/-- **The number at the assumed point**: `ℓ = m = 1024` (`nA = 2048`, `ehL = 1024`), `cm = 44`,
`numMults = 615`, `numWinMul = 419`, cutoffs `A = 2^1031` and `r₀ = 2^1017`. -/
theorem bound_at_assumed :
    (9958 / 10000 : ℝ) ≤ Runway.rwComplBound (ehTail 1024 1024 (2 ^ 1031) (2 ^ 1017))
      (2 * 615 * (1 * 419 + 1 + 1)) 44 := by
  have ht : ehTail 1024 1024 (2 ^ 1031) (2 ^ 1017) ≤ 4144 / 1000000 := by
    simp only [ehTail]
    norm_num
  have h1 : Real.sqrt (ehTail 1024 1024 (2 ^ 1031) (2 ^ 1017)) ≤ 6438 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have h2 : Real.sqrt (2 * (((2 * 615 * (1 * 419 + 1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 44)) ≤
      25 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h10 := Real.sqrt_nonneg (ehTail 1024 1024 (2 ^ 1031) (2 ^ 1017))
  have h20 := Real.sqrt_nonneg (2 * (((2 * 615 * (1 * 419 + 1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 44))
  have hs := pow_le_pow_left₀ (add_nonneg h10 h20) (add_le_add h1 h2) 2
  unfold FormalRV.Audit.GidneyEkera2021.Runway.rwComplBound
  linarith [show ((6438 / 100000 + 25 / 100000 : ℝ)) ^ 2 ≤ 1 - 9958 / 10000 by norm_num]

#verify_clean bv_source_success_of_family
#verify_clean bound_at_assumed

end FormalRV.Audit.Beverland2022.Semantic
