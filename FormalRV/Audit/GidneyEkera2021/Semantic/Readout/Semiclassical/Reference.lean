import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwRecover
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Reference

/-!
# The recycled readout's records read GE2021's inverse-QFT distribution

GE2021's parsed `gIdealIQFT` row acts as the ideal inverse QFT on its exponent band
(`virtual_iqft`), so the records of the recycled-window phase estimation read `v` with the
probability that GE2021's exponent band reads `v` after its inverse QFT (`qpe_records_read_ge`);
GE2021's runway theorem for a coset floor `J0` (`rw_pure_selected_ge_recoverableJ`) then bounds the
recoverable-outcome probability (`qpe_bound`). Zhou2025 and Jacinto2026 instantiate it; the layout
and branch lemmas are `Audit/Semantic/Shared/Readout/Semiclassical/Recycled/Reference`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Audit.GidneyEkera2021 FormalRV.Audit.Shared FormalRV.Audit.SharedGadgets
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

/-! ## The virtual reference -/

open FormalRV.Audit.SharedGadgets.SemanticProof (giqftCom giqftMat c_eval_giqftCom)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (giqft_lower)

/-- GE2021's inverse QFT on a layout of its own, with the band at `xwV`: its parsed call's row
acts on words as the band superposition of `iqftK` (as GE2021's top reads it). -/
theorem virtual_iqft (c : Ctx) (dimV xwV nA nE : Nat) (h1 : 0 < nA) (h2 : nA < nE)
    (h3 : nE - nA ≤ nA) (h4 : xwV + nE ≤ dimV) :
    FormalRV.Audit.Shared.WordContract.PairAction (giqftCom dimV 1 xwV nE nA) id
      (FormalRV.Audit.Shared.WordContract.BandSup dimV xwV nE (iqftK 1 nA nE)) := by
  let c6 := WordContract.bindCtx c [("dim", dimV), ("expWire", xwV), ("nE", nE), ("nA", nA)]
  have hc6 : FormalRV.Audit.SharedGadgets.IQFTBit.IQFTParS c6 xwV nE nA := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [c6, WordContract.bindCtx, Ctx.lookupVar]
  have hd6 : c6.lookupVar "dim" = (dimV : ℂ) := by
    simp [c6, FormalRV.Audit.SharedGadgets.WordContract.bindCtx, Ctx.lookupVar]
  obtain ⟨C6, hl6, hb6⟩ := FullState.iqft_parsedCall 0 0 dimV xwV nE nA c6 hc6 hd6 [] [] []
  have hC6 : C6 = giqftCom dimV 1 xwV nE nA := Option.some.inj (hl6.symm.trans
    (giqft_lower (aenv := []) dimV xwV nE nA 0 [] [] _ _ _ MapExpr.idM rfl rfl rfl rfl))
  have i6 := FullState.iqft_rowAction 0 dimV xwV nE nA c6 hc6 hd6 h1 h2 h3 h4 C6 hb6
  have h := FormalRV.Audit.SharedGadgets.FullState.iqftState_bandSup dimV xwV 1 nA nE (by omega)
  rw [Nat.mul_one] at h
  rw [← hC6, ← h]
  exact i6

/-- **The records read GE2021's inverse-QFT distribution**: for every outcome word `v`, the
probability that the records read `v` on the final branch family is the probability that
GE2021's exponent band reads `v` after the inverse QFT on the actual runway family, on a layout
with the band at `xwV` (the family `rw_pure_selected_ge_recoverableJ` bounds). -/
theorem qpe_records_read_ge {dim dimV : Nat} (T : Nat → Nat)
    {K p1 p2 xw wE R0 pbV wbV xwV ctrlV : Nat}
    {P G L cm N wM nW tSize nM nA nE : Nat} (c : Ctx) (hL : L = G + cm)
    (LY : QPELayout p1 p2 (P * L) xw wE R0 nE) (hK : K < 2 ^ dim) (h1 : p1 + P * L ≤ dim)
    (h2 : p2 + P * L ≤ dim) (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (hpwV : pbV + P * L ≤ wbV) (hwV : wbV + P * L ≤ xwV) (hxcV : xwV + nE ≤ ctrlV)
    (hcdV : ctrlV < dimV) (hA1 : 0 < nA) (hA2 : nA < nE) (hA3 : nE - nA ≤ nA) (v : Nat)
    (hv : v < 2 ^ nE) :
    bandReadsProb dim ((List.range nE).map (fun j ↦ R0 + j)) v
        (∑ r ∈ Finset.range (2 ^ nE),
          qpePhi dim K p1 p2 (P * L) xw wE R0 nE (qpeRegs T P G L cm N wE wM nW tSize nM)
              (P * cm) nA nE r *
            (qpePhi dim K p1 p2 (P * L) xw wE R0 nE (qpeRegs T P G L cm N wE wM nW tSize nM)
              (P * cm) nA nE r)ᴴ) =
      bandReadsProb dimV ((List.range nE).map (fun j ↦ xwV + j)) v
        ((giqftMat dimV 1 xwV nE nA * ∑ x ∈ ixSet (P * cm) nE,
            ((1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ nE) •
              word dimV (rtwN pbV wbV xwV nE ctrlV (P * L)
                (physT T P G L cm N wE wM nW tSize nM x))) *
          (giqftMat dimV 1 xwV nE nA * ∑ x ∈ ixSet (P * cm) nE,
            ((1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ nE) •
              word dimV (rtwN pbV wbV xwV nE ctrlV (P * L)
                (physT T P G L cm N wE wM nW tSize nM x)))ᴴ) := by
  have hregs := fun x ↦ qpeRegs_lt T P G L cm N wE wM nW tSize hL nM x
  have hon := (virtual_iqft c dimV xwV nA nE hA1 hA2 hA3 (by omega)).on_sum (ixSet (P * cm) nE)
    (fun _ ↦ topB4 (P * cm) nE)
    (fun x ↦ rtwN pbV wbV xwV nE ctrlV (P * L) (physT T P G L cm N wE wM nW tSize nM x))
    (fun x _ ↦ ⟨FormalRV.Audit.Shared.Runway.rtw_lt (dim := dimV) hpwV hwV hxcV hcdV _, rfl⟩)
  rw [c_eval_giqftCom] at hon
  have hc : (1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ nE = topB4 (P * cm) nE :=
    (FormalRV.Audit.SharedGadgets.FullState.topB4_eq _ _).symm
  rw [hc, Matrix.conjTranspose_mul]
  simp only [← Matrix.mul_assoc] at hon ⊢
  rw [hon, qpe_band_read LY hK h1 h2 hx hfit _ (P * cm) nA v hregs hv]
  refine Eq.trans ?_ (ge_band_read (pb := pbV) (wb := wbV) (PL := P * L) (nE := nE)
    (dimV := dimV) (xwV := xwV) (ctrlV := ctrlV) (qpeRegs T P G L cm N wE wM nW tSize nM) (P * cm)
    v (topB4 (P * cm) nE) (iqftK 1 nA nE) hpwV hwV hxcV hcdV hregs hv).symm
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  congr 2
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [semiAmp_iqft (P * cm) nA nE v x (by omega) (by omega)]

/-! ## The bound -/

section Bound

open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.QParamSpec.BasisRail (bitWord)
open FormalRV.QParamSpec.Hoare (bandReadsProb_forgetRest_eq)

/-- **The final branch family reads a recoverable outcome with probability at least
`1 − ehTail − 2^{−B}`, and has trace one**: any state whose retained part, the records `Bf`
off the readout forgotten, is the branch family after all `nE = (ℓ + m) + ℓ` bits.  The premises
are GE2021's runway theorem's (`rw_pure_selected_ge_recoverableJ`, coset floor `J0`), the layout
and the family. -/
theorem qpe_bound {dim : Nat} (T : Nat → Nat) {K p1 p2 xw wE R0 : Nat}
    {P G L cm N g gInv p q d wM nM nW tSize ℓ m A r₀ B J0 : Nat} (c : Ctx)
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
        Runway.tableRwN P N g gInv wE wM G L (ℓ + m) ((ℓ + m) + ℓ) k pass j a)
    (hℓ : 0 < ℓ) (hexp : (ℓ + m) + ℓ ≤ nM * wE) (hsum : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ m)
    (hbudget : 4 ^ (B + 1) * (2 * nM * (P * nW + J0 + 1)) ≤ 2 ^ cm)
    (ρ : DensityMat dim) (Bf : List Nat) (hBlt : ∀ w ∈ Bf, w < dim)
    (hBf : ∀ w ∈ Bf, w < R0 ∨ R0 + (ℓ + m + ℓ) ≤ w)
    (hfam : forgetRest dim Bf ρ = ∑ r ∈ Finset.range (2 ^ (ℓ + m + ℓ)),
      qpePhi dim K p1 p2 (P * L) xw wE R0 (ℓ + m + ℓ) (qpeRegs T P G L cm N wE wM nW tSize nM)
          (P * cm) (ℓ + m) (ℓ + m + ℓ) r *
        (qpePhi dim K p1 p2 (P * L) xw wE R0 (ℓ + m + ℓ)
          (qpeRegs T P G L cm N wE wM nW tSize nM) (P * cm) (ℓ + m) (ℓ + m + ℓ) r)ᴴ) :
    (1 - ehTail ℓ m A r₀ - 1 / 2 ^ B ≤
      ∑ w ∈ Finset.range (2 ^ (ℓ + m + ℓ)),
        if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit w) (ℓ + m))
            (bitWord (fun j ↦ Nat.testBit w ((ℓ + m) + j)) ℓ)
        then (bandReadsProb dim ((List.range (ℓ + m + ℓ)).map (fun j ↦ R0 + j)) w ρ).re
        else 0) ∧
      Matrix.trace ρ = 1 := by
  -- the virtual layout of the reference
  obtain ⟨xwV, hxwV⟩ : ∃ x, x = 2 * (P * L) := ⟨_, rfl⟩
  obtain ⟨ctrlV, hctrlV⟩ : ∃ x, x = xwV + (ℓ + m + ℓ) := ⟨_, rfl⟩
  obtain ⟨dimV, hdimV⟩ : ∃ x, x = ctrlV + 1 := ⟨_, rfl⟩
  have hJ := Runway.rw_pure_selected_ge_recoverableJ dimV P G L cm N g gInv p q d wE wM nM nW
    tSize 0 (P * L) xwV ctrlV ℓ m A r₀ B J0 T hL hP hG hGL hL2 hN1 hpp hqq hpq hNpq hodd hD hg
    hInv hcap hwrap hcover hT (by omega) (by omega) (by omega) (by omega) hℓ hexp hsum hguard
    hℓm hA hr0 hr hbudget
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
  refine ⟨le_of_le_of_eq hJ (Finset.sum_congr rfl (fun w hw ↦ ?_)), ?_⟩
  · rw [hread w (Finset.mem_range.mp hw)]
  -- the trace
  have htab : ∀ k < nM, ∀ pass < 2, ∀ j < nW, ∀ a < 2 ^ (wE + wM),
      T (((2 * k + pass) * nW + j) * tSize + a) =
        Runway.tableRwN P N g gInv wE wM G L (ℓ + m) ((ℓ + m) + ℓ) k pass j a := hT
  have hnorm := (Runway.rw_vector_errorJ T (nA := ℓ + m) (nE := ℓ + m + ℓ) (n := ℓ + m + ℓ)
    (J0 := J0) (dim := dimV) (nM := nM) (tSize := tSize) (wE := wE) (g := g) (gInv := gInv)
    (pb := 0) (wb := P * L) (xw := xwV) (ctrl := ctrlV) hL hP hG hGL hL2 hN1 hcap hwrap hInv
    hcover htab (by omega) (by omega) (by omega) (by omega) _
    (FormalRV.Audit.GidneyEkera2021.Runway.normSq_amp (P * cm) (ℓ + m + ℓ))).2.1
  have hU := FormalRV.Audit.SharedGadgets.HoareIQFTIsometry.giqftMat_isometry dimV 1 xwV
    (ℓ + m + ℓ) (ℓ + m) one_pos (by omega) (Nat.mod_one _) (by omega) (by omega) (by omega)
  have hvalid := FormalRV.QParamSpec.BasisRecordStateValidity.pure_validState dimV _
    (by rw [FormalRV.QParamSpec.BasisPureEventDistance.sum_normSq_isometry _ hU]; exact hnorm)
  rw [← FormalRV.QParamSpec.BasisForget.trace_forgetRest dim Bf hBlt ρ,
    ← FormalRV.QParamSpec.Hoare.sum_bandReadsProb_eq_trace (show R0 + (ℓ + m + ℓ) ≤ dim by omega)]
  rw [← hvalid.2, ← FormalRV.QParamSpec.Hoare.sum_bandReadsProb_eq_trace
    (show xwV + (ℓ + m + ℓ) ≤ dimV by omega)]
  refine Finset.sum_congr rfl (fun w hw ↦ ?_)
  rw [FormalRV.QParamSpec.Hoare.strideWires_one_eq, FormalRV.QParamSpec.Hoare.strideWires_one_eq,
    ← hread w (Finset.mem_range.mp hw), bandReadsProb_forgetRest_eq _ Bf hBlt hdis w ρ]

end Bound

#verify_clean virtual_iqft
#verify_clean qpe_records_read_ge
#verify_clean qpe_bound

end FormalRV.Audit.Shared.Semiclassical
