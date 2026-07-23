/-
  FormalRV.Audit.GidneyEkera2021.EHPackagedCapstone
  ════════════════════════════════════════════════════════════════════════════
  PACKAGING the from-|0…0⟩ EH success capstone: discharge the DERIVABLE side conditions.

  The faithful capstone `ehMul_from_zero_prepScratch_success_concrete` (EHMulConcreteCapstone.lean:106)
  carries a 10-field `EHMulConcreteSideConditions` bundle.  Here we reduce that bundle by proving the three
  register-fit fields `hfit0`, `hfitAll`, `hfitT` from the single budget field `hbudget` (pure arithmetic:
  `r < N`, `Nat` non-negativity, and `cm+rest ≤ eBaseDefaultVMul`).  This is PACKAGING, not new mathematics —
  the faithful capstone is reused as a black box.

  ⚠️ HONEST RESIDUAL (see the STEP-0 finding in the accompanying report):
  the remaining side conditions are NOT further dischargeable from `S : EHWeldSetting` alone:
  - `hwEmax`, `hwMmax`, `hcm` : positivity of the FREE schedule parameters (no canonical GE2021 window
    schedule `wEmax/wMmax/cm/rest` is defined in the repo — only the register-width convention `ℓ = m − 20`
    in `GE2021Params.lean`).
  - `hbudget` : `N·(2^cm + mulNumWin·wMmax) ≤ 2^(cm+rest)` — a genuine SCHEDULING assumption.  It needs an
    UPPER bound on `S.N` relative to the runway `cm+rest`; `EHWeldSetting` carries only `h_bits : N ≤ 2^bits`
    (a LOWER bound on `bits`), NOT an upper bound on `N`.  So `hbudget` cannot be discharged from `S` — it is
    an assumption by design.
  - `ht` : `eBaseDefaultVMul wEmax wMmax (cm+rest) = S.bits` — a consistency constraint tying the free
    `S.bits` to the schedule footprint.
  - `hgg`, `hyi` : the two modular inverses — instance data (hold by coprimality, but the inverses must be
    supplied).
  So the honest residual bundle is `{hwEmax, hwMmax, hcm, hbudget, ht, hgg, hyi}` + `EHNoWrap`, NOT
  "EHNoWrap + inverses" — the full reduction would require a canonical schedule + an N-upper-bound field that
  `EHWeldSetting` does not currently carry (that is genuine design work, not packaging).
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulConcreteCapstone
import FormalRV.Audit.GidneyEkera2021.Setting.EHNoWrapDischarge
namespace FormalRV.Audit.GidneyEkera2021.EHPackagedCapstone

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone
  (EHMulConcreteSideConditions ehMul_from_zero_prepScratch_success_concrete)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul cosetBandSwapVMul)
-- Statement-transcription opens (mirror EHMulConcreteCapstone so the conclusion type is written verbatim).
open FormalRV.Framework (uc_eval kron_vec)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows)
open FormalRV.SQIRPort (map_qubits)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (ehTwoBaseWindowedInPlaceReducedFoldAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone (ehTwoBaseAtMulInitGateWithScratch liftPermLowFix)

/-- **★ The register-fit fields are DERIVABLE from the budget field.**  Builds the full
    `EHMulConcreteSideConditions` bundle from the reduced set `{hwEmax, hwMmax, hcm, hgg, hyi, hbudget, ht}`,
    proving `hfit0 / hfitAll / hfitT` from `hbudget` alone:
    - `hfit0`  = `(2^cm−1)·N < 2^(cm+rest)` : since `N ≥ 1` and the `mulNumWin` term is `≥ 0`,
      `(2^cm−1)·N < N + (2^cm−1)·N ≤ hbudget-LHS ≤ 2^(cm+rest)`.
    - `hfitAll` = `∀ r : Fin N, r.val + (2^cm−1)·N < 2^(cm+rest)` : `r.val < N`, then as above.
    - `hfitT`   = `∀ r < N, r + (2^cm−1)·N < 2^(eBaseDefaultVMul …)` : as `hfitAll`, then
      `2^(cm+rest) ≤ 2^(eBaseDefaultVMul …)` because `cm+rest ≤ eBaseDefaultVMul`.
    No `decide`, no schedule, no new assumption — pure arithmetic on `hbudget` + `S.h_N`. -/
theorem ehMulConcreteSideConditions_of_reduced
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hcm : 0 < cm)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits) :
    EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv :=
  { hwEmax := hwEmax
    hwMmax := hwMmax
    hcm := hcm
    hgg := hgg
    hyi := hyi
    hbudget := hbudget
    hfit0 := by have := S.h_N; omega
    hfitAll := fun r => by have := r.isLt; have := S.h_N; omega
    hfitT := fun r hr => by
      have h2 : 2 ^ (cm + rest) ≤ 2 ^ (eBaseDefaultVMul wEmax wMmax (cm + rest)) :=
        Nat.pow_le_pow_right (by norm_num) (by unfold eBaseDefaultVMul; omega)
      omega
    ht := ht }

#verify_clean FormalRV.Audit.GidneyEkera2021.EHPackagedCapstone.ehMulConcreteSideConditions_of_reduced

/-- **★★ PACKAGED from-|0…0⟩ EH SUCCESS HEADLINE — the register-fit fields discharged.**  Same circuit, SAME
    `≥ 1/8 − 2·(nY+nX)·√(4·(2·mulNumWin/2^cm))` success bound as `ehMul_from_zero_prepScratch_success_concrete`,
    but with a REDUCED hypothesis set: the three `hfit0/hfitAll/hfitT` register-fit obligations are discharged
    internally (from `hbudget`, via `ehMulConcreteSideConditions_of_reduced`).  Residual hypotheses:
    `{hwEmax, hwMmax, hcm}` (positivity of the free schedule params), `hbudget` (the genuine scheduling budget —
    an assumption, since `EHWeldSetting` carries no upper bound on `S.N`), `ht` (footprint = `S.bits`), the two
    modular inverses `hgg/hyi`, and `EHNoWrap S`.  NOT "unconditional": it holds modulo `EHNoWrap` +
    coprimality-supplied inverses + the schedule-budget assumption.  Proof = apply the faithful capstone to the
    reduced-built bundle; the faithful capstone is untouched. -/
theorem ge2021_from_zero_success_packaged
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hcm : 0 < cm)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hnw : EHNoWrap S) :
    (1 / 8 : ℝ) - 2 * (↑(numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax))
        * Real.sqrt (4 * (1 * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S
            (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
          FormalRV.SQIRPort.prob_partial_meas
            (FormalRV.SQIRPort.basis_vector
              (2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))) x.val)
            (uc_eval (map_qubits (fun q => q)
                  (liftedTwoRegQFT
                    (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                    (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                    (eBaseDefaultVMul wEmax wMmax (cm + rest)))
                : FormalRV.Framework.BaseUCom
                    (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                        + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                      + eBaseDefaultVMul wEmax wMmax (cm + rest))
                      + 2 * (cm + rest)))
              * (uc_eval (map_qubits (fun q => q)
                    (flatControlBitReverse
                      (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                      (eBaseDefaultVMul wEmax wMmax (cm + rest)))
                  : FormalRV.Framework.BaseUCom
                      (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                          + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                        + eBaseDefaultVMul wEmax wMmax (cm + rest))
                        + 2 * (cm + rest)))
                  * colReindex
                      (congrArg (· + 2 * (cm + rest))
                        (adapterDim_eqVMul wEmax wMmax (cm + rest)
                          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)).symm)
                      (permState
                        (liftPermLowFix
                          (cosetBandSwapVMul wEmax wMmax (cm + rest)
                            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                          (2 * (cm + rest)))
                        (uc_eval (map_qubits (fun q => q)
                              (FormalRV.BQAlgo.Gate.toUCom
                                (expTopIdxVMul wEmax wMmax (cm + rest)
                                  (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                                    + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                                (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N
                                  (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                                  (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
                                  S.g ginv S.y_inv y_inv_inv)))
                          * (uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
                                (1 + 2 * (wEmax + wMmax) + (cm + rest))
                                (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                                (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
                                (by have := hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
                                (by
                                  have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
                                  have hmul : S.N ≤ 2 ^ cm * S.N :=
                                    Nat.le_mul_of_pos_left S.N (by omega)
                                  have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by
                                    rw [Nat.sub_one_mul]; omega
                                  omega)
                                (by unfold totalTC eBaseDefaultVMul; omega))
                              * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
                                    + (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                                      + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                                  + 2 * (cm + rest))))))) :=
  ehMul_from_zero_prepScratch_success_concrete S wEmax wMmax cm rest ginv y_inv_inv
    (ehMulConcreteSideConditions_of_reduced S wEmax wMmax cm rest ginv y_inv_inv
      hwEmax hwMmax hcm hgg hyi hbudget ht) hnw

#verify_clean FormalRV.Audit.GidneyEkera2021.EHPackagedCapstone.ge2021_from_zero_success_packaged

/-! ### §GE2021 PARAMETER REGIME — instantiating the schedule the paper already specifies.

⚠️ HONEST FRAMING.  This is NOT gap-filling: Gidney–Ekerå (arXiv:1905.09749) FULLY specify all four
windowed-arithmetic parameters (exponent window `c_exp`, multiplication window `c_mul`, runway separation
`c_sep`, coset/runway padding `c_pad`), give defaults and companion code (`estimate_costs.py`), and PROVE the
"arithmetic fits" guarantee.  What was missing lived only in OUR formalization, which had left the schedule as
free parameters.  This section completes that — faithful transcription of the paper's regime + a
formalization-completeness proof that our register-fit holds at it — NOT a discovery.

• WINDOW SIZES are ADJUSTABLE parameters, chosen by GE2021 via a brute-force grid search over `{4,5,6}` with
  `c_mul ≤ c_exp`, minimizing skewed spacetime volume (estimate_costs.py:51-63).  There is NO closed-form
  `c = f(n)` (only the asymptotic rule-of-thumb `c ≈ ½·lg n` used for the leading Toffoli term, main.tex:602).
  We take `wEmax = wMmax = 5` = the paper's ILLUSTRATIVE DEFAULT (main.tex:690), which the paper itself flags
  as "slightly suboptimal"; the 2048-bit headline instead uses `c_exp=5, c_mul=4`.  So `5,5` is cited as a
  representative grid value / the stated default — NOT a derived formula.  (The budget proof below is generic
  in the window widths; `5,5` only fixes the concrete instance.)

• Our formal `hbudget` (`N·(2^cm + mulNumWin·wMmax) ≤ 2^(cm+rest)`) is the COSET-REGISTER SIZING condition —
  that the register holds `j·N + k` (main.tex:541) — which GE2021 satisfies BY CONSTRUCTION (all table offsets
  are classically canonicalized into `[0,N)`, main.tex:667-670).  It is DISTINCT from the approximate-arithmetic
  deviation GE2021 bounds (`≤ n/(c_sep·2^c_pad)`, main.tex:741-758); that deviation is captured SEPARATELY in
  our success bound's `ε = 2·(nY+nX)·√(…)` term.  The two are faithfully split, so discharging `hbudget` from
  the schedule is transcription of the paper's register-sizing, not new mathematics. -/

/-- GE2021 exponentiation-window width.  `= 5` is the paper's illustrative default (main.tex:690); the window
    is an adjustable grid parameter (`{4,5,6}`), NOT a formula.  Cited as a representative grid value. -/
def ge2021_wEmax : ℕ := 5

/-- GE2021 multiplication-window width.  `= 5` is the paper's illustrative default (main.tex:690, flagged
    "slightly suboptimal"; the 2048-bit headline uses `c_mul = 4`).  An adjustable grid parameter, not a
    formula — cited as a representative grid value. -/
def ge2021_wMmax : ℕ := 5

/-- **A GE2021-scheduled weld setting at RSA size `n`, coset padding `cm`, runway `rest`.**
    Bundles the SCHEDULE-CHOICE data the from-|0…0⟩ capstone needs beyond `EHNoWrap` and the two modular
    inverses (all properties of the schedule chosen for `S`, not intrinsic to `S` — so no `EHWeldSetting` field
    is added; STEP-0 confirmed no core-struct change is required):
    - `hfootprint` — the target register `S.bits` equals the coset footprint (the `ht` relation; GE2021 sizes
      the register to the coset representation by construction);
    - `hNsize`/`hrunway` — the register-sizing relation: the modulus is `n`-bit (`S.N < 2^n`) and the runway
      covers it with one bit of slack (`n+1 ≤ rest`).  This is the paper's coset-register sizing (the register
      holds `j·N+k`, main.tex:541), which GE2021 satisfies by construction — NOT an artificial tightening;
    - `hwinfit` — the coset padding covers the lookup-addition windows (`mulNumWin ≤ 2^cm`);
    - `hcm` — coset-padding positivity.
    NB this bundles ONLY the register-SIZING condition; the approximate-arithmetic DEVIATION GE2021 bounds
    (main.tex:741-758) is a separate quantity, already carried by the success bound's `ε` term. -/
structure GE2021CanonicalInstance (S : EHWeldSetting) (n cm rest : ℕ) : Prop where
  hcm : 0 < cm
  hfootprint : eBaseDefaultVMul ge2021_wEmax ge2021_wMmax (cm + rest) = S.bits
  hwinfit : mulNumWin (cm + rest) ge2021_wMmax ≤ 2 ^ cm
  hNsize : S.N < 2 ^ n
  hrunway : n + 1 ≤ rest

/-- **★ The budget field is PROVEN from the canonical instance.**  `N·(2^cm + mulNumWin) ≤ 2·N·2^cm ≤
    2^rest·2^cm = 2^(cm+rest)`, using `mulNumWin ≤ 2^cm` (`hwinfit`) and `2·N ≤ 2^rest` (from `N < 2^n`,
    `n+1 ≤ rest`).  Pure arithmetic — no assumption of the budget. -/
theorem ge2021_budget_of_canonical (S : EHWeldSetting) (n cm rest : ℕ)
    (h : GE2021CanonicalInstance S n cm rest) :
    S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) ge2021_wMmax * S.N ≤ 2 ^ (cm + rest) := by
  have h2N : 2 * S.N ≤ 2 ^ rest := by
    have hlt : 2 * S.N < 2 ^ (n + 1) := by have := h.hNsize; rw [pow_succ]; omega
    have hle : 2 ^ (n + 1) ≤ 2 ^ rest := Nat.pow_le_pow_right (by norm_num) h.hrunway
    omega
  have hM : mulNumWin (cm + rest) ge2021_wMmax ≤ 2 ^ cm := h.hwinfit
  have hkey : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) ge2021_wMmax * S.N
            = (2 ^ cm + mulNumWin (cm + rest) ge2021_wMmax) * S.N := by
    have hba : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by positivity)
    rw [Nat.sub_one_mul, Nat.add_mul]; omega
  have hb1 : (2 ^ cm + mulNumWin (cm + rest) ge2021_wMmax) * S.N ≤ (2 ^ cm + 2 ^ cm) * S.N := by
    gcongr
  have hb2 : (2 ^ cm + 2 ^ cm) * S.N = 2 ^ cm * (2 * S.N) := by ring
  have hb3 : 2 ^ cm * (2 * S.N) ≤ 2 ^ cm * 2 ^ rest := by gcongr
  have hb4 : 2 ^ cm * 2 ^ rest = 2 ^ (cm + rest) := by rw [← pow_add]
  omega

#verify_clean FormalRV.Audit.GidneyEkera2021.EHPackagedCapstone.ge2021_budget_of_canonical

/-- **★★★ THE GE2021 FROM-|0…0⟩ SUCCESS HEADLINE AT THE PAPER'S PARAMETER REGIME.**  At the paper's default
    window widths `wEmax = wMmax = 5` (main.tex:690 — a representative grid value, NOT a derived formula; see
    the §GE2021 note above) and a coset padding `cm` + runway `rest` bundled in `GE2021CanonicalInstance`,
    running the LITERAL from-|0…0⟩ circuit observes a good control pair with probability
    `≥ 1/8 − 2·(nY+nX)·√(4·(2·mulNumWin/2^cm))` — SAME bound as `ehMul_from_zero_prepScratch_success_concrete`,
    character-for-character.
    RESIDUAL HYPOTHESES (honest): `GE2021CanonicalInstance S n cm rest` (the coset footprint match + the
    register-sizing relation `S.N < 2^n`, runway `n+1 ≤ rest`), the two modular inverses `hgg/hyi`, and
    `EHNoWrap S`.  NOT "unconditional": modulo `EHNoWrap` + coprimality-supplied inverses + the GE2021 schedule
    relation.  The MECHANICAL side conditions (positivity, the coset-register budget, the three register fits)
    are now PROVEN from the schedule — `hbudget` via `ge2021_budget_of_canonical`, positivity via `decide`.
    This COMPLETES the formalization at the parameter regime GE2021 already specifies (faithful transcription,
    not gap-filling); the faithful capstone is untouched. -/
theorem ge2021_from_zero_success_canonical
    (S : EHWeldSetting) (n cm rest ginv y_inv_inv : Nat)
    (hinst : GE2021CanonicalInstance S n cm rest)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hnw : EHNoWrap S) :
    (1 / 8 : ℝ) - 2 * (↑(numWindows S.ℓ ge2021_wEmax + numWindows (S.ℓ + S.m) ge2021_wEmax))
        * Real.sqrt (4 * (1 * (2 * (mulNumWin (cm + rest) ge2021_wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S
            (prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax) (numWindows (S.ℓ + S.m) ge2021_wEmax))
            (prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)),
          FormalRV.SQIRPort.prob_partial_meas
            (FormalRV.SQIRPort.basis_vector
              (2 ^ (prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax) (numWindows (S.ℓ + S.m) ge2021_wEmax)
                + prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax))) x.val)
            (uc_eval (map_qubits (fun q => q)
                  (liftedTwoRegQFT
                    (prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax) (numWindows (S.ℓ + S.m) ge2021_wEmax))
                    (prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax))
                    (eBaseDefaultVMul ge2021_wEmax ge2021_wMmax (cm + rest)))
                : FormalRV.Framework.BaseUCom
                    (((prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax) (numWindows (S.ℓ + S.m) ge2021_wEmax)
                        + prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax))
                      + eBaseDefaultVMul ge2021_wEmax ge2021_wMmax (cm + rest))
                      + 2 * (cm + rest)))
              * (uc_eval (map_qubits (fun q => q)
                    (flatControlBitReverse
                      (prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax) (numWindows (S.ℓ + S.m) ge2021_wEmax))
                      (prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax))
                      (eBaseDefaultVMul ge2021_wEmax ge2021_wMmax (cm + rest)))
                  : FormalRV.Framework.BaseUCom
                      (((prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax) (numWindows (S.ℓ + S.m) ge2021_wEmax)
                          + prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax))
                        + eBaseDefaultVMul ge2021_wEmax ge2021_wMmax (cm + rest))
                        + 2 * (cm + rest)))
                  * colReindex
                      (congrArg (· + 2 * (cm + rest))
                        (adapterDim_eqVMul ge2021_wEmax ge2021_wMmax (cm + rest)
                          (widthsOf S.ℓ ge2021_wEmax) (widthsOf (S.ℓ + S.m) ge2021_wEmax)
                          (numWindows (S.ℓ + S.m) ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)).symm)
                      (permState
                        (liftPermLowFix
                          (cosetBandSwapVMul ge2021_wEmax ge2021_wMmax (cm + rest)
                            (prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)
                              + prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax)
                                  (numWindows (S.ℓ + S.m) ge2021_wEmax)))
                          (2 * (cm + rest)))
                        (uc_eval (map_qubits (fun q => q)
                              (FormalRV.BQAlgo.Gate.toUCom
                                (expTopIdxVMul ge2021_wEmax ge2021_wMmax (cm + rest)
                                  (prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)
                                    + prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax)
                                        (numWindows (S.ℓ + S.m) ge2021_wEmax)))
                                (ehTwoBaseWindowedInPlaceReducedFoldAtMul ge2021_wEmax ge2021_wMmax (cm + rest)
                                  S.N (widthsOf S.ℓ ge2021_wEmax) (widthsOf (S.ℓ + S.m) ge2021_wEmax)
                                  (numWindows (S.ℓ + S.m) ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)
                                  S.g ginv S.y_inv y_inv_inv)))
                          * (uc_eval (ehTwoBaseAtMulInitGateWithScratch ge2021_wEmax ge2021_wMmax cm rest S.N
                                (1 + 2 * (ge2021_wEmax + ge2021_wMmax) + (cm + rest))
                                (widthsOf S.ℓ ge2021_wEmax) (widthsOf (S.ℓ + S.m) ge2021_wEmax)
                                (numWindows (S.ℓ + S.m) ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)
                                (by have := hinst.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
                                (by
                                  have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
                                  have hmul : S.N ≤ 2 ^ cm * S.N :=
                                    Nat.le_mul_of_pos_left S.N (by omega)
                                  have hb := ge2021_budget_of_canonical S n cm rest hinst
                                  have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by
                                    rw [Nat.sub_one_mul]; omega
                                  omega)
                                (by unfold totalTC eBaseDefaultVMul; omega))
                              * basis0 ((eBaseDefaultVMul ge2021_wEmax ge2021_wMmax (cm + rest)
                                    + (prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)
                                      + prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax)
                                          (numWindows (S.ℓ + S.m) ge2021_wEmax)))
                                  + 2 * (cm + rest))))))) :=
  ge2021_from_zero_success_packaged S ge2021_wEmax ge2021_wMmax cm rest ginv y_inv_inv
    (by decide) (by decide) hinst.hcm hgg hyi
    (ge2021_budget_of_canonical S n cm rest hinst) hinst.hfootprint hnw

#verify_clean FormalRV.Audit.GidneyEkera2021.EHPackagedCapstone.ge2021_from_zero_success_canonical

/-- **★★★ THE FULL STACK CARRYING THE LEGIBLE ORDER-BOUND ASSUMPTION.**  Identical to
    `ge2021_from_zero_success_canonical`, but with `EHNoWrap S` replaced by the LEGIBLE lower bound on `g`'s
    multiplicative order `2^(2·S.m − 19) ≤ S.r` under the GE2021 register convention `S.ℓ + 20 ≤ S.m` — via
    `EHNoWrapDischarge.ehNoWrap_of_order_lb_ge2021`.  So the whole from-|0…0⟩ success stack now carries an
    honest, concrete lower bound on the order (which holds comfortably for random RSA — `r ≈ 2^(n−1) ≫
    2^(2m−19) ≈ 2^(n−19)` — but is NOT proven here) in place of the opaque `EHNoWrap`.  Proof = feed the
    reduction into the canonical headline; both applied as black boxes, untouched. -/
theorem ge2021_from_zero_success_canonical_of_order_lb
    (S : EHWeldSetting) (n cm rest ginv y_inv_inv : Nat)
    (hinst : GE2021CanonicalInstance S n cm rest)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hℓm : S.ℓ + 20 ≤ S.m) (hr : 2 ^ (2 * S.m - 19) ≤ S.r) :
    (1 / 8 : ℝ) - 2 * (↑(numWindows S.ℓ ge2021_wEmax + numWindows (S.ℓ + S.m) ge2021_wEmax))
        * Real.sqrt (4 * (1 * (2 * (mulNumWin (cm + rest) ge2021_wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S
            (prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax) (numWindows (S.ℓ + S.m) ge2021_wEmax))
            (prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)),
          FormalRV.SQIRPort.prob_partial_meas
            (FormalRV.SQIRPort.basis_vector
              (2 ^ (prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax) (numWindows (S.ℓ + S.m) ge2021_wEmax)
                + prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax))) x.val)
            (uc_eval (map_qubits (fun q => q)
                  (liftedTwoRegQFT
                    (prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax) (numWindows (S.ℓ + S.m) ge2021_wEmax))
                    (prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax))
                    (eBaseDefaultVMul ge2021_wEmax ge2021_wMmax (cm + rest)))
                : FormalRV.Framework.BaseUCom
                    (((prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax) (numWindows (S.ℓ + S.m) ge2021_wEmax)
                        + prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax))
                      + eBaseDefaultVMul ge2021_wEmax ge2021_wMmax (cm + rest))
                      + 2 * (cm + rest)))
              * (uc_eval (map_qubits (fun q => q)
                    (flatControlBitReverse
                      (prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax) (numWindows (S.ℓ + S.m) ge2021_wEmax))
                      (prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax))
                      (eBaseDefaultVMul ge2021_wEmax ge2021_wMmax (cm + rest)))
                  : FormalRV.Framework.BaseUCom
                      (((prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax) (numWindows (S.ℓ + S.m) ge2021_wEmax)
                          + prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax))
                        + eBaseDefaultVMul ge2021_wEmax ge2021_wMmax (cm + rest))
                        + 2 * (cm + rest)))
                  * colReindex
                      (congrArg (· + 2 * (cm + rest))
                        (adapterDim_eqVMul ge2021_wEmax ge2021_wMmax (cm + rest)
                          (widthsOf S.ℓ ge2021_wEmax) (widthsOf (S.ℓ + S.m) ge2021_wEmax)
                          (numWindows (S.ℓ + S.m) ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)).symm)
                      (permState
                        (liftPermLowFix
                          (cosetBandSwapVMul ge2021_wEmax ge2021_wMmax (cm + rest)
                            (prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)
                              + prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax)
                                  (numWindows (S.ℓ + S.m) ge2021_wEmax)))
                          (2 * (cm + rest)))
                        (uc_eval (map_qubits (fun q => q)
                              (FormalRV.BQAlgo.Gate.toUCom
                                (expTopIdxVMul ge2021_wEmax ge2021_wMmax (cm + rest)
                                  (prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)
                                    + prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax)
                                        (numWindows (S.ℓ + S.m) ge2021_wEmax)))
                                (ehTwoBaseWindowedInPlaceReducedFoldAtMul ge2021_wEmax ge2021_wMmax (cm + rest)
                                  S.N (widthsOf S.ℓ ge2021_wEmax) (widthsOf (S.ℓ + S.m) ge2021_wEmax)
                                  (numWindows (S.ℓ + S.m) ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)
                                  S.g ginv S.y_inv y_inv_inv)))
                          * (uc_eval (ehTwoBaseAtMulInitGateWithScratch ge2021_wEmax ge2021_wMmax cm rest S.N
                                (1 + 2 * (ge2021_wEmax + ge2021_wMmax) + (cm + rest))
                                (widthsOf S.ℓ ge2021_wEmax) (widthsOf (S.ℓ + S.m) ge2021_wEmax)
                                (numWindows (S.ℓ + S.m) ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)
                                (by have := hinst.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
                                (by
                                  have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
                                  have hmul : S.N ≤ 2 ^ cm * S.N :=
                                    Nat.le_mul_of_pos_left S.N (by omega)
                                  have hb := ge2021_budget_of_canonical S n cm rest hinst
                                  have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by
                                    rw [Nat.sub_one_mul]; omega
                                  omega)
                                (by unfold totalTC eBaseDefaultVMul; omega))
                              * basis0 ((eBaseDefaultVMul ge2021_wEmax ge2021_wMmax (cm + rest)
                                    + (prefixW (widthsOf S.ℓ ge2021_wEmax) (numWindows S.ℓ ge2021_wEmax)
                                      + prefixW (widthsOf (S.ℓ + S.m) ge2021_wEmax)
                                          (numWindows (S.ℓ + S.m) ge2021_wEmax)))
                                  + 2 * (cm + rest))))))) :=
  ge2021_from_zero_success_canonical S n cm rest ginv y_inv_inv hinst hgg hyi
    (EHNoWrapDischarge.ehNoWrap_of_order_lb_ge2021 S hℓm hr)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHPackagedCapstone.ge2021_from_zero_success_canonical_of_order_lb

/-! ### §CONCRETE SANITY at the paper window `wMmax = 5`.

The existing N=143 `weldWitnessRSA` uses the DEGENERATE `wMmax = 1` (a toy), so it is not a canonical instance.
Here we verify each `GE2021CanonicalInstance` condition AND the discharged budget by kernel `decide` at the
paper window `wEmax = wMmax = 5`, for a small instance `cm = 5, rest = 9, N = 143` (a 7-bit modulus, `n = 8`).
This checks the budget geometry `ge2021_budget_of_canonical` relies on is non-vacuous; a FULL `EHWeldSetting`
canonical instance would need a fresh `wMmax = 5` order-`r` witness (out of scope for a sanity check). -/

/-- footprint at the paper window `wMmax = 5` (so a canonical `S` would carry `S.bits = 64`). -/
example : eBaseDefaultVMul ge2021_wEmax ge2021_wMmax (5 + 9) = 64 := by decide
/-- `hwinfit`: the lookup-add windows fit the coset copies. -/
example : mulNumWin (5 + 9) ge2021_wMmax ≤ 2 ^ 5 := by decide
/-- `hNsize`: N=143 is an 8-bit modulus; `hrunway`: runway 9 ≥ n+1. -/
example : (143 : ℕ) < 2 ^ 8 ∧ 8 + 1 ≤ 9 := by decide
/-- the discharged budget holds concretely (the inequality `ge2021_budget_of_canonical` proves). -/
example : (143 : ℕ) + (2 ^ 5 - 1) * 143 + mulNumWin (5 + 9) ge2021_wMmax * 143 ≤ 2 ^ (5 + 9) := by decide

end FormalRV.Audit.GidneyEkera2021.EHPackagedCapstone
