/-
  FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical
  ════════════════════════════════════════════════════════════════════════════
  PAPER-FAITHFULNESS: the GE2021 exponent-register QFT is SEMI-CLASSICAL (measure-and-feed-forward,
  Griffiths–Niu; main.tex ~L533), NOT a coherent multi-control QFT.  The closed measured-unary success
  proof (`EHMeasuredUnaryMultiRun.ehMul_measuredUnary_from_zero_factors_end_to_end_FULL`) runs the
  COHERENT `liftedTwoRegQFT` inside `U_post`.  This file transports that success onto the SEMI-CLASSICAL
  QFT pipeline, WITHOUT re-proving the semi-classical ≡ coherent Born-marginal equivalence — that is the
  PROVEN theorem `SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_lifted_holds`.

  THE REUSE (do NOT re-derive):
    • `scTwoRegIQFT a b T` — the MEASURE-AND-FEED-FORWARD two-register semi-classical IQFT (the paper QFT).
    • `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds a b T` : for ANY pure ψ and control outcome s,
      the fibre-summed diagonal (control Born marginal) of `scTwoRegIQFT a b T` at s
        = `prob_partial_meas (basis s) (uc_eval (liftedTwoRegQFT a b T) · ψ)`.
      i.e. the SEMI-CLASSICAL and COHERENT QFT stages give the SAME control Born marginal.

  THE RECONCILIATION (KEY OBSERVATION already worked out in the SC file's Round-4 doc):
    `phiTwin = uc_eval (map_qubits id (liftedTwoRegQFT A' B' t')) · preQFTVec`, i.e. the coherent QFT
    lifted over the `scratch` target register acting on the PRE-QFT vector `preQFTVec` (swap ; colReindex ;
    bitReverse ; oracle ; init on |0…0⟩).  Because `map_qubits id (liftedTwoRegQFT A' B' t') =
    liftedTwoRegQFT A' B' (t'+scratch)` (up to the associativity `QState.cast`), applying the Born marginal
    at `a := A'`, `b := B'`, `T := t'+scratch`, `ψ := preQFTVec` gives EXACTLY:
        `partialMeasDensity (2^(A'+B')) s (c_eval (scTwoRegIQFT A' B' T) (pureDensity castV))`
          = `prob_partial_meas (basis s) phiTwin`  (= `P_meas s`).

  So the SEMI-CLASSICAL pipeline's density Born marginal EQUALS the coherent measured pipeline's — the
  paper-faithful QFT swap adds NO assumption (the equivalence is proven UNCONDITIONALLY) and the whole
  factoring end-to-end transports.

  RESTS ON: `EHNoWrap` (sole analytic gap) + the SAME mechanical/regime/RSA side-conditions the coherent
  measured object carries.  NO new assumption from the QFT swap.  NO `sorry`/`native_decide`/new axiom.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnaryMultiRun
import FormalRV.Audit.GidneyEkera2021.PartialMeasFibreSum
import FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Framework (uc_eval kron_vec BaseUCom)
open FormalRV.SQIRPort (prob_partial_meas basis_vector map_qubits partial_meas_index
  prob_partial_meas_basis_vector QState)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Shor.MeasuredQPE (pureDensity partialMeasDensity partialMeasDensity_outer)
open FormalRV.Audit.GidneyEkera2021.PartialMeasFibreSum (partialMeasDensity_eq_fibre_sum)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT twoRegQFT)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared
  (colReindex colReindex_eq_cast uc_eval_dimcast_mul)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW concatWidths widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
  (eBaseDefaultVMul expTopIdxVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
  (foldIdealStateAtMul ehTwoBaseWindowedInPlaceReducedFoldAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (ehTwoBaseAtMulInitState)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
  (ehTwoBaseAtMulInitGateWithScratch liftPermLowFix)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity
  (U_post fullDim_eq_Bdim phiTwin wSched gSched cSched prob_partial_meas_colReindex)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline
  (measuredUnaryPipeline measuredUnaryPipeline_channel)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryMultiRun (P_meas)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys (P_phys)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone (pairIdx)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  (scTwoRegIQFT coherentTwoRegU coherentTwoRegU_eq_lifted scTwoRegIQFT_join_coherentU
   semiClassicalTwoRegIQFT_bornMarginal_lifted_holds SemiClassicalTwoRegIQFTBornMarginal_lifted
   map_qubits_comp_local)
open FormalRV.QFT.SemiClassical.DenIIIBornBridge (prob_partial_meas_eq_embed_density_diagonal)
open Matrix

noncomputable section

/-! ### §1 — `partialMeasDensity` as the fibre-summed diagonal (the Born-theorem LHS shape). -/

/-! ⚠★★★★★ **`partialMeasDensity_eq_fibre_sum` LIVED HERE AND WAS RELOCATED (2026-08-12)** to
`Audit/GidneyEkera2021/PartialMeasFibreSum`, which is imported and `open`ed above — so there is
exactly ONE copy and §2 below still uses the name unqualified.

Why it moved: the lemma is GENERIC (`{fd} (m s : Nat) (hdvd : m ∣ fd) (hs : s < m) (ρ : Matrix …)`)
and no measured-unary object occurs in it, yet defining it here made it the SOLE import edge by which
the frozen-channel seam column reached this end-to-end pipeline —

    Seam.FrozenChannelSeam → Seam.RouteBCapstone → RecycledHperReduction
      → (this module) → … → EHMeasuredUnaryOracleChannel

eight edges carried by a fact about a matrix diagonal.  `RecycledHperReduction` and
`Seam/ReadComposition` each opened exactly this one name from here.  After the move, all three of
`FrozenChannelSeam` / `RouteBCapstone` have measured import closures that do
NOT contain `EHMeasuredUnaryOracleChannel`, `EHMeasuredUnaryPipeline` or this module. -/

/-! ### §2 — the QFT-lift associativity bridge.

`phiTwin`'s leftmost factor is `uc_eval (map_qubits id (liftedTwoRegQFT A' B' t'))` at the pipeline dim
`((A'+B')+t')+scratch`.  We connect it to `liftedTwoRegQFT A' B' (t'+scratch)` (the object the Born
theorem's coherent RHS uses, at the associativity-normalized dim `(A'+B')+(t'+scratch)`) via the plain
`Nat.add_assoc` `▸`-transport.  `map_qubits id (liftedTwoRegQFT A' B' t') = map_qubits id (map_qubits id
(twoRegQFT A' B')) = map_qubits id (twoRegQFT A' B') = liftedTwoRegQFT A' B' (t'+scratch)` as `UCom`
TERMS (the dim index of `map_qubits`/`liftedTwoRegQFT` is phantom), so the only content is the dim cast. -/

/-- **`uc_eval` of the scratch-lifted coherent QFT `map_qubits id (liftedTwoRegQFT a b t)` collapses to
    `uc_eval (map_qubits id (twoRegQFT a b))`.**  `liftedTwoRegQFT a b t = map_qubits id (twoRegQFT a b)`
    so the outer lift is a double `map_qubits id`, collapsed by `map_qubits_comp_local`.  Stated on
    `uc_eval` (same dim on both sides) so it is a plain matrix equality — the inner data `twoRegQFT a b`
    is independent of `t`. -/
theorem uc_eval_map_qubits_id_lifted (a b t s : Nat) :
    (uc_eval (map_qubits (fun q => q) (liftedTwoRegQFT a b t) : BaseUCom (((a + b) + t) + s)) : Square _)
      = uc_eval (map_qubits (fun q => q) (twoRegQFT a b) : BaseUCom (((a + b) + t) + s)) := by
  show (uc_eval (map_qubits (fun q => q)
        (map_qubits (fun q => q) (twoRegQFT a b)) : BaseUCom (((a + b) + t) + s)) : Square _) = _
  rw [map_qubits_comp_local (fun q => q) (fun q => q) (twoRegQFT a b)]

/-- **★ THE QFT-LIFT ASSOCIATIVITY BRIDGE.**  For `hassoc : ((a+b)+t)+s = (a+b)+(t+s)`, acting with the
    scratch-lifted coherent QFT `map_qubits id (liftedTwoRegQFT a b t)` (the `phiTwin` factor) on `X`
    equals: reindex `X` to the normalized dim, act with `liftedTwoRegQFT a b (t+s)` (the Born theorem's
    coherent RHS object), reindex back.  `uc_eval_dimcast_mul` on the `▸`-transport of
    `liftedTwoRegQFT a b (t+s)` (whose inner data `twoRegQFT a b` is `t,s`-independent, so its transport
    and the actual `phiTwin` factor share `uc_eval` via `uc_eval_map_qubits_id_lifted`). -/
theorem uc_eval_lifted_qft_scratch (a b t s : Nat)
    (hassoc : ((a + b) + t) + s = (a + b) + (t + s))
    (X : Matrix (Fin (2 ^ (((a + b) + t) + s))) (Fin 1) ℂ) :
    uc_eval (map_qubits (fun q => q) (liftedTwoRegQFT a b t) : BaseUCom (((a + b) + t) + s)) * X
      = colReindex hassoc.symm
          (uc_eval (liftedTwoRegQFT a b (t + s)) * colReindex hassoc X) := by
  have hcast := uc_eval_dimcast_mul hassoc.symm (liftedTwoRegQFT a b (t + s)) X
  rw [uc_eval_map_qubits_id_lifted a b t s]
  -- rewrite hcast's transported-term LHS to `uc_eval (map_qubits id twoRegQFT)`
  rw [show (uc_eval (hassoc.symm ▸ (liftedTwoRegQFT a b (t + s))) : Square _)
        = uc_eval (map_qubits (fun q => q) (twoRegQFT a b) : BaseUCom (((a + b) + t) + s))
      from by
        show (uc_eval (hassoc.symm ▸ (map_qubits (fun q => q) (twoRegQFT a b) : BaseUCom ((a+b)+(t+s))))
              : Square _) = _
        generalize hD : ((a + b) + t) + s = D at hassoc X ⊢
        cases hassoc.symm
        rfl] at hcast
  exact hcast

/-! ### §3 — the LITERAL `scTwoRegIQFT` fibre-summed Born marginal (as `partialMeasDensity`).

The literal-object restatement of the PROVEN Born marginal: rather than unpack the existential witness of
`semiClassicalTwoRegIQFT_bornMarginal_lifted_holds`, we reuse the PUBLIC entrywise diagonal weld
`scTwoRegIQFT_join_coherentU` (semi-classical `scTwoRegIQFT` diagonal = coherent `coherentTwoRegU` diagonal,
ENTRYWISE) + `coherentTwoRegU_eq_lifted` (identify the coherent object with the repo `liftedTwoRegQFT`) +
`prob_partial_meas_eq_embed_density_diagonal` (the coherent fibre-sum IS `prob_partial_meas`).  This gives
the fibre-summed diagonal of the LITERAL paper semi-classical circuit `scTwoRegIQFT` as `partialMeasDensity`. -/

/-- **★★ THE LITERAL SEMI-CLASSICAL BORN MARGINAL (as `partialMeasDensity`).**  For any pure ψ, the density
    partial-measurement Born probability of the LITERAL paper semi-classical circuit `scTwoRegIQFT a b t`'s
    output on `pureDensity ψ`, at control outcome `s`, EQUALS `prob_partial_meas (basis s)
    (uc_eval (liftedTwoRegQFT a b t) · ψ)` — the coherent QFT's control marginal.  Routes ENTIRELY through
    the PROVEN `scTwoRegIQFT_join_coherentU` + `coherentTwoRegU_eq_lifted` +
    `prob_partial_meas_eq_embed_density_diagonal` — NO fiat, NO re-derivation of the equivalence. -/
theorem scTwoRegIQFT_partialMeasDensity_eq (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) (s : Nat)
    (hs : s < 2 ^ (a + b)) (hdvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t)) :
    partialMeasDensity (2 ^ (a + b)) s (BaseCom.c_eval (scTwoRegIQFT a b t) (pureDensity ψ))
      = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (a + b)) s)
          (uc_eval (liftedTwoRegQFT a b t) * ψ) := by
  rw [partialMeasDensity_eq_fibre_sum (2 ^ (a + b)) s hdvd hs]
  -- entrywise: replace the semi-classical diagonal with the coherent `embedU coherentTwoRegU` diagonal.
  rw [show (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
          ((BaseCom.c_eval (scTwoRegIQFT a b t) (pureDensity ψ))
              (partial_meas_index hdvd ⟨s, hs⟩ y) (partial_meas_index hdvd ⟨s, hs⟩ y)).re)
        = ∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
          ((BaseCom.c_eval (Com.embedU (coherentTwoRegU a b t)) (pureDensity ψ))
              (partial_meas_index hdvd ⟨s, hs⟩ y) (partial_meas_index hdvd ⟨s, hs⟩ y)).re
      from Finset.sum_congr rfl (fun y _ => by
        rw [scTwoRegIQFT_join_coherentU a b t ha hb (pureDensity ψ)
          (partial_meas_index hdvd ⟨s, hs⟩ y)])]
  -- the coherent fibre-sum IS `prob_partial_meas` of the coherent run; identify with `liftedTwoRegQFT`.
  show (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
          ((BaseCom.c_eval (Com.embedU (coherentTwoRegU a b t)) (ψ * ψ.conjTranspose))
              (partial_meas_index hdvd ⟨s, hs⟩ y) (partial_meas_index hdvd ⟨s, hs⟩ y)).re) = _
  rw [(prob_partial_meas_eq_embed_density_diagonal (coherentTwoRegU a b t) ψ s hs hdvd).symm,
      coherentTwoRegU_eq_lifted a b t ha hb]

/-! ### §4 — the PRE-QFT vector and the `phiTwin` factorization.

`phiTwin` is LITERALLY `uc_eval (map_qubits id (liftedTwoRegQFT A' B' t')) · V` where `V` (the PRE-QFT
vector) is the bit-reversal ; colReindex ; cosetBandSwap ; oracle ; init stack on `basis0`.  We name `V`
as `phiPreQFT` (verbatim `phiTwin`'s second factor), so the factorization is `rfl`. -/

/-- The PRE-QFT vector `V` — `phiTwin`'s post-oracle-pre-QFT state (bitReverse ; colReindex ;
    cosetBandSwap ; twin oracle ; init on `basis0`).  Written verbatim as `phiTwin`'s SECOND factor so
    `phiTwin = uc_eval (map_qubits id liftedTwoRegQFT) · phiPreQFT` is `rfl`. -/
def phiPreQFT (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    Matrix (Fin (2 ^ (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
        + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
        + eBaseDefaultVMul wEmax wMmax (cm + rest)) + 2 * (cm + rest)))) (Fin 1) ℂ :=
  uc_eval (map_qubits (fun q => q)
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
                  (FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev
                    wEmax wMmax (cm + rest) S.N
                    (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                    (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
                    S.g ginv S.y_inv y_inv_inv)))
            * (uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
                  (1 + 2 * (wEmax + wMmax) + (cm + rest))
                  (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                  (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
                  (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
                  (by
                    have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
                    have hmul : S.N ≤ 2 ^ cm * S.N :=
                      Nat.le_mul_of_pos_left S.N (by have := params.hcm; omega)
                    have hb := params.hbudget
                    have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by
                      rw [Nat.sub_one_mul]; omega
                    omega)
                  (by unfold totalTC eBaseDefaultVMul; omega))
                * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
                      + (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                    + 2 * (cm + rest)))))

/-- **`phiTwin = uc_eval (map_qubits id (liftedTwoRegQFT A' B' t')) · phiPreQFT`** — `phiPreQFT` is
    verbatim `phiTwin`'s second factor, so this is `rfl`. -/
theorem phiTwin_factor (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    phiTwin S wEmax wMmax cm rest ginv y_inv_inv params
      = uc_eval (map_qubits (fun q => q)
            (liftedTwoRegQFT
              (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
              (eBaseDefaultVMul wEmax wMmax (cm + rest)))
          : FormalRV.Framework.BaseUCom
              (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                  + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                + eBaseDefaultVMul wEmax wMmax (cm + rest)) + 2 * (cm + rest)))
        * phiPreQFT S wEmax wMmax cm rest ginv y_inv_inv params := rfl

/-! ### §5 — THE MARGINAL WELD: `prob_partial_meas (basis s) phiTwin` = the SC circuit's Born marginal.

The coherent measured pipeline's per-control marginal `prob_partial_meas (basis s) phiTwin` EQUALS the
LITERAL paper semi-classical `scTwoRegIQFT`'s density Born marginal on the SAME PRE-QFT state (cast to the
associativity-normalized dim).  Chain: `phiTwin_factor` (phiTwin = coherent-QFT · phiPreQFT) →
`uc_eval_lifted_qft_scratch` (QFT-lift = normalized QFT up to colReindex) → `prob_partial_meas_colReindex`
(marginal cast-invariant) → `scTwoRegIQFT_partialMeasDensity_eq` (the PROVEN literal SC Born marginal). -/

/-- The register widths of the QFT stage (abbreviations). -/
abbrev regA (S : EHWeldSetting) (wEmax : Nat) : Nat :=
  prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
abbrev regB (S : EHWeldSetting) (wEmax : Nat) : Nat :=
  prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)

/-- **★★ D2 (marginal weld, un-indexed core).**  For the QFT register widths `a := regA`, `b := regB`,
    `t := eBaseDefaultVMul`, scratch `= 2·(cm+rest)`, and any control outcome `s < 2^(a+b)`, the coherent
    measured pipeline's per-control marginal `prob_partial_meas (basis s) phiTwin` EQUALS the LITERAL paper
    semi-classical `scTwoRegIQFT a b (t+scratch)`'s density Born marginal on the PRE-QFT state cast to the
    normalized dim.  Routes through the PROVEN `scTwoRegIQFT_partialMeasDensity_eq` — NO fiat. -/
theorem phiTwin_marginal_eq_SC
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax) (s : Nat)
    (hs : s < 2 ^ (regA S wEmax + regB S wEmax))
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))) :
    prob_partial_meas
        (FormalRV.SQIRPort.basis_vector (2 ^ (regA S wEmax + regB S wEmax)) s)
        (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params)
      = partialMeasDensity (2 ^ (regA S wEmax + regB S wEmax)) s
          (BaseCom.c_eval
            (scTwoRegIQFT (regA S wEmax) (regB S wEmax)
              (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)))
            (pureDensity (colReindex hassoc (phiPreQFT S wEmax wMmax cm rest ginv y_inv_inv params)))) := by
  have ha : 0 < regA S wEmax := by
    have := prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax; unfold regA; rw [this]; have := S.h_ℓ; omega
  have hb : 0 < regB S wEmax := by
    have := prefixW_widthsOf S.ℓ wEmax hwEmax; unfold regB; rw [this]; exact S.h_ℓ
  have hdvd : (2 : ℕ) ^ (regA S wEmax + regB S wEmax)
      ∣ 2 ^ ((regA S wEmax + regB S wEmax)
          + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))) :=
    pow_dvd_pow 2 (by omega)
  -- RHS = `prob_partial_meas (basis s) (uc_eval liftedTwoRegQFT · cast phiPreQFT)` (literal SC marginal)
  rw [scTwoRegIQFT_partialMeasDensity_eq (regA S wEmax) (regB S wEmax)
        (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) ha hb
        (colReindex hassoc (phiPreQFT S wEmax wMmax cm rest ginv y_inv_inv params)) s hs hdvd]
  -- LHS: factor phiTwin, apply the QFT-lift bridge, then cast-invariance of the marginal.
  rw [phiTwin_factor,
      uc_eval_lifted_qft_scratch (regA S wEmax) (regB S wEmax)
        (eBaseDefaultVMul wEmax wMmax (cm + rest)) (2 * (cm + rest)) hassoc
        (phiPreQFT S wEmax wMmax cm rest ginv y_inv_inv params),
      prob_partial_meas_colReindex]

/-! ### §6 — `P_meas` as a `prob_partial_meas` of `phiTwin`, and `P_meas_SC`.

`P_meas` (for good `x`) routes through `measuredUnaryPipeline_channel` + `partialMeasDensity_outer` +
`prob_partial_meas_colReindex` to `prob_partial_meas (basis (pairIdx x)) phiTwin` — the SAME reduction the
coherent-side of `P_meas_eq_P_phys` uses.  We then define `P_meas_SC` (the SEMI-CLASSICAL pipeline's OWN
Born marginal) and prove `P_meas_SC = P_meas` via `phiTwin_marginal_eq_SC`. -/

/-- **`P_meas` (good `x`) = `prob_partial_meas (basis (pairIdx x)) phiTwin`.**  The channel reduction +
    pure-density Born + colReindex-invariance — the coherent-side reduction of `P_meas_eq_P_phys`. -/
theorem P_meas_eq_prob_phiTwin
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ)
    (x : Fin (2 ^ (S.ℓ + S.m))) (hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d) :
    P_meas S wEmax wMmax cm rest ginv y_inv_inv params
        (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB x
      = prob_partial_meas
          (FormalRV.SQIRPort.basis_vector
            (2 ^ (regA S wEmax + regB S wEmax))
            (pairIdx S (widthsOf (S.ℓ + S.m) wEmax) (widthsOf S.ℓ wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB (x : ℕ) hx).val)
          (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params) := by
  unfold P_meas
  rw [dif_pos hx]
  have hdvd : (2 : ℕ) ^ (regA S wEmax + regB S wEmax)
      ∣ 2 ^ (expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
          + 2 * (cm + rest)) := by
    apply pow_dvd_pow; unfold regA regB expTopIdxVMul; omega
  have hlt := (pairIdx S (widthsOf (S.ℓ + S.m) wEmax) (widthsOf S.ℓ wEmax)
    (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB (x : ℕ) hx).isLt
  rw [measuredUnaryPipeline_channel, partialMeasDensity_outer _ _ hdvd hlt,
      prob_partial_meas_colReindex]

/-- **★★ D2 — the SEMI-CLASSICAL pipeline's OWN density Born marginal** (`P_meas_SC`).  For each register
    outcome `x`, the paper `scTwoRegIQFT`'s control marginal on the PRE-QFT state.  The paper-faithful
    (measure-and-feed-forward) analogue of `P_meas`. -/
noncomputable def P_meas_SC (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax)
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)))
    (hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ)
    (x : Fin (2 ^ (S.ℓ + S.m))) : ℝ :=
  if hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d then
    partialMeasDensity (2 ^ (regA S wEmax + regB S wEmax))
      (pairIdx S (widthsOf (S.ℓ + S.m) wEmax) (widthsOf S.ℓ wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB (x : ℕ) hx).val
      (BaseCom.c_eval
        (scTwoRegIQFT (regA S wEmax) (regB S wEmax)
          (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)))
        (pureDensity (colReindex hassoc (phiPreQFT S wEmax wMmax cm rest ginv y_inv_inv params))))
  else 0

/-- **★★★ D2 — THE MARGINAL WELD.**  The SEMI-CLASSICAL pipeline's OWN density Born marginal `P_meas_SC`
    (`scTwoRegIQFT` on the pre-QFT state) EQUALS the coherent measured object's `P_meas`, per control
    outcome.  Via `P_meas_eq_prob_phiTwin` + `phiTwin_marginal_eq_SC` — the paper-faithful QFT swap adds
    NO assumption (`scTwoRegIQFT`≡`liftedTwoRegQFT` Born marginal is PROVEN unconditionally) and changes
    NO control-register statistic. -/
theorem P_meas_SC_eq_P_meas
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax)
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)))
    (hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ) :
    P_meas_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB
      = P_meas S wEmax wMmax cm rest ginv y_inv_inv params
          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB := by
  funext x
  unfold P_meas_SC
  by_cases hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d
  · rw [dif_pos hx, P_meas_eq_prob_phiTwin S wEmax wMmax cm rest ginv y_inv_inv params hA hB x hx]
    exact (phiTwin_marginal_eq_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax
      (pairIdx S (widthsOf (S.ℓ + S.m) wEmax) (widthsOf S.ℓ wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB (x : ℕ) hx).val
      (pairIdx S (widthsOf (S.ℓ + S.m) wEmax) (widthsOf S.ℓ wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB (x : ℕ) hx).isLt hassoc).symm
  · rw [dif_neg hx]
    unfold P_meas; rw [dif_neg hx]

/-! ### §7 — D3: THE FULL FACTORING END-TO-END ON THE SEMI-CLASSICAL PIPELINE. -/

open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)
open FormalRV.Shor.EkeraHastad.EHExpectedShots (expectedShotsFull)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryMultiRun
  (ehMul_measuredUnary_from_zero_factors_end_to_end_FULL)

/-- **★★★ D3 — THE FULL MEASURED-UNARY-SEMI-CLASSICAL FROM-|0…0⟩ FACTORING END-TO-END.**

    The IDENTICAL 5-conjunct capstone as the coherent
    `ehMul_measuredUnary_from_zero_factors_end_to_end_FULL`, but with the per-run probability the
    PAPER-FAITHFUL SEMI-CLASSICAL object's OWN Born marginal `P := P_meas_SC` (the measure-and-feed-forward
    `scTwoRegIQFT` control marginal on the pre-QFT state), NOT the coherent multi-control `liftedTwoRegQFT`.

      (i)  the `s`-run separating QUANTUM success mass `≥ (1/2)(1/8)^s − s·dev` — on the SEMI-CLASSICAL object;
      (ii) that mass STRICTLY POSITIVE;
      (iii) the EXPECTED-SHOTS LAW (verbatim);
      (iv) the REAL EH lattice recovery `= S.d` on every separating good tuple + the RSA factor extraction.

    Proven by REWRITING `P_meas_SC → P_meas` (D2 `P_meas_SC_eq_P_meas`, which routes through the PROVEN
    `scTwoRegIQFT ≡ liftedTwoRegQFT` Born marginal — NO fiat, NO new assumption) into the coherent FULL
    theorem.  `hassoc` is `Nat.add_assoc` (unconditional).  RESTS ON `EHNoWrap` + the SAME
    mechanical/regime/RSA side-conditions — the QFT swap adds NOTHING. -/
theorem ehMul_measuredUnarySC_from_zero_factors_end_to_end_FULL
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat)
    (w numWin ginv y_inv_inv s : Nat) (P_deviant : ℝ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hnw0 : 0 < mulNumWin (cm + rest) wMmax) (hnX : 0 < numWindows (S.ℓ + S.m) wEmax)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
        concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (hle : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
      ≤ expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hcmpos : 0 < cm) (hN : 0 < S.N) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))),
        Complex.normSq (cFlatV (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) (ehInput S.ℓ S.m) e)) ≤ 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)),
          ∑ yy ∈ Finset.range (2 ^ prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
            Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s)
              / ((s : ℝ) * (4 * (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1))
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))) :
    let P := P_meas_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB
    let dev := 4 * ((↑(numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax)) * Real.sqrt (4 *
          ((∑ xx ∈ Finset.range (2 ^ prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)),
            ∑ yy ∈ Finset.range (2 ^ prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
              Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm))))
    ((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (expectedShotsFull s (1 - P_deviant) (99 / 100)
          = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1) := by
  intro P dev
  -- rewrite the SEMI-CLASSICAL probability to the coherent one (D2), then invoke the coherent FULL theorem.
  have hPeq : P = P_meas S wEmax wMmax cm rest ginv y_inv_inv params
      (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB :=
    P_meas_SC_eq_P_meas S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB
  rw [show P = _ from hPeq]
  exact ehMul_measuredUnary_from_zero_factors_end_to_end_FULL S wEmax wMmax cm rest restDim
    (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
    (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) w numWin ginv y_inv_inv s P_deviant params
    hwEmax hwMmax hwEM hb1 hnw0 hnX hgg hyi hwC hbudget hle hfit0 hfitAll hfitT
    rfl rfl rfl rfl hcmpos hN hbudget2 hdim hstc hA hB ht hw hbits hN2 hmass hnw hs hregime
    hcm a b' hab hd hNfac

end

/-! ### §8 — Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.PartialMeasFibreSum.partialMeasDensity_eq_fibre_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical.uc_eval_map_qubits_id_lifted
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical.uc_eval_lifted_qft_scratch
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical.scTwoRegIQFT_partialMeasDensity_eq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical.phiTwin_factor
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical.phiTwin_marginal_eq_SC
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical.P_meas_eq_prob_phiTwin
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical.P_meas_SC_eq_P_meas
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical.ehMul_measuredUnarySC_from_zero_factors_end_to_end_FULL

end FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical
