/-
  FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal — the COSET-ENCODED ideal-QFT control marginal of the
  EH oracle, over the finite label type `Fin N`.

  The already-closed `EHFullFootprintMarginal` proves the BASIS-target marginal: the syntactic EH ladder writes
  the raw computational basis state `|ehModexpGroupTarget g y_inv N x y⟩` (a single residue `< N`) into the data
  register, and the two-register-QFT control Born marginal is the `fiberCtrl` target-fibre sum.

  GE2021's optimized runway/selected-coset representation instead writes the residue as a COSET SUPERPOSITION
  `cosetState dim N m r = (1/√2^m) ∑_{j<2^m} |r + j·N⟩`.  This file closes the CODOMAIN-ORTHONORMALITY gap for
  that encoded shape and reindexes it back onto the existing group-fibre ledger.

  B2 (was: orthonormality only on `[0,N)`) — **NOW CLOSED** by the finite-label interface: the encoded target
  is addressed by a label `Fin N` (the canonical residue), the encoded Born marginal
  `prob_partial_meas_twoRegLabelEncodedQFTMeasState` requires orthonormality only over `Fin N`, and
  `cosetState_inner` supplies exactly that.  No full-register `horth` hypothesis remains.

  B1 (DATA-ENCODING EQUALITY) — **STILL OPEN, and deliberately not fabricated.**  This file's coset-encoded
  state `twoRegLabelEncodedOracleState … (cosetState …)` is the ASSUMED runway representation.  The physical
  selected-coset footprint output (`footprint_full_to_controlBasis`) is a per-branch COMPUTATIONAL BASIS vector
  depending on `(e1,e2,v)`, NOT this coset superposition; and GE2021's non-modular coset arithmetic is an
  APPROXIMATE encoded permutation, so the physical output is NOT exactly `cosetState target`.  See
  `EHSelectedCosetData.lean` for the honest analysis / pivot to the off-bad marginal-transfer route
  (`CosetMarginalRelabel`, `selectedCosetBad`, `prob_partial_meas_basis_dataPerm_offBad`).  `IsCosetRep`
  (same residue mod N) alone does NOT establish B1.

  HONEST SCOPE: exact coherent ideal-QFT semantic bridge ONLY — NOT coset/runway deviation, NOT semi-classical
  QFT recycling, NOT the same-object GE2021 resource/schedule weld.  Kernel-clean: no `sorry`, no
  `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.QFT.TwoRegisterQFT.EncodedTargetMarginal
import FormalRV.Shor.GidneyInPlace.OutOfPlaceCoset.Def.CosetStateOrthonormal
import FormalRV.Audit.GidneyEkera2021.Oracle.Babbush.EHFullFootprintMarginal
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal

open FormalRV.Framework (uc_eval basis_vector kron_vec_combine)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.QFT.TwoRegisterQFT
  (liftedTwoRegQFT fiberCtrl fiberCtrlLabel twoRegLabelEncodedOracleState
   prob_partial_meas_twoRegLabelEncodedQFTMeasState fiberCtrl_eq_zero_of_target_lt)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState)
open FormalRV.Shor.GidneyInPlace.CosetStateOrthonormal (cosetState_inner)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)

/-- **The EH group target as a `Fin N` label.**  `ehModexpGroupTarget g y_inv N x y = (g^x·y_inv^y) % N < N`
    is a canonical residue, packaged as `Fin N` — the finite label type over which the coset encoding is
    orthonormal. -/
def ehCosetLabel (g y_inv N : Nat) (hN : 0 < N) : ℕ → ℕ → Fin N :=
  fun x y => ⟨ehModexpGroupTarget g y_inv N x y, Nat.mod_lt _ hN⟩

/-- **Coset orthonormality on canonical residues (re-export of `cosetState_inner`).**  The ingredient that
    discharges the finite-label encoded Born marginal's orthonormality hypothesis over `Fin N`. -/
theorem cosetState_orthonormal_canonical (dim N m r r' : Nat) (hN : 0 < N)
    (hr : r < N) (hr' : r' < N) (hfit : r + (2 ^ m - 1) * N < dim) :
    (∑ z : Fin dim, starRingEnd ℂ (cosetState dim N m r' z 0) * cosetState dim N m r z 0)
      = if r = r' then (1 : ℂ) else 0 :=
  cosetState_inner dim N m r r' hN hr hr' hfit

/-- **★★ COSET-ENCODED EH ideal-QFT control marginal — B2 CLOSED (no full-range `horth`).**  IF the EH oracle
    writes the group residue as the coset superposition `cosetState (2^dimT) N cm (ehModexpGroupTarget …)` (the
    GE2021 runway representation), THEN the two-register-QFT control Born marginal is the label-fibre sum over
    the canonical residues `Fin N`.  The only structural hypothesis is `hfit` — that all `2^cm` window
    representatives of every residue fit the register — which is exactly what `cosetState_inner` needs and is
    physically true for the runway.  Orthonormality is discharged internally by `cosetState_inner`.

    This is NOT the physical selected-coset footprint marginal (that is B1 — the physical data is a per-branch
    basis vector / approximate encoded permutation, not this exact coset superposition). -/
theorem ehCosetEncoded_ideal_qft_marginal_finN
    (a b dimT g y_inv N cm : Nat) (ha : 0 < a) (hb : 0 < b) (c : ℕ → ℕ → ℂ)
    (hN : 0 < N) (hfit : ∀ r, r < N → r + (2 ^ cm - 1) * N < 2 ^ dimT)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (liftedTwoRegQFT a b dimT)
          * twoRegLabelEncodedOracleState a b dimT (ehCosetLabel g y_inv N hN) c
              (fun r => cosetState (2 ^ dimT) N cm r.val))
      = ∑ i : Fin N, Complex.normSq
          (fiberCtrlLabel a b (ehCosetLabel g y_inv N hN) c i
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  refine prob_partial_meas_twoRegLabelEncodedQFTMeasState a b dimT ha hb
    (ehCosetLabel g y_inv N hN) c (fun r => cosetState (2 ^ dimT) N cm r.val) ?_ j k hj hk
  intro i i'
  rw [cosetState_inner (2 ^ dimT) N cm i.val i'.val hN i.isLt i'.isLt (hfit i.val i.isLt)]
  congr 1
  simp only [Fin.val_eq_val]

/-- **★ The `Fin N` label fibre IS the group fibre.**  `fiberCtrlLabel` at residue `i : Fin N` equals the
    basis-target `fiberCtrl` at the embedded index `⟨i.val, _⟩ : Fin (2^dimT)` — the filters
    `ehCosetLabel x y = i` and `ehModexpGroupTarget x y = i.val` coincide.  So the coset marginal's fibres are
    literally the existing group fibres. -/
theorem fiberCtrlLabel_ehCoset_eq_fiberCtrl
    (a b dimT g y_inv N cm : Nat) (c : ℕ → ℕ → ℂ) (hN : 0 < N)
    (hfit : ∀ r, r < N → r + (2 ^ cm - 1) * N < 2 ^ dimT) (i : Fin N)
    (P : Fin (2 ^ (a + b))) :
    fiberCtrlLabel a b (ehCosetLabel g y_inv N hN) c i P 0
      = fiberCtrl a b dimT c (fun x y => ehModexpGroupTarget g y_inv N x y)
          ⟨i.val, by have := hfit i.val i.isLt; omega⟩ P 0 := by
  have hmat : fiberCtrlLabel a b (ehCosetLabel g y_inv N hN) c i
      = fiberCtrl a b dimT c (fun x y => ehModexpGroupTarget g y_inv N x y)
          ⟨i.val, by have := hfit i.val i.isLt; omega⟩ := by
    unfold fiberCtrlLabel fiberCtrl
    refine Finset.sum_congr rfl (fun x _ => ?_)
    refine Finset.sum_congr (Finset.filter_congr (fun y _ => ?_)) (fun _ _ => rfl)
    simp only [ehCosetLabel, Fin.ext_iff]
  rw [hmat]

/-- **★★ Reindex onto the group-fibre ledger.**  The coset marginal's `Fin N` label-fibre sum equals the
    existing basis-target group-fibre sum over the whole register `Fin (2^dimT)`: the extra indices
    `I.val ≥ N` contribute zero (their fibre filter `ehModexpGroupTarget x y = I.val` is empty, since the
    target is always a residue `< N`).  Hence the coset-encoded control marginal is IDENTICAL to the
    basis-target group marginal `ehFaithfulModexp_fullFootprint_control_marginal` — an orthonormal data
    encoding does not change the control statistics. -/
theorem ehCoset_finN_fibreSum_eq_group_fibreSum
    (a b dimT g y_inv N cm : Nat) (c : ℕ → ℕ → ℂ) (hN : 0 < N)
    (hfit : ∀ r, r < N → r + (2 ^ cm - 1) * N < 2 ^ dimT)
    (P : Fin (2 ^ (a + b))) :
    (∑ i : Fin N, Complex.normSq (fiberCtrlLabel a b (ehCosetLabel g y_inv N hN) c i P 0))
      = ∑ I : Fin (2 ^ dimT), Complex.normSq
          (fiberCtrl a b dimT c (fun x y => ehModexpGroupTarget g y_inv N x y) I P 0) := by
  have hNle : N ≤ 2 ^ dimT := by
    rcases Nat.eq_zero_or_pos N with h | h
    · omega
    · have := hfit (N - 1) (by omega); omega
  -- Every group fibre lives at a residue < N; index it by Fin N via the embedding i ↦ ⟨i.val, _⟩.
  rw [Finset.sum_congr rfl
        (fun i _ => congrArg Complex.normSq
          (fiberCtrlLabel_ehCoset_eq_fiberCtrl a b dimT g y_inv N cm c hN hfit i P))]
  -- extra register indices `I.val ≥ N` carry zero fibre mass
  have hzero : ∀ I : Fin (2 ^ dimT), ¬ ((I : ℕ) < N) →
      Complex.normSq (fiberCtrl a b dimT c (fun x y => ehModexpGroupTarget g y_inv N x y) I P 0) = 0 := by
    intro I hge
    rw [fiberCtrl_eq_zero_of_target_lt a b dimT c (fun x y => ehModexpGroupTarget g y_inv N x y)
          N I (fun x y => Nat.mod_lt (g ^ x * y_inv ^ y) hN) (not_lt.mp hge)]
    simp
  -- ∑ I : Fin (2^dimT), F I = ∑ I ∈ univ.filter (·.val < N), F I  (extra terms vanish)
  rw [← Finset.sum_filter_of_ne (p := fun (I : Fin (2 ^ dimT)) => (I : ℕ) < N)
        (fun I _ hne => not_not.mp (fun hge => hne (hzero I hge)))]
  -- reindex the residue-fibre sum over Fin N onto the filtered subset of Fin (2^dimT)
  refine Finset.sum_bij'
    (fun i _ => (⟨i.val, lt_of_lt_of_le i.isLt hNle⟩ : Fin (2 ^ dimT)))
    (fun I hI => (⟨I.val, (Finset.mem_filter.mp hI).2⟩ : Fin N))
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun I _ => Finset.mem_univ _)
    (fun i _ => Fin.ext rfl)
    (fun I _ => Fin.ext rfl)
    (fun i _ => rfl)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal.cosetState_orthonormal_canonical
#verify_clean FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal.ehCosetEncoded_ideal_qft_marginal_finN
#verify_clean FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal.fiberCtrlLabel_ehCoset_eq_fiberCtrl
#verify_clean FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal.ehCoset_finN_fibreSum_eq_group_fibreSum

end FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal
