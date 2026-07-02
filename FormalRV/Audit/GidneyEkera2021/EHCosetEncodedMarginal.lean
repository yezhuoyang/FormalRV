/-
  FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal — thin Audit wrapper for the COSET-ENCODED ideal-QFT
  control marginal of the EH oracle.

  The already-closed `EHFullFootprintMarginal` proves the BASIS-target marginal: the syntactic EH ladder writes
  the raw computational basis state `|ehModexpGroupTarget g y_inv N x y⟩` (a single residue `< N`) into the data
  register, and the two-register-QFT control Born marginal is the `fiberCtrl` target-fibre sum.

  GE2021's optimized runway/selected-coset representation instead writes the residue as a COSET SUPERPOSITION
  `cosetState dim N m r = (1/√2^m) ∑_{j<2^m} |r + j·N⟩`.  This file records what is genuinely proven for that
  encoded shape, and names — precisely — the two lemmas still missing before the physical selected-coset
  footprint can be substituted.

  WHAT IS PROVEN (composition of Shor/QFT theorems, nothing new here):
    • `prob_partial_meas_twoRegEncodedQFTMeasState` (Shor QFT layer): for ANY orthonormal data encoding `enc`,
      the encoded-target ideal-QFT control marginal is the SAME `fiberCtrl` fibre sum as the basis case;
    • `cosetState_inner` (Shor coset layer): the coset encoding is orthonormal on CANONICAL residues `r,r' < N`
      (disjoint windows ⇒ δ).

  TWO CONCRETE MISSING LEMMAS (honest frontier — this file does NOT fabricate either):
    (B1)  DATA-ENCODING EQUALITY.  `footprint_full_to_controlBasis` factors the physical selected-coset
          footprint as `controlBasis a b e1 e2 ⊗ f_to_vec dwFull (footprint∘perm)` — a SINGLE computational
          basis data vector depending on `(e1,e2,v)`, NOT a coset superposition.  Missing: a state
          equality / marginal / deviation lemma proving the (window/garbage-summed) physical data output
          equals `cosetState dim N m (ehModexpGroupTarget g y_inv N e1 e2)`, i.e. depends ONLY on the group
          target residue.  `IsCosetRep` alone (same residue mod N) does NOT establish this.
    (B2)  SUPPORT-RESTRICTED BORN MARGINAL.  `prob_partial_meas_twoRegEncodedQFTMeasState` requires `enc`
          orthonormal over the WHOLE index set `Fin (2^t)`.  A genuine coset encoding is NEVER orthonormal on
          the full register (windows for `r` and `r+N` always overlap; the only full-range case is the
          degenerate `2^m = 1`).  `cosetState_inner` gives orthonormality only on `[0,N)`.  Missing: a version
          of the encoded Born marginal whose orthonormality hypothesis is restricted to `range(tgt) ⊆ [0,N)`
          (a support-restricted Parseval refining `normSq_sum_apply_orth`).  Until then the full-range
          orthonormality `horth` below is an unavoidable, explicitly-flagged hypothesis.

  HONEST SCOPE: coherent ideal-QFT semantic layer only — NOT semi-classical QFT recycling, NOT runway/coset
  deviation, NOT the GE2021 resource/schedule weld.  Kernel-clean: no `sorry`, no `native_decide`, no axioms.
-/
import FormalRV.QFT.TwoRegisterQFT.EncodedTargetMarginal
import FormalRV.Shor.GidneyInPlace.OutOfPlaceCoset.Def.CosetStateOrthonormal
import FormalRV.Audit.GidneyEkera2021.EHFullFootprintMarginal
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal

open FormalRV.Framework (uc_eval basis_vector kron_vec_combine)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.QFT.TwoRegisterQFT
  (liftedTwoRegQFT fiberCtrl twoRegEncodedOracleState prob_partial_meas_twoRegEncodedQFTMeasState)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState)
open FormalRV.Shor.GidneyInPlace.CosetStateOrthonormal (cosetState_inner)
open FormalRV.Audit.GidneyEkera2021.EHFullFootprintMarginal (ehModexpGroupTarget_lt)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)

/-- **Coset orthonormality on canonical residues (re-export of `cosetState_inner`).**  This is the ingredient
    that WOULD discharge the encoded Born marginal's orthonormality hypothesis — but only on `[0,N)`.  The
    extension to the full register index set is impossible for a genuine coset encoding (B2). -/
theorem cosetState_orthonormal_canonical (dim N m r r' : Nat) (hN : 0 < N)
    (hr : r < N) (hr' : r' < N) (hfit : r + (2 ^ m - 1) * N < dim) :
    (∑ z : Fin dim, starRingEnd ℂ (cosetState dim N m r' z 0) * cosetState dim N m r z 0)
      = if r = r' then (1 : ℂ) else 0 :=
  cosetState_inner dim N m r r' hN hr hr' hfit

/-- **★ COSET-ENCODED EH ideal-QFT control marginal (conditional on the B2 orthonormality hole).**  IF the EH
    oracle wrote the group residue as the coset superposition `cosetState (2^dimT) N m (ehModexpGroupTarget …)`
    (the GE2021 runway representation) AND that encoding were orthonormal over the whole register (`horth` —
    the B2 gap, which `cosetState_inner` supplies only on `[0,N)`), THEN the two-register-QFT control Born
    marginal is the same `fiberCtrl` target-fibre sum as the basis case.  Thin composition of
    `prob_partial_meas_twoRegEncodedQFTMeasState`; the residue bound comes from `ehModexpGroupTarget_lt`.

    This is NOT the physical selected-coset footprint marginal: the data state here is the ASSUMED coset
    encoding, not `footprint_full_to_controlBasis`'s per-branch basis vector (B1). -/
theorem ehCosetEncoded_ideal_qft_marginal
    (a b dimT g y_inv N m : Nat) (ha : 0 < a) (hb : 0 < b) (c : ℕ → ℕ → ℂ)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ dimT)
    (horth : ∀ i i' : Fin (2 ^ dimT),
      (∑ z : Fin (2 ^ dimT),
        starRingEnd ℂ (cosetState (2 ^ dimT) N m i'.val z 0) * cosetState (2 ^ dimT) N m i.val z 0)
        = if i = i' then (1 : ℂ) else 0)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (liftedTwoRegQFT a b dimT)
          * twoRegEncodedOracleState a b dimT c
              (fun x y => ehModexpGroupTarget g y_inv N x y) (cosetState (2 ^ dimT) N m))
      = ∑ i : Fin (2 ^ dimT), Complex.normSq
          (fiberCtrl a b dimT c (fun x y => ehModexpGroupTarget g y_inv N x y) i
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) :=
  prob_partial_meas_twoRegEncodedQFTMeasState a b dimT ha hb c
    (fun x y => ehModexpGroupTarget g y_inv N x y) (cosetState (2 ^ dimT) N m)
    (fun x _ y _ => ehModexpGroupTarget_lt g y_inv N dimT hN1 hN2 x y) horth j k hj hk

#verify_clean FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal.cosetState_orthonormal_canonical
#verify_clean FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal.ehCosetEncoded_ideal_qft_marginal

end FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal
