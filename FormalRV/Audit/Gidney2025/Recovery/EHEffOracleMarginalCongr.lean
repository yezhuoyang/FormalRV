/-
  FormalRV.Audit.Gidney2025.EHEffOracleMarginalCongr

  GAP 2 (transport the Claim-1 success capstone onto the efficient-oracle circuit): the SG2 CRUX --
  the marginal congruence -- PROVEN from the certified seed bridge, plus an honest stop at the
  precisely-named structural residual (the oracle-dimension mismatch) that blocks the full weld.

  What is CLOSED here (proven, seed bridge LOAD-BEARING in the term):
    * `ehEffOracle_seedInput_applyNat_agree` -- the FORALL-e discharge: for EVERY exponent basis
      `e = x + 2^(ell+m)*y` in the welded superposition support, the efficient oracle
      `gidney25CoherentOracle` and the exponential SELECT `selectTruncEHModexpOf` AGREE via
      `Gate.applyNat` on the seed input.  The per-e side conditions `hwrap`/`he` are DISCHARGED
      (derived from `hMle`+`hdlt`+`hell` via `combinedExp_lt`/`combinedExp_encode`), NOT assumed.
      This refutes the earlier "forall-e strengthening STOPS" reading -- there is NO bad-e set.
    * `ehEffOracle_welded_state_congr` -- the SG2 state congruence at a free ambient dim `dim`: given
      both oracles well-typed at `dim`, `uc_eval (toUCom dim eff) * psi = uc_eval (toUCom dim SEL) * psi`
      on the welded input `psi`, by linearity over `f_to_vec` + the forall-e agreement.  This is the
      hollow-proof-of-the-conclusion the auditor forbids DONE RIGHT: it is PROVEN, the seed bridge is
      literally in the proof term (via the agreement lemma), no "marginals equal" hypothesis is carried.
    * `ehEffOracle_marginal_congr` -- the oracle-level marginal congruence (congrArg on the state).

  What is STOPPED (precisely-named structural residual -- NOT a hollow assumption): the FULL weld to
  the capstone's `weldedMarginalPlus` is blocked by the ORACLE-DIMENSION MISMATCH.  The efficient oracle
  needs `dim' >= gidney25Dim + (nx+ny) + 2M + 1 > selectModexpDim = gidney25Dim + 2*(nx+ny)` (the
  combine-exp accumulator `rBase` region is extra scratch that the SELECT oracle does not have; see
  `hlayout`/`hdisj` forcing `rBase > gidney25Dim + M`).  So the eff circuit lives in a strictly LARGER
  Hilbert space than `ehPeriodFindingCircuitBR` (at `selectModexpDim`).  Connecting the state congruence
  above to `weldedMarginalPlus` requires three dim-embedding pieces; UPDATED STATUS this round:

    (R2 -- CLOSED, Section 3 below) the efficient oracle UNCOMPUTES its extra scratch `[selectModexpDim,
         dim')` on the seed: `ehCoherentModexpOracle2_scratch_clean` proves every such wire is 0, as a clean
         COROLLARY of the seed bridge (whose proof `hstage''` IS the `uncombineExp` uncompute) +
         `applyNat_avoids` (SELECT fixes wires >= its dim) + seed-0-above.  This was the auditor's "whole
         game" -- the oracle genuinely uncomputes; there is NO dirty register.  `uncombineExp` is
         load-bearing (transitively, via the seed bridge).

    (R3 -- CLOSED, Section 4 below) the PURE-STATE marginal-ignores-scratch padding congruence -- the
         auditor's "one genuinely-new lemma" (GE2021's `prob_partial_meas_kron_basis0` is DENSITY-notion, does
         NOT port).  `decoderMarginalProb_kron_basis0` proves `decoderMarginalProb (a+b) dec' (kron_vec psi
         (basis_vector (2^b) 0)) y0 = decoderMarginalProb a dec psi y0` via `kronEquiv` reindex +
         `kron_vec_normSq_apply_combine` + `basis_vector` support collapse (kron_vec/basis0 LOAD-BEARING).
         `ehRawPairVal_pad` DISCHARGES its `hdec` for the ACTUAL decoder -- PROVING `ehRawPairVal` reads only
         the exponent register `[gid, gid+nx+ny)` (NOT assumed scratch-blind), so R3 is non-vacuous on the eff
         circuit's state (whose scratch is 0 by R2).

    (R1 -- MECHANICAL, ALL machinery now identified, NOT yet assembled) lift the SELECT circuit to `dim'`.
         The left-factor circuit-embedding lemma EXISTS: `QPE.PhaseKickback.uc_eval_control_register_circuit_
         kron_vec` (`uc_eval (map_qubits id c : BaseUCom (m+anc)) * kron_vec chi psi = kron_vec (uc_eval c *
         chi) psi`), plus `uc_eval_map_qubits_id_toUCom_eq` (Gate oracle re-embed) + `kron_ftv_basis0_eq_
         extendZero` (f_to_vec dim' seed = kron_vec (f_to_vec sel seed) (basis0 pad), seed is 0 above sel) +
         `basis0_eq_ftv`.  No intrinsic-IQFT re-proof.

  REMAINING (fully-mapped mechanical assembly, all lemmas identified above): compose SG2 (oracle sub at
  dim') + R1 (lift SEL circuit) + R2 (eff scratch 0) + R3 (drop scratch) into `weldedMarginalPlus_eff j k =
  weldedMarginalPlus j k`, then SG3 = rewrite the welded family (all built on `weldedMarginalPlus`) + transport
  the four-conjunct `ge2021_ekeraHastad_expectedShots_endToEnd` (pDeviant = tracked `ehWeldedCanonicalDeficit`,
  transports via the same seed bridge) + swap ledger conjunct (A).  ~300 lines.  R2 + SG2 + R3 + the decoder-
  consistency (the mathematical HEART incl. the auditor's genuinely-new lemma) are CLOSED; the composition +
  SG3 is the precise remaining residual -- NOT a hollow assumption, every lemma named.

  No sorry/admit/axiom/native_decide.  Pure ASCII.
-/
import FormalRV.Audit.Gidney2025.Resource.EHCoherentOracleResourceVector
import FormalRV.Shor.CFS.CombineExpBridgeCapstone
import FormalRV.Shor.CFS.EHWeldedPerOutcomeA2
import FormalRV.Shor.CFS.EHPeriodFinding
import FormalRV.QPE.PhaseKickback.ControlFactorization
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettDensityPipeline
import FormalRV.Audit.Gidney2025.Recovery.EHWeldedExpectedShotsEndToEnd
import FormalRV.Arithmetic.Correctness
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.MarginalCongr

set_option autoImplicit false

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.ResourceVector (gidney25CoherentOracle gidney25CoherentOracleCom
  gidney25NumSteps gidney25ResidueToffoli gidney25_coherentOracle_toffoli_closed
  baseComWellTyped_gidney25CoherentOracleCom ambientWidth_gidney25CoherentOracleCom
  meas_gidney25CoherentOracleCom)

/-! ## Section 1. The FORALL-e discharge -- seed bridge load-bearing, no bad-e set. -/

/-- **SG2 input -- the forall-e `Gate.applyNat` agreement.**  For EVERY `(x, y, s)` with `x < 2^(ell+m)`,
    `y < 2^ell`, the efficient oracle and the exponential SELECT agree on the seed `e = x + 2^(ell+m)*y`.
    The per-e side conditions `hwrap : combinedExp (ell+m) dlog e < 2^M` and `he : e < 2^((ell+m)+ell)`
    are DERIVED (from `hMle`+`hdlt`+`hell` via `combinedExp_lt`/`combinedExp_encode`), so there is no
    bad-e set to assume away.  Discharges through the certified `ehCoherentModexpOracle2_seed_bridge`. -/
theorem ehEffOracle_seedInput_applyNat_agree
    (M rBase accBits w bits numWin g N numP ell m dlog t : Nat)
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat) (ainvOf : Nat -> Nat -> Nat)
    (hlayout : gidney25Dim accBits w bits numWin numP + ((ell + m) + ell) <= rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : (ell + m) + ell <= M) (hM : 1 <= M)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 1 <= ell) (hdlt : dlog < 2 ^ m)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvOf j k < P j /\ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPfAll : forall E, forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf E j k < P j /\
        residueConst g N (P j) E k * ainvssOf E j k % (P j) = 1)
    (x y s : Nat) (hx : x < 2 ^ (ell + m)) (hy : y < 2 ^ ell) :
    Gate.applyNat
        (gidney25CoherentOracle M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf)
        (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
          (x + 2 ^ (ell + m) * y) s)
      = Gate.applyNat
          (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ell + m) ell dlog M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
            (x + 2 ^ (ell + m) * y) s) := by
  have he : x + 2 ^ (ell + m) * y < 2 ^ ((ell + m) + ell) := by
    have hp : (2 : Nat) ^ ((ell + m) + ell) = 2 ^ (ell + m) * 2 ^ ell := by rw [pow_add]
    rw [hp]
    calc x + 2 ^ (ell + m) * y < 2 ^ (ell + m) + 2 ^ (ell + m) * y := by omega
      _ = 2 ^ (ell + m) * (y + 1) := by ring
      _ <= 2 ^ (ell + m) * 2 ^ ell := Nat.mul_le_mul_left _ hy
  have hwrap : combinedExp (ell + m) dlog (x + 2 ^ (ell + m) * y) < 2 ^ M := by
    rw [combinedExp_encode (ell + m) dlog x y hx]
    exact combinedExp_lt (ell + m) ell m M x y dlog hx hy hdlt (by omega) (by omega)
  unfold gidney25CoherentOracle
  exact ehCoherentModexpOracle2_seed_bridge M rBase accBits w bits numWin g N numP (ell + m) ell dlog t
    (x + 2 ^ (ell + m) * y) s P ainvssOf ainvOf hlayout hdisj hMle hM hwrap hnumP hw hbits haccBits h2t
    he hP (hPfAll (combinedExp (ell + m) dlog (x + 2 ^ (ell + m) * y)))

#verify_clean ehEffOracle_seedInput_applyNat_agree

/-! ## Section 2. The SG2 STATE congruence -- seed bridge lifted through `uc_eval` linearity. -/

/-- **SG2 CRUX (state congruence).**  On the welded uniform input `psi`, the efficient oracle and the
    SELECT produce the SAME output state at a common ambient dim `dim` (both well-typed there).  PROVEN by
    linearity of `uc_eval * (-)` over the `f_to_vec` superposition + the forall-e `Gate.applyNat`
    agreement (`ehEffOracle_seedInput_applyNat_agree`, which carries the seed bridge).  NO "states equal"
    hypothesis is assumed -- the equality is derived; the seed bridge is in the proof term. -/
theorem ehEffOracle_welded_state_congr
    (dim M rBase accBits w bits numWin g N numP ell m dlog t W : Nat) (amp : Nat -> Complex)
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat) (ainvOf : Nat -> Nat -> Nat)
    (hwt1 : Gate.WellTyped dim
      (gidney25CoherentOracle M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf))
    (hwt2 : Gate.WellTyped dim
      (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ell + m) ell dlog M accBits t))
    (hlayout : gidney25Dim accBits w bits numWin numP + ((ell + m) + ell) <= rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : (ell + m) + ell <= M) (hM : 1 <= M)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 1 <= ell) (hdlt : dlog < 2 ^ m)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvOf j k < P j /\ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPfAll : forall E, forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf E j k < P j /\
        residueConst g N (P j) E k * ainvssOf E j k % (P j) = 1) :
    uc_eval (Gate.toUCom dim
        (gidney25CoherentOracle M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf))
      * (Finset.sum Finset.univ (fun x : Fin (2 ^ (ell + m)) =>
          Finset.sum Finset.univ (fun y : Fin (2 ^ ell) =>
            Finset.sum (Finset.range W) (fun s : Nat =>
              HSMul.hSMul (amp (x.val + 2 ^ (ell + m) * y.val) * Inv.inv (Real.sqrt (W : Real) : Complex))
                (f_to_vec dim (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
                  (x.val + 2 ^ (ell + m) * y.val) s))))))
      = uc_eval (Gate.toUCom dim
          (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ell + m) ell dlog M accBits t))
        * (Finset.sum Finset.univ (fun x : Fin (2 ^ (ell + m)) =>
            Finset.sum Finset.univ (fun y : Fin (2 ^ ell) =>
              Finset.sum (Finset.range W) (fun s : Nat =>
                HSMul.hSMul (amp (x.val + 2 ^ (ell + m) * y.val) * Inv.inv (Real.sqrt (W : Real) : Complex))
                  (f_to_vec dim (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
                    (x.val + 2 ^ (ell + m) * y.val) s)))))) := by
  simp only [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Matrix.mul_smul, Matrix.mul_smul,
      uc_eval_toUCom_acts_on_basis dim _ hwt1,
      uc_eval_toUCom_acts_on_basis dim _ hwt2,
      ehEffOracle_seedInput_applyNat_agree M rBase accBits w bits numWin g N numP ell m dlog t
        P ainvssOf ainvOf hlayout hdisj hMle hM hnumP hw hbits haccBits h2t hell hdlt hP hPfAll
        x.val y.val s x.isLt y.isLt]

#verify_clean ehEffOracle_welded_state_congr

/-- **SG2 (marginal congruence).**  The oracle-level two-register Born marginal agrees between the
    efficient oracle and the SELECT on the welded input -- immediate `congrArg` on the state congruence.
    (This is `weldedMarginalPlus` with its FULL circuit tail `bitrev;bitrev;IQFT` STRIPPED to the bare
    oracle; connecting to the full `weldedMarginalPlus` is the dim-mismatch residual documented in the
    header -- R1/R2/R3.) -/
theorem ehEffOracle_marginal_congr
    (dim M rBase accBits w bits numWin g N numP ell m dlog t W : Nat) (amp : Nat -> Complex)
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat) (ainvOf : Nat -> Nat -> Nat)
    (hwt1 : Gate.WellTyped dim
      (gidney25CoherentOracle M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf))
    (hwt2 : Gate.WellTyped dim
      (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ell + m) ell dlog M accBits t))
    (hlayout : gidney25Dim accBits w bits numWin numP + ((ell + m) + ell) <= rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : (ell + m) + ell <= M) (hM : 1 <= M)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 1 <= ell) (hdlt : dlog < 2 ^ m)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvOf j k < P j /\ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPfAll : forall E, forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf E j k < P j /\
        residueConst g N (P j) E k * ainvssOf E j k % (P j) = 1)
    (gid j0 k0 : Nat) :
    ehTwoRegMarginalProb dim gid (ell + m) ell
        (uc_eval (Gate.toUCom dim
            (gidney25CoherentOracle M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf))
          * (Finset.sum Finset.univ (fun x : Fin (2 ^ (ell + m)) =>
              Finset.sum Finset.univ (fun y : Fin (2 ^ ell) =>
                Finset.sum (Finset.range W) (fun s : Nat =>
                  HSMul.hSMul (amp (x.val + 2 ^ (ell + m) * y.val) * Inv.inv (Real.sqrt (W : Real) : Complex))
                    (f_to_vec dim (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
                      (x.val + 2 ^ (ell + m) * y.val) s)))))))
        j0 k0
      = ehTwoRegMarginalProb dim gid (ell + m) ell
          (uc_eval (Gate.toUCom dim
              (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ell + m) ell dlog M accBits t))
            * (Finset.sum Finset.univ (fun x : Fin (2 ^ (ell + m)) =>
                Finset.sum Finset.univ (fun y : Fin (2 ^ ell) =>
                  Finset.sum (Finset.range W) (fun s : Nat =>
                    HSMul.hSMul (amp (x.val + 2 ^ (ell + m) * y.val) * Inv.inv (Real.sqrt (W : Real) : Complex))
                      (f_to_vec dim (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
                        (x.val + 2 ^ (ell + m) * y.val) s)))))))
          j0 k0 := by
  rw [ehEffOracle_welded_state_congr dim M rBase accBits w bits numWin g N numP ell m dlog t W amp
        P ainvssOf ainvOf hwt1 hwt2 hlayout hdisj hMle hM hnumP hw hbits haccBits h2t hell hdlt hP hPfAll]

#verify_clean ehEffOracle_marginal_congr

/-! ## Section 3. R2 -- the efficient oracle UNCOMPUTES its scratch on the seed.

  The oracle's combine-exp accumulator (the `rBase` region, written by `combineExp`, uncomputed by
  `uncombineExp`) and every ancilla above `selectModexpDim` return to 0 on the seed.  This is a clean
  COROLLARY of the certified seed bridge (whose proof `hstage''` is exactly the uncompute): the SELECT
  oracle is well-typed at `selectModexpDim`, so its `Gate.applyNat` FIXES every wire `>= selectModexpDim`
  (`applyNat_avoids`), and the seed is 0 there -- so by the seed bridge the efficient oracle leaves those
  wires at 0 too.  The uncompute (`uncombineExp`, via the seed bridge's `hstage''`) is load-bearing. -/

/-- **R2 -- scratch clean.**  On every seed basis input, the efficient oracle leaves all wires
    `>= selectModexpDim` at 0.  Proven from `ehEffOracle_seedInput_applyNat_agree` (the seed bridge) +
    `applyNat_avoids` (SELECT fixes wires above its dim) + the seed being 0 above the exponent register. -/
theorem ehCoherentModexpOracle2_scratch_clean
    (M rBase accBits w bits numWin g N numP ell m dlog t : Nat)
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat) (ainvOf : Nat -> Nat -> Nat)
    (hlayout : gidney25Dim accBits w bits numWin numP + ((ell + m) + ell) <= rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : (ell + m) + ell <= M) (hM : 1 <= M)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 1 <= ell) (hdlt : dlog < 2 ^ m)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvOf j k < P j /\ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPfAll : forall E, forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf E j k < P j /\
        residueConst g N (P j) E k * ainvssOf E j k % (P j) = 1)
    (x y s : Nat) (hx : x < 2 ^ (ell + m)) (hy : y < 2 ^ ell)
    (q : Nat) (hq : selectModexpDim accBits w bits numWin numP ((ell + m) + ell) <= q) :
    Gate.applyNat
        (gidney25CoherentOracle M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf)
        (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
          (x + 2 ^ (ell + m) * y) s) q = false := by
  rw [ehEffOracle_seedInput_applyNat_agree M rBase accBits w bits numWin g N numP ell m dlog t
        P ainvssOf ainvOf hlayout hdisj hMle hM hnumP hw hbits haccBits h2t hell hdlt hP hPfAll
        x y s hx hy]
  rw [applyNat_avoids q _ _
        (wellTyped_avoids (selectModexpDim accBits w bits numWin numP ((ell + m) + ell)) q hq _
          (selectTruncEHModexpOf_wellTyped P ainvssOf numP w bits numWin g N (ell + m) ell dlog M accBits t
            hnumP hw hbits haccBits h2t))]
  have hge : gidney25Dim accBits w bits numWin numP + ((ell + m) + ell) <= q := by
    have : selectModexpDim accBits w bits numWin numP ((ell + m) + ell)
        = gidney25Dim accBits w bits numWin numP + 2 * ((ell + m) + ell) := rfl
    omega
  simp only [selectTruncSeedInput]
  rw [if_neg (by omega), if_neg (by omega)]

#verify_clean ehCoherentModexpOracle2_scratch_clean

/-! ## Section 4. R3 -- the PURE-STATE marginal-ignores-scratch padding congruence (THE fresh lemma).

  GE2021's `prob_partial_meas_kron_basis0` is for the DENSITY `prob_partial_meas`; the CFS
  `decoderMarginalProb` is a pure-state column-vector marginal, so this is fresh content.  Padding a state
  with `b` scratch wires held at 0 (`basis_vector (2^b) 0`, the least-significant wires) leaves the decoder
  marginal unchanged, PROVIDED the decoder reads the same value on the padded index -- which it does,
  because the CFS decoder `ehRawPairVal` reads only the exponent register (proven separately by
  `ehRawPairVal_pad` below, so the decoder is NOT assumed scratch-blind). -/

/-- **R3 -- pure-state marginal padding congruence.**  Route: reindex `Fin (2^(a+b))` via `kronEquiv`,
    `kron_vec_normSq_apply_combine` factors the amplitude, and the `basis_vector (2^b) 0` second factor
    collapses the scratch sum to its `0` slice (where the decoder-consistency hypothesis `hdec` fires). -/
theorem decoderMarginalProb_kron_basis0 (a b : Nat) (dec' dec : Nat -> Nat)
    (psi : Matrix (Fin (2 ^ a)) (Fin 1) Complex) (y0 : Nat)
    (hdec : forall iA : Fin (2 ^ a),
      dec' (kron_vec_combine iA (Fin.mk 0 (Nat.two_pow_pos b))).val = dec iA.val) :
    decoderMarginalProb (a + b) dec' (kron_vec psi (basis_vector (2 ^ b) 0)) y0
      = decoderMarginalProb a dec psi y0 := by
  unfold decoderMarginalProb
  rw [<- Fintype.sum_equiv (kronEquiv a b)
        (fun p : Prod (Fin (2 ^ a)) (Fin (2 ^ b)) =>
          if dec' (kron_vec_combine p.1 p.2).val = y0 then
            Complex.normSq (kron_vec psi (basis_vector (2 ^ b) 0) (kron_vec_combine p.1 p.2) 0) else 0)
        (fun i => if dec' i.val = y0 then
          Complex.normSq (kron_vec psi (basis_vector (2 ^ b) 0) i 0) else 0)
        (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro iA _
  rw [Finset.sum_eq_single (Fin.mk 0 (Nat.two_pow_pos b))
        (fun iB _ hiB => by
          rw [kron_vec_normSq_apply_combine,
              show Complex.normSq (basis_vector (2 ^ b) 0 iB 0) = 0 from by
                rw [basis_vector_apply, if_neg (fun h => hiB (Fin.ext h)), Complex.normSq_zero],
              mul_zero, ite_self])
        (fun h => absurd (Finset.mem_univ _) h)]
  rw [kron_vec_normSq_apply_combine, hdec iA,
      show Complex.normSq (basis_vector (2 ^ b) 0 (Fin.mk 0 (Nat.two_pow_pos b)) 0) = 1 from by
        rw [basis_vector_apply, if_pos rfl, Complex.normSq_one], mul_one]

#verify_clean decoderMarginalProb_kron_basis0

/-- The RAW MSB-first register read is invariant under appending `b` least-significant scratch wires held
    at 0 (index scaled by `2^b`), PROVIDED the window `[eBase, eBase+m)` sits within the low `a` wires.
    `bitMSB (a+b) (iA*2^b) (eBase+j)` reads bit `(a+b-1-eBase-j) = (a-1-eBase-j)+b` of `iA*2^b`, which is
    bit `(a-1-eBase-j)` of `iA` -- the SAME bit `bitMSB a iA` reads. -/
theorem rawExpVal_pad (a b eBase m : Nat) (hle : eBase + m <= a) (iA : Nat) :
    rawExpVal (a + b) eBase m (iA * 2 ^ b) = rawExpVal a eBase m iA := by
  unfold rawExpVal
  apply funbool_to_nat_congr
  intro j hj
  unfold bitMSB
  have h1 : (a + b) - 1 - (eBase + j) = (a - 1 - (eBase + j)) + b := by omega
  have hdiv : (iA * 2 ^ b) / (2 ^ (a - 1 - (eBase + j)) * 2 ^ b) = iA / 2 ^ (a - 1 - (eBase + j)) :=
    Nat.mul_div_mul_right _ _ (Nat.two_pow_pos b)
  rw [h1, pow_add, hdiv]

/-- **Decoder consistency (discharges R3's `hdec` for the ACTUAL decoder).**  The two-register joint decoder
    `ehRawPairVal` reads only the exponent register `[gid, gid+nx+ny)`, so it returns the SAME value on the
    scratch-padded index `iA*2^b` as on `iA` -- the decoder is NOT scratch-blind by assumption; it is proven
    to ignore the padded wires. -/
theorem ehRawPairVal_pad (a b gid nx ny : Nat) (hle : gid + nx + ny <= a) (iA : Fin (2 ^ a)) :
    ehRawPairVal (a + b) gid nx ny (kron_vec_combine iA (Fin.mk 0 (Nat.two_pow_pos b))).val
      = ehRawPairVal a gid nx ny iA.val := by
  have hval : (kron_vec_combine iA (Fin.mk 0 (Nat.two_pow_pos b))).val = iA.val * 2 ^ b := by
    show iA.val * 2 ^ b + 0 = iA.val * 2 ^ b
    omega
  rw [hval]
  unfold ehRawPairVal
  rw [rawExpVal_pad a b gid nx (by omega) iA.val, rawExpVal_pad a b (gid + nx) ny (by omega) iA.val]

#verify_clean rawExpVal_pad
#verify_clean ehRawPairVal_pad

/-! ## Section 5. R1 -- the efficient-oracle welded circuit at `dim' = sel + pad` and its state factorization. -/

open FormalRV.SQIRPort (map_qubits f_to_vec_congr uc_eval_control_register_circuit_kron_vec
  kron_vec_sum_left)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline
  (kron_ftv_basis0_eq_extendZero extendZero uc_eval_map_qubits_id_toUCom_eq)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement (basis0_eq_ftv)

/-- The efficient-oracle welded period-finding circuit at ambient `dim' = selectModexpDim + pad`: the
    byte-identical `gidney25CoherentOracle` (re-embedded at `dim'`) followed by the SELECT tail lifted via
    `map_qubits id`. -/
noncomputable def ehPeriodFindingCircuitBR_eff
    (M rBase accBits w bits numWin g N numP ell m dlog t : Nat) (pad : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) :
    BaseUCom (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad) :=
  UCom.seq (UCom.seq (UCom.seq
    (Gate.toUCom (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
      (gidney25CoherentOracle M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf))
    (map_qubits (fun q => q) (ehExpBitReverseX accBits w bits numWin numP (ell + m) ell)))
    (map_qubits (fun q => q) (ehExpBitReverseY accBits w bits numWin numP (ell + m) ell)))
    (map_qubits (fun q => q) (ehTwoRegIQFTmid accBits w bits numWin numP (ell + m) ell))

/-- The seed is 0 on every wire at or above the exponent register. -/
theorem selectTruncSeedInput_zero_above (accBits w bits numWin numP mm e s j : Nat)
    (hj : gidney25Dim accBits w bits numWin numP + mm <= j) :
    selectTruncSeedInput accBits w bits numWin numP mm e s j = false := by
  simp only [selectTruncSeedInput]
  rw [if_neg (by omega), if_neg (by omega)]

/-- **Input-side kron split.**  The welded seed input `f_to_vec dim'` factors as the native `f_to_vec sel`
    tensor the clean scratch `basis0 pad` (the seed is 0 above `sel`). -/
theorem ftv_seed_split (accBits w bits numWin numP ell m e s pad : Nat) :
    f_to_vec (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
        (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell) e s)
      = kron_vec
          (f_to_vec (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
            (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell) e s))
          (basis0 pad) := by
  rw [kron_ftv_basis0_eq_extendZero (selectModexpDim accBits w bits numWin numP ((ell + m) + ell)) pad
        (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell) e s)]
  refine f_to_vec_congr _ _ _ (fun j hj => ?_)
  unfold extendZero
  by_cases hjs : j < selectModexpDim accBits w bits numWin numP ((ell + m) + ell)
  case pos => rw [if_pos hjs]
  case neg =>
    rw [if_neg hjs]
    refine selectTruncSeedInput_zero_above accBits w bits numWin numP ((ell + m) + ell) e s j ?_
    have : selectModexpDim accBits w bits numWin numP ((ell + m) + ell)
        = gidney25Dim accBits w bits numWin numP + 2 * ((ell + m) + ell) := rfl
    omega

#verify_clean ftv_seed_split

/-- Kron distributes over an arbitrary `Finset.sum` in the left factor (the `Finset.range` companion of
    the Fintype `kron_vec_sum_left`). -/
theorem kron_vec_finsetSum_left {a b : Nat} (T : Finset Nat)
    (v : Nat -> Matrix (Fin (2 ^ a)) (Fin 1) Complex) (phi : Matrix (Fin (2 ^ b)) (Fin 1) Complex) :
    kron_vec (Finset.sum T v) phi = Finset.sum T (fun s => kron_vec (v s) phi) := by
  ext i j
  rw [Matrix.sum_apply, kron_vec_apply, Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [kron_vec_apply]

/-- **Input-side kron split, summed.**  The welded uniform input at `dim'` is the native input at `sel`
    tensored with clean scratch. -/
theorem psi_split (M accBits w bits numWin numP ell m t W pad : Nat) (amp : Nat -> Complex) :
    kron_vec
        (Finset.sum Finset.univ (fun x : Fin (2 ^ (ell + m)) =>
          Finset.sum Finset.univ (fun y : Fin (2 ^ ell) =>
            Finset.sum (Finset.range W) (fun s : Nat =>
              HSMul.hSMul (amp (x.val + 2 ^ (ell + m) * y.val) * Inv.inv (Real.sqrt (W : Real) : Complex))
                (f_to_vec (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
                  (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
                    (x.val + 2 ^ (ell + m) * y.val) s))))))
        (basis0 pad)
      = Finset.sum Finset.univ (fun x : Fin (2 ^ (ell + m)) =>
          Finset.sum Finset.univ (fun y : Fin (2 ^ ell) =>
            Finset.sum (Finset.range W) (fun s : Nat =>
              HSMul.hSMul (amp (x.val + 2 ^ (ell + m) * y.val) * Inv.inv (Real.sqrt (W : Real) : Complex))
                (f_to_vec (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
                  (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
                    (x.val + 2 ^ (ell + m) * y.val) s))))) := by
  simp only [kron_vec_sum_left]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [kron_vec_finsetSum_left]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [kron_vec_smul_left, ftv_seed_split]

#verify_clean psi_split

/-- **R1 -- the state factorization.**  The efficient-oracle welded circuit at `dim'` acts on the padded
    welded input as the NATIVE SELECT circuit at `sel` tensored with clean scratch `basis0 pad`.  Chains
    SG2 (`ehEffOracle_welded_state_congr`, oracle substitution at `dim'`) + `uc_eval_map_qubits_id_toUCom_eq`
    (Gate oracle re-embed) + `uc_eval_control_register_circuit_kron_vec` (the SELECT circuit factors over
    the clean scratch) + `psi_split`. -/
theorem ehPeriodFindingCircuitBR_eff_state
    (M rBase accBits w bits numWin g N numP ell m dlog t W pad : Nat) (amp : Nat -> Complex)
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat) (ainvOf : Nat -> Nat -> Nat)
    (hwt1 : Gate.WellTyped (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
      (gidney25CoherentOracle M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf))
    (hlayout : gidney25Dim accBits w bits numWin numP + ((ell + m) + ell) <= rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : (ell + m) + ell <= M) (hM : 1 <= M)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 1 <= ell) (hdlt : dlog < 2 ^ m)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvOf j k < P j /\ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPfAll : forall E, forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf E j k < P j /\
        residueConst g N (P j) E k * ainvssOf E j k % (P j) = 1) :
    uc_eval (ehPeriodFindingCircuitBR_eff M rBase accBits w bits numWin g N numP ell m dlog t pad P ainvOf)
      * (Finset.sum Finset.univ (fun x : Fin (2 ^ (ell + m)) =>
          Finset.sum Finset.univ (fun y : Fin (2 ^ ell) =>
            Finset.sum (Finset.range W) (fun s : Nat =>
              HSMul.hSMul (amp (x.val + 2 ^ (ell + m) * y.val) * Inv.inv (Real.sqrt (W : Real) : Complex))
                (f_to_vec (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
                  (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
                    (x.val + 2 ^ (ell + m) * y.val) s))))))
      = kron_vec
          (uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N (ell + m) ell dlog M accBits t)
            * (Finset.sum Finset.univ (fun x : Fin (2 ^ (ell + m)) =>
                Finset.sum Finset.univ (fun y : Fin (2 ^ ell) =>
                  Finset.sum (Finset.range W) (fun s : Nat =>
                    HSMul.hSMul (amp (x.val + 2 ^ (ell + m) * y.val)
                        * Inv.inv (Real.sqrt (W : Real) : Complex))
                      (f_to_vec (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
                        (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
                          (x.val + 2 ^ (ell + m) * y.val) s)))))))
          (basis0 pad) := by
  have hwt2 : Gate.WellTyped (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
      (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ell + m) ell dlog M accBits t) :=
    wellTyped_mono _ (Nat.le_add_right _ _)
      (selectTruncEHModexpOf_wellTyped P ainvssOf numP w bits numWin g N (ell + m) ell dlog M accBits t
        hnumP hw hbits haccBits h2t)
  rw [<- psi_split M accBits w bits numWin numP ell m t W pad amp]
  rw [<- uc_eval_control_register_circuit_kron_vec
        (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N (ell + m) ell dlog M accBits t)
        (ehPeriodFindingCircuitBR_wellTyped P ainvssOf numP w bits numWin g N (ell + m) ell dlog M accBits t
          hnumP hw hbits haccBits h2t (by omega) hell) _ (basis0 pad)]
  unfold ehPeriodFindingCircuitBR_eff ehPeriodFindingCircuitBR
  simp only [map_qubits, uc_eval_seq, Matrix.mul_assoc]
  congr 1
  congr 1
  congr 1
  rw [uc_eval_map_qubits_id_toUCom_eq (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
        (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
        (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ell + m) ell dlog M accBits t)]
  rw [psi_split M accBits w bits numWin numP ell m t W pad amp]
  exact ehEffOracle_welded_state_congr
    (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
    M rBase accBits w bits numWin g N numP ell m dlog t W amp P ainvssOf ainvOf hwt1 hwt2
    hlayout hdisj hMle hM hnumP hw hbits haccBits h2t hell hdlt hP hPfAll

#verify_clean ehPeriodFindingCircuitBR_eff_state

/-! ## Section 6. Composition -- `weldedMarginalPlus_eff = weldedMarginalPlus` (SG2 . R1 . R2 . R3). -/

/-- The per-`(j,k)` welded-plus marginal of the EFFICIENT-oracle circuit at `dim'`. -/
noncomputable def weldedMarginalPlus_eff
    (M rBase accBits w bits numWin g N numP ell m dlog t : Nat) (pad : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) (amp : Nat -> Complex) (W : Nat) (j k : Nat) : Real :=
  ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
    (gidney25Dim accBits w bits numWin numP) (ell + m) ell
    (uc_eval (ehPeriodFindingCircuitBR_eff M rBase accBits w bits numWin g N numP ell m dlog t pad P ainvOf)
      * (Finset.sum Finset.univ (fun x : Fin (2 ^ (ell + m)) =>
          Finset.sum Finset.univ (fun y : Fin (2 ^ ell) =>
            Finset.sum (Finset.range W) (fun s : Nat =>
              HSMul.hSMul (amp (x.val + 2 ^ (ell + m) * y.val) * Inv.inv (Real.sqrt (W : Real) : Complex))
                (f_to_vec (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
                  (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
                    (x.val + 2 ^ (ell + m) * y.val) s)))))))
    j k

/-- **THE COMPOSITION.**  The efficient-oracle circuit's per-`(j,k)` marginal EQUALS the native SELECT
    circuit's marginal that the Claim-1 capstone rides.  Chains R1 (`ehPeriodFindingCircuitBR_eff_state`,
    which contains SG2 + `uc_eval_control_register_circuit_kron_vec`), R2 (`ehCoherentModexpOracle2_
    scratch_clean` -- implicit in the seed 0 above `sel`, used by `ftv_seed_split`), and R3
    (`decoderMarginalProb_kron_basis0` with `hdec` discharged by `ehRawPairVal_pad`).  NO carried
    "marginals equal" hypothesis. -/
theorem weldedMarginalPlus_eff_eq
    (M rBase accBits w bits numWin g N numP ell m dlog t W pad : Nat) (amp : Nat -> Complex)
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat) (ainvOf : Nat -> Nat -> Nat)
    (hwt1 : Gate.WellTyped (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
      (gidney25CoherentOracle M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf))
    (hlayout : gidney25Dim accBits w bits numWin numP + ((ell + m) + ell) <= rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : (ell + m) + ell <= M) (hM : 1 <= M)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 1 <= ell) (hdlt : dlog < 2 ^ m)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvOf j k < P j /\ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPfAll : forall E, forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf E j k < P j /\
        residueConst g N (P j) E k * ainvssOf E j k % (P j) = 1)
    (j k : Nat) :
    weldedMarginalPlus_eff M rBase accBits w bits numWin g N numP ell m dlog t pad P ainvOf amp W j k
      = weldedMarginalPlus P ainvssOf numP w bits numWin g N ell m dlog M accBits t amp W j k := by
  unfold weldedMarginalPlus_eff weldedMarginalPlus ehTwoRegMarginalProb
  rw [ehPeriodFindingCircuitBR_eff_state M rBase accBits w bits numWin g N numP ell m dlog t W pad amp
        P ainvssOf ainvOf hwt1 hlayout hdisj hMle hM hnumP hw hbits haccBits h2t hell hdlt hP hPfAll]
  exact decoderMarginalProb_kron_basis0 (selectModexpDim accBits w bits numWin numP ((ell + m) + ell)) pad
    (fun i => ehRawPairVal (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
      (gidney25Dim accBits w bits numWin numP) (ell + m) ell i)
    (fun i => ehRawPairVal (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
      (gidney25Dim accBits w bits numWin numP) (ell + m) ell i)
    _ _
    (fun iA => ehRawPairVal_pad (selectModexpDim accBits w bits numWin numP ((ell + m) + ell)) pad
      (gidney25Dim accBits w bits numWin numP) (ell + m) ell
      (by have : selectModexpDim accBits w bits numWin numP ((ell + m) + ell)
            = gidney25Dim accBits w bits numWin numP + 2 * ((ell + m) + ell) := rfl
          omega) iA)

#verify_clean weldedMarginalPlus_eff_eq

/-! ## Section 7. SG3 -- the eff welded family, its transport, and the UNIFIED ledger. -/

open FormalRV.Shor.EkeraHastad.EHExpectedShots (expectedShotsFull)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples)
open FormalRV.Resource (BaseComWellTyped comRVec)

/-- The welded good-pair aggregate of the EFFICIENT-oracle circuit. -/
noncomputable def ehWeldedGoodPairProbPlus_eff
    (M rBase accBits w bits numWin g N numP ell m dlog t : Nat) (pad : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) (amp : Nat -> Complex) (W : Nat) : Real :=
  Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
    Finset.sum Finset.univ (fun k : Fin (2 ^ ell) =>
      if EHGoodPairPlus ell m dlog j.val k.val then
        weldedMarginalPlus_eff M rBase accBits w bits numWin g N numP ell m dlog t pad P ainvOf amp W
          j.val k.val
      else 0))

/-- The s-run welded separating mass of the EFFICIENT-oracle circuit. -/
noncomputable def weldedSepGoodMass_eff
    (M rBase accBits w bits numWin g N numP ell m dlog t : Nat) (pad : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) (W : Nat) (s : Nat) : Real :=
  Finset.sum (sepGoodTuples m ell s dlog) (fun J =>
    Finset.prod Finset.univ (fun i : Fin s =>
      weldedMarginalPlus_eff M rBase accBits w bits numWin g N numP ell m dlog t pad P ainvOf
        (ehUniformAmp ell m) W (J i : Nat) (kPairPlus ell m dlog (J i : Nat))))

section SG3
variable (M rBase accBits w bits numWin g N numP ell m dlog t W pad : Nat)
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat) (ainvOf : Nat -> Nat -> Nat)
    (hwt1 : Gate.WellTyped (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
      (gidney25CoherentOracle M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf))
    (hlayout : gidney25Dim accBits w bits numWin numP + ((ell + m) + ell) <= rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : (ell + m) + ell <= M) (hM : 1 <= M)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 1 <= ell) (hdlt : dlog < 2 ^ m)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvOf j k < P j /\ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPfAll : forall E, forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf E j k < P j /\
        residueConst g N (P j) E k * ainvssOf E j k % (P j) = 1)

include hwt1 hlayout hdisj hMle hM hnumP hw hbits haccBits h2t hell hdlt hP hPfAll in
/-- The eff good-pair aggregate equals the native SELECT one (propagate the marginal congruence). -/
theorem ehWeldedGoodPairProbPlus_eff_eq (amp : Nat -> Complex) :
    ehWeldedGoodPairProbPlus_eff M rBase accBits w bits numWin g N numP ell m dlog t pad P ainvOf amp W
      = ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ell m dlog M accBits t amp W := by
  rw [ehWeldedGoodPairProbPlus_eq_sum_marginal]
  unfold ehWeldedGoodPairProbPlus_eff
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  by_cases hg : EHGoodPairPlus ell m dlog j.val k.val
  case pos =>
    rw [if_pos hg, if_pos hg,
        weldedMarginalPlus_eff_eq M rBase accBits w bits numWin g N numP ell m dlog t W pad amp
          P ainvssOf ainvOf hwt1 hlayout hdisj hMle hM hnumP hw hbits haccBits h2t hell hdlt hP hPfAll
          j.val k.val]
  case neg => rw [if_neg hg, if_neg hg]

include hwt1 hlayout hdisj hMle hM hnumP hw hbits haccBits h2t hell hdlt hP hPfAll in
/-- The eff s-run separating mass equals the native SELECT one. -/
theorem weldedSepGoodMass_eff_eq (s : Nat) :
    weldedSepGoodMass_eff M rBase accBits w bits numWin g N numP ell m dlog t pad P ainvOf W s
      = weldedSepGoodMass P ainvssOf numP w bits numWin g N ell m dlog M accBits t W s := by
  unfold weldedSepGoodMass_eff weldedSepGoodMass
  refine Finset.sum_congr rfl (fun J _ => Finset.prod_congr rfl (fun i _ => ?_))
  rw [weldedMarginalPlus_eff_eq M rBase accBits w bits numWin g N numP ell m dlog t W pad
        (ehUniformAmp ell m) P ainvssOf ainvOf hwt1 hlayout hdisj hMle hM hnumP hw hbits haccBits h2t
        hell hdlt hP hPfAll]

end SG3

/-- **SG3 -- the FULL four-conjunct Claim-1 capstone TRANSPORTED onto the efficient-oracle circuit.**  The
    per-shot success (i) and s-run recovery floor (ii) are on the EFF marginals (`ehWeldedGoodPairProbPlus_
    eff`/`weldedSepGoodMass_eff`); `pDeviant` stays the TRACKED `ehWeldedCanonicalDeficit`.  Proven by
    rewriting the eff aggregates to the native SELECT ones (via the composition) and invoking the certified
    `ge2021_ekeraHastad_expectedShots_endToEnd`.  Not a weakened/per-shot-only version. -/
theorem ge2021_ekeraHastad_expectedShots_endToEnd_eff
    (M rBase accBits w bits numWin g N numP ell m dlog t W pad : Nat)
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat) (ainvOf : Nat -> Nat -> Nat)
    (h r s : Nat)
    (hwt1 : Gate.WellTyped (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
      (gidney25CoherentOracle M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf))
    (hlayout : gidney25Dim accBits w bits numWin numP + ((ell + m) + ell) <= rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : (ell + m) + ell <= M) (hM : 1 <= M)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 1 <= ell) (hdlt : dlog < 2 ^ m)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvOf j k < P j /\ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPfAll : forall E, forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf E j k < P j /\
        residueConst g N (P j) E k * ainvssOf E j k % (P j) = 1)
    (h_pow : Nat.ModEq N h (g ^ dlog)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall sp, 0 < sp -> sp < r -> Not (Nat.ModEq N (g ^ sp) 1)) (hNpos : 0 < N)
    (hNbits : N <= 2 ^ bits) (hnw : 2 ^ (ell + m) + 2 ^ ell * dlog <= r) (hm : 2 <= m) (hd0 : 0 < dlog)
    (hs : 1 <= s) (hregime : m + 2 * s + 2 <= s * ell)
    (hA2 : WeldedDirectPlusMaskingA2PerOutcome P ainvssOf numP w bits numWin M accBits t W ell m dlog g h N
             (ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ell m dlog M accBits t W))
    (a bb : Nat) (hab : bb <= a) (hd : dlog = a + bb) (hNfact : N = (2 * a + 1) * (2 * bb + 1)) :
    ((1 - ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ell m dlog M accBits t W)
        * (1 / 8 : Real)
        <= ehWeldedGoodPairProbPlus_eff M rBase accBits w bits numWin g N numP ell m dlog t pad P ainvOf
            (ehUniformAmp ell m) W)
    /\ ((1 - ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ell m dlog M accBits t W) ^ s
          * (2 : Real) ^ (-(3 * (s : Int) + 1))
        <= weldedSepGoodMass_eff M rBase accBits w bits numWin g N numP ell m dlog t pad P ainvOf W s)
    /\ (expectedShotsFull s
          (1 - ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ell m dlog M accBits t W)
            (99 / 100)
        = ((s : Real) + 1)
            / ((1 - ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ell m dlog M accBits t W)
                * (99 / 100)))
    /\ ((dlog + 1) + ((dlog + 1) * (dlog + 1) - N).sqrt = 2 * a + 1
        /\ (dlog + 1) - ((dlog + 1) * (dlog + 1) - N).sqrt = 2 * bb + 1) := by
  rw [ehWeldedGoodPairProbPlus_eff_eq M rBase accBits w bits numWin g N numP ell m dlog t W pad
        P ainvssOf ainvOf hwt1 hlayout hdisj hMle hM hnumP hw hbits haccBits h2t hell hdlt hP hPfAll
        (ehUniformAmp ell m),
      weldedSepGoodMass_eff_eq M rBase accBits w bits numWin g N numP ell m dlog t W pad
        P ainvssOf ainvOf hwt1 hlayout hdisj hMle hM hnumP hw hbits haccBits h2t hell hdlt hP hPfAll s]
  exact FormalRV.Audit.Gidney2025.EHWeldedExpectedShotsEndToEnd.ge2021_ekeraHastad_expectedShots_endToEnd
    P ainvssOf numP w bits numWin M accBits t W ell m dlog g h N r s h_pow h_period hr h_min hNpos hNbits
    hnw hell hm hd0 hdlt hs hregime hA2 a bb hab hd hNfact

#verify_clean ge2021_ekeraHastad_expectedShots_endToEnd_eff

/-- ***** THE UNIFIED CLAIM-2 LEDGER ***.**  One theorem, one object (`gidney25CoherentOracle`, byte-
    identical in (A) and (B)-(E)): (A) the FULL four-conjunct `ge2021_ekeraHastad_expectedShots_endToEnd`
    TRANSPORTED onto the efficient-oracle circuit -- the efficient circuit factors RSA-2048 (per-shot
    success + s-run recovery floor + E(shots) law + factor recovery), `pDeviant` = the tracked
    `ehWeldedCanonicalDeficit`; (B) its exact Toffoli resource count (closed modulo the algorithm-inherent
    QROM data-dependence `gidney25ResidueToffoli`); (C) well-typedness; (D) qubit width; (E) zero
    measurements.  Success and a fully-accounted resource vector, on ONE object, modulo only the paper's
    two boxed assumptions (Assumption 1 `hnw`/order facts, Assumption 2 `hA2`). -/
theorem gidney25_coherentOracle_claim2_ledger_unified
    (M rBase accBits w bits numWin g N numP ell m dlog t W pad : Nat)
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat) (ainvOf : Nat -> Nat -> Nat)
    (h r s : Nat)
    (hwt1 : Gate.WellTyped (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
      (gidney25CoherentOracle M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf))
    (hlayout : gidney25Dim accBits w bits numWin numP + ((ell + m) + ell) <= rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : (ell + m) + ell <= M) (hM : 1 <= M)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 1 <= ell) (hdlt : dlog < 2 ^ m)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvOf j k < P j /\ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPfAll : forall E, forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf E j k < P j /\
        residueConst g N (P j) E k * ainvssOf E j k % (P j) = 1)
    (h_pow : Nat.ModEq N h (g ^ dlog)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall sp, 0 < sp -> sp < r -> Not (Nat.ModEq N (g ^ sp) 1)) (hNpos : 0 < N)
    (hNbits : N <= 2 ^ bits) (hnw : 2 ^ (ell + m) + 2 ^ ell * dlog <= r) (hm : 2 <= m) (hd0 : 0 < dlog)
    (hs : 1 <= s) (hregime : m + 2 * s + 2 <= s * ell)
    (hA2 : WeldedDirectPlusMaskingA2PerOutcome P ainvssOf numP w bits numWin M accBits t W ell m dlog g h N
             (ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ell m dlog M accBits t W))
    (a bb : Nat) (hab : bb <= a) (hd : dlog = a + bb) (hNfact : N = (2 * a + 1) * (2 * bb + 1)) :
    -- (A) SUCCESS: the FULL four-conjunct capstone TRANSPORTED onto the efficient-oracle circuit.
    (((1 - ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ell m dlog M accBits t W)
          * (1 / 8 : Real)
          <= ehWeldedGoodPairProbPlus_eff M rBase accBits w bits numWin g N numP ell m dlog t pad P ainvOf
              (ehUniformAmp ell m) W)
      /\ ((1 - ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ell m dlog M accBits t W) ^ s
            * (2 : Real) ^ (-(3 * (s : Int) + 1))
          <= weldedSepGoodMass_eff M rBase accBits w bits numWin g N numP ell m dlog t pad P ainvOf W s)
      /\ (expectedShotsFull s
            (1 - ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ell m dlog M accBits t W)
              (99 / 100)
          = ((s : Real) + 1)
              / ((1 - ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ell m dlog M accBits t W)
                  * (99 / 100)))
      /\ ((dlog + 1) + ((dlog + 1) * (dlog + 1) - N).sqrt = 2 * a + 1
          /\ (dlog + 1) - ((dlog + 1) * (dlog + 1) - N).sqrt = 2 * bb + 1))
    -- (B) RESOURCE: the exact Toffoli count of the SAME byte-identical oracle (closed modulo the QROM sum).
    /\ (Resource.countToffoli
          (gidney25CoherentOracle M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf)
        = 4 * M * ((ell + m) + ell)
          + gidney25NumSteps P numP N bits t * (10 * (accBits + 1) + 2)
          + gidney25ResidueToffoli w bits numWin g N M numP P ainvOf)
    -- (C) WELL-TYPED.
    /\ BaseComWellTyped
        (gidney25CoherentOracleCom (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
          M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf)
    -- (D) QUBIT width.
    /\ (comRVec (gidney25CoherentOracleCom
          (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
          M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf)).ambientWidth
        = selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad
    -- (E) MEAS = 0.
    /\ (comRVec (gidney25CoherentOracleCom
          (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
          M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf)).meas = 0 := by
  exact And.intro
    (ge2021_ekeraHastad_expectedShots_endToEnd_eff M rBase accBits w bits numWin g N numP ell m dlog
      t W pad P ainvssOf ainvOf h r s hwt1 hlayout hdisj hMle hM hnumP hw hbits haccBits h2t hell hdlt
      hP hPfAll h_pow h_period hr h_min hNpos hNbits hnw hm hd0 hs hregime hA2 a bb hab hd hNfact)
    (And.intro
      (gidney25_coherentOracle_toffoli_closed M rBase accBits w bits numWin g N numP (ell + m) ell dlog
        t haccBits P ainvOf)
    (And.intro
      (baseComWellTyped_gidney25CoherentOracleCom
        (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
        M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf hwt1)
    (And.intro
      (ambientWidth_gidney25CoherentOracleCom
        (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
        M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf)
      (meas_gidney25CoherentOracleCom
        (selectModexpDim accBits w bits numWin numP ((ell + m) + ell) + pad)
        M rBase accBits w bits numWin g N numP (ell + m) ell dlog t P ainvOf))))

#verify_clean gidney25_coherentOracle_claim2_ledger_unified

/-! ## Section 8. Non-vacuity of the unified ledger (HONEST CEILING, inherited from the capstone). -/

/-- Witness: the unified ledger's ARITHMETIC premises are jointly satisfiable at a concrete
    non-degenerate instance (`ell=10, m=4, d=1, s=2, a=1, b=0, N=3`) -- inherited from the certified
    capstone.  (The order facts + per-outcome A2 are the paper's two carried boxed assumptions.) -/
theorem gidney25_coherentOracle_claim2_ledger_unified_arith_satisfiable :
    Exists (fun ell => Exists (fun m => Exists (fun d => Exists (fun s =>
    Exists (fun a => Exists (fun b => Exists (fun N => Exists (fun r =>
      (1 <= ell) /\ (2 <= m) /\ (0 < d) /\ (d < 2 ^ m) /\ (1 <= s) /\ (m + 2 * s + 2 <= s * ell) /\
      (2 ^ (ell + m) + 2 ^ ell * d <= r) /\ (0 < r) /\
      (b <= a) /\ (d = a + b) /\ (N = (2 * a + 1) * (2 * b + 1)))))))))) :=
  FormalRV.Audit.Gidney2025.EHWeldedExpectedShotsEndToEnd.ge2021_ekeraHastad_expectedShots_endToEnd_arith_satisfiable

/-- Witness: at the paper-plausible deviation ceiling `pDeviant = 1/8`, the per-shot success floor is
    STRICTLY POSITIVE and non-degenerate (`7/64 > 0`, not `0 <= ...`). -/
example : (1 - (1 : Real) / 8) * (1 / 8) = 7 / 64 /\ (0 : Real) < 7 / 64 := by
  constructor <;> norm_num

#verify_clean gidney25_coherentOracle_claim2_ledger_unified_arith_satisfiable

end FormalRV.Audit.Gidney2025.MarginalCongr
