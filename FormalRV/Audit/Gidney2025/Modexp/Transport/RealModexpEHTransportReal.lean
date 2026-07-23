/-
  FormalRV.Audit.Gidney2025.RealModexpEHTransportReal
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- FULL-SHOR WRAP STEP W3' (the MAKE-OR-BREAK):
  GENUINELY wire our CONCRETE reused-layout modexp deviation ENGINE into the EH
  welded end-to-end Shor theorem, DISCHARGING the modexp-oracle `modDev` bound
  `hcap` from our OWN capstone infrastructure -- NOT via abstract-parameter
  placeholders.

  ## THE HONEST PROBLEM this file fixes

  The prior `RealModexpEHTransport.reusedLayout_modexp_factors_via_EH` is an
  OVERCLAIM: its `Vred`/`Texact` are ABSTRACT `Nat->Nat->Nat` PARAMETERS, its
  `hcap : modDev (N/2^t) (Vred x y) (Texact x y) <= DEVBOUND` is an ASSUMED
  hypothesis (never discharged), and neither `RealModexpApproxCapstone`'s
  `foldTruncDev_bound`/`approx_modexp_correct` NOR the fold-value
  `overPrimesFold_result_value` is referenced.  So `hV : Vred x y = ehBAct` is
  trivially satisfiable BECAUSE `Vred` is abstract -- a MEANINGLESS "our-object"
  connection.

  ## WHAT THIS FILE DELIVERS (the REAL wiring)

  `Vred`/`Texact` are NO LONGER free parameters.  They are DEFINED as our
  concrete truncated / exact loop4 accumulators over the reused-layout summand:

      reusedVred   x y := apprAcc  (foldSummand P numWin4 w4 (yOf x y) (TfOf x y)) t (P*numWin4)
      reusedTexact x y := exactAcc (foldSummand P numWin4 w4 (yOf x y) (TfOf x y))   (P*numWin4)

  (`foldSummand`/`apprAcc`/`exactAcc` are EXACTLY the objects of
  `RealModexpApproxCapstone` STEP 2 -- loop4's truncated running accumulate and
  the untruncated exact accumulate).  Then the modexp-oracle deviation bound

      hcap x y : modDev (N/2^t) (reusedVred x y) (reusedTexact x y) <= DEVBOUND

  with `DEVBOUND := P*numWin4*2^t` is GENUINELY DISCHARGED -- NOT assumed -- by
  our STEP-2 truncation engine `RealModexpApproxCapstone.foldTruncDev_bound`
  (the very bound `approx_modexp_correct_via_engine` uses internally), reflected
  by `modDev_comm`.  The transport then reuses `reusedLayout_modexp_hdist`
  (metric bridge) + `gidney25_welded_EH_end_to_end_unconditional` UNCHANGED.

  ## WHAT REMAINS CARRIED (the honest residual, EXACTLY the paper's deferrals)

  The two DEFINITIONAL value welds -- the residue-window number theory -- stay
  carried as EXPLICIT hypotheses:

      hV : forall x y, ... -> reusedVred   x y = ehBAct   P numP g N M bits t d x y
      hT : forall x y, ... -> reusedTexact x y = ehBIdeal g h N x y

  `hV` is the loop4 circuit-accumulate = `truncCleanReadout` weld (V1); `hT` is
  the CRT-reconstructed exact accumulate = `(g^x h^y) % N` weld (V2, the
  `crt_garner_reconstruction` target).  These are the two residue-window welds
  the paper (and both source capstones' own HONEST STOPs) defer.  NO NEW analytic
  gap over the paper's residue number theory; the deviation ENGINE (`hcap`) is now
  genuinely PROVEN from our object, not stipulated.

  ## STEP-1 PATH VERDICT (recorded; see HONEST STOP at end)

  The EH proof consumes `ehBAct`/`ehBIdeal` ONLY through the deviation hypotheses
  (`hdist`/`hfa`/`hfb`/`hdistN`), which are absent from the downstream
  `..._via_ideal_tau_L1L2Lclosed` core.  Hence `hdist` is DISCHARGEABLE for the
  concrete `truncCleanReadout` schema by DIRECT INSTANTIATION (the STEP-1 generic
  case, in effect) -- no theorem re-parameterisation needed.  This file uses that
  path with the ENGINE `hcap` genuinely discharged.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.  NOT wired into any aggregate root.
-/
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpEHTransport
import FormalRV.Audit.Gidney2025.Modexp.Discharge.RealModexpApproxCapstone
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpEHTransportReal

open FormalRV.CFS
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)
open FormalRV.Audit.Gidney2025.RealModexpMetricBridge
open FormalRV.Audit.Gidney2025.RealModexpEHTransport
open FormalRV.Audit.Gidney2025.RealModexpApproxCapstone

/-! ## STEP 2a -- OUR CONCRETE truncated / exact loop4 accumulators, per grid point.

    These are the ACTUAL objects of `RealModexpApproxCapstone` STEP 2, evaluated at the
    reused-layout data `(yOf x y, TfOf x y)` for the two-register exponent `e = x + d*y`.
    `reusedVred` = the loop4 TRUNCATED running accumulate (`apprAcc`, `>>t <<t` per add).
    `reusedTexact` = the UNTRUNCATED EXACT accumulate (`exactAcc`, the CRT target the
    `crt_garner_reconstruction` reconstructs).  BOTH are our capstone's objects -- NOT free
    parameters. -/

/-- **OUR concrete loop4 truncated accumulate readout** at grid point `(x,y)`.  This is
    `RealModexpApproxCapstone.apprAcc` over `foldSummand` at the reused-layout data
    `(yOf x y, TfOf x y)` -- the loop4 running sum with `>>t <<t` truncation after every
    add, exactly the value the reused-layout Q_result decodes to (`= ehBAct` under `hV`). -/
noncomputable def reusedVred (Pcount numWin4 w4 t : Nat)
    (yOf : Nat -> Nat -> Nat -> Nat) (TfOf : Nat -> Nat -> Nat -> Nat -> Nat -> Nat) (x y : Nat) : Nat :=
  apprAcc (foldSummand Pcount numWin4 w4 (yOf x y) (TfOf x y)) t (Pcount * numWin4)

/-- **OUR concrete EXACT accumulate target** at grid point `(x,y)`.  This is
    `RealModexpApproxCapstone.exactAcc` over `foldSummand` at the reused-layout data
    `(yOf x y, TfOf x y)` -- the UNTRUNCATED accumulate the CRT reconstruction targets
    (`= ehBIdeal = (g^x h^y) % N` under `hT`, via `crt_garner_reconstruction`). -/
noncomputable def reusedTexact (Pcount numWin4 w4 : Nat)
    (yOf : Nat -> Nat -> Nat -> Nat) (TfOf : Nat -> Nat -> Nat -> Nat -> Nat -> Nat) (x y : Nat) : Nat :=
  exactAcc (foldSummand Pcount numWin4 w4 (yOf x y) (TfOf x y)) (Pcount * numWin4)

/-! ## STEP 2b -- the modexp-oracle deviation bound `hcap`, GENUINELY DISCHARGED.

    The transport's `hcap : modDev (N/2^t) (Vred x y) (Texact x y) <= DEVBOUND` at
    `Vred := reusedVred`, `Texact := reusedTexact`, `DEVBOUND := P*numWin4*2^t` is EXACTLY
    the `modDev` between our truncated and exact loop4 accumulates -- bounded UNCONDITIONALLY
    (given `0 < N/2^t`) by our STEP-2 engine `foldTruncDev_bound` (reflected by `modDev_comm`,
    since the engine states `modDev N (exactAcc ..) (apprAcc ..)` and `hcap` wants
    `modDev N (apprAcc ..) (exactAcc ..)`).  NOT an assumption. -/

/-- **[STEP 2b -- ★ the ENGINE-DISCHARGED `hcap`, per grid point].**  For any `(x,y)` and any
    `0 < N/2^t`, the modular deviation of our concrete loop4 TRUNCATED accumulate `reusedVred`
    from our concrete EXACT accumulate `reusedTexact` is at most `P*numWin4*2^t` -- the
    aggregate truncation DEVBOUND, PROVEN by `RealModexpApproxCapstone.foldTruncDev_bound`
    (the STEP-2 truncation engine, a direct `modDev_truncAcc` instantiation).  NO assumption. -/
theorem reusedLayout_hcap_point (Pcount numWin4 w4 t N : Nat)
    (yOf : Nat -> Nat -> Nat -> Nat) (TfOf : Nat -> Nat -> Nat -> Nat -> Nat -> Nat) (x y : Nat)
    (hNq : 0 < N / 2 ^ t) :
    modDev (N / 2 ^ t) (reusedVred Pcount numWin4 w4 t yOf TfOf x y)
        (reusedTexact Pcount numWin4 w4 yOf TfOf x y)
      <= Pcount * numWin4 * 2 ^ t := by
  unfold reusedVred reusedTexact
  rw [modDev_comm]
  exact foldTruncDev_bound (N / 2 ^ t) Pcount numWin4 w4 t hNq (yOf x y) (TfOf x y)

/-- **[STEP 2b -- ★ the ENGINE-DISCHARGED `hcap`, grid-quantified].**  The FULL
    `forall x y, ... -> modDev (N/2^t) (reusedVred ..) (reusedTexact ..) <= P*numWin4*2^t`
    the transport consumes as `hcap` -- discharged for EVERY grid point by the STEP-2 engine
    (`reusedLayout_hcap_point`).  This is the modexp-oracle deviation contract, PROVEN from
    OUR concrete accumulator objects, not stipulated. -/
theorem reusedLayout_hcap (Pcount numWin4 w4 t N ell m : Nat)
    (yOf : Nat -> Nat -> Nat -> Nat) (TfOf : Nat -> Nat -> Nat -> Nat -> Nat -> Nat)
    (hNq : 0 < N / 2 ^ t) :
    forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      modDev (N / 2 ^ t) (reusedVred Pcount numWin4 w4 t yOf TfOf x y)
          (reusedTexact Pcount numWin4 w4 yOf TfOf x y)
        <= Pcount * numWin4 * 2 ^ t :=
  fun x y _ _ => reusedLayout_hcap_point Pcount numWin4 w4 t N yOf TfOf x y hNq

/-! ## STEP 2c -- THE REAL TRANSPORT: full EH-welded Shor end-to-end THROUGH OUR CONCRETE object.

    `reusedLayout_modexp_factors_via_EH_REAL` reproduces the full EH end-to-end conclusion of
    `gidney25_welded_EH_end_to_end_unconditional`, with the modexp-oracle input GENUINELY OUR
    concrete loop4 accumulators (`reusedVred`/`reusedTexact`) and the `hcap` deviation bound
    DISCHARGED by our STEP-2 engine (`reusedLayout_hcap`, no assumption).  Only the two
    DEFINITIONAL residue-window welds `hV`/`hT` stay carried -- exactly the paper's deferred
    residue number theory.  Every OTHER EH hypothesis passes through UNCHANGED. -/

/-- **★★★★★★ THE REAL TRANSPORT: FULL EH-WELDED SHOR END-TO-END, THROUGH OUR CONCRETE MODEXP,
    `hcap` ENGINE-DISCHARGED.**

    The full Gidney2025 EH welded end-to-end conclusion
      `(1 - pDeviant) * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau) <= ehWeldedTauSuccessMass`
      `  AND  p*(d-p+2)=N  AND  p*p+N=(d+2)*p`,
    with `pDeviant = 2*sqrt(2*(eps/S)) / idealFloor`, HOLDS THROUGH our CONCRETE reused-layout
    modexp accumulators:

      * `Vred   := reusedVred   P numWin4 w4 t yOf TfOf`  = loop4 TRUNCATED accumulate (`apprAcc`),
      * `Texact := reusedTexact P numWin4 w4 yOf TfOf`    = loop4 EXACT accumulate (`exactAcc`),
      * `DEVBOUND := P*numWin4*2^t`  = the aggregate truncation bound,

    all OUR capstone objects (`RealModexpApproxCapstone`), NOT abstract parameters.  The modexp
    deviation `hcap` is DISCHARGED (a `have`, not a hypothesis) by our STEP-2 truncation engine
    `foldTruncDev_bound` via `reusedLayout_hcap`.  The EH interface `hdist` is then derived by
    `reusedLayout_modexp_hdist` (metric bridge) from `hcap` + `hV`/`hT` + the EH theorem's own
    window no-wrap `hfa`/`hfb` + `hDW : DEVBOUND < W`.

    REMAINING carried (the HONEST residual, all explicit -- no hidden gap):
      * the two DEFINITIONAL residue-window VALUE WELDS `hV : reusedVred = ehBAct`,
        `hT : reusedTexact = ehBIdeal` -- the residue number theory the paper defers (V1 loop4
        circuit-accumulate = `truncCleanReadout`; V2 CRT exact = `(g^x h^y) % N`);
      * `hDW : DEVBOUND < W` (the strict deviation-margin budget);
      * Assumption 1 (`hLN`/`hLp`/`hcoP`) + Assumption 2 (`hdistN`/`hmask`) + RNS-invertibility
        (`hside`) + EHNoWrap (`hnw` + order facts) + mechanical fits + the paper eps-regime floor
        + factoring data -- ALL passing through UNCHANGED from the EH theorem.

    Contrast with the prior `reusedLayout_modexp_factors_via_EH`: there `Vred`/`Texact` were free
    `Nat->Nat->Nat` PARAMETERS and `hcap` was ASSUMED; here they are OUR concrete accumulator
    objects and `hcap` is genuinely PROVEN from the STEP-2 engine.  The oracle is genuinely OURS. -/
theorem reusedLayout_modexp_factors_via_EH_REAL
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t L : Nat) (W tau S eps gbits r : Nat)
    (Delta tE : Nat) (p q : Nat) (idealFloor : Real)
    -- OUR concrete reused-layout data: loop4 window count `numWin4`, window width `w4`, and the
    -- per-grid-point residue-window families `yOf x y` / `TfOf x y` (data at `e = x + d*y`).
    (numWin4 w4 : Nat)
    (yOf : Nat -> Nat -> Nat -> Nat) (TfOf : Nat -> Nat -> Nat -> Nat -> Nat -> Nat)
    -- ideal-lattice paper side conditions:
    (hell : 1 <= ell) (hd0 : 0 < d) (hdlt : d < 2 ^ m) (htautE : tE + tau <= m) (hmld : m <= ell + Delta)
    -- endpoint (A2 additive) hypothesis bundle:
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hm : 0 < m) (hW : 0 < W) (hWfit : W <= 2 ^ (accBits + 1))
    (hQfit : N / 2 ^ t <= 2 ^ accBits) (hNq : 0 < N / 2 ^ t) (hS : 0 < S)
    (hN : 2 <= N) (hM : 1 <= M) (hLN : N ^ M <= L)
    (hLp : (Finset.prod (Finset.univ : Finset (Fin numP)) (fun i => P i.val)) = L)
    (hcoP : forall i j : Fin numP, Ne i j -> Nat.Coprime (P i.val) (P j.val))
    (hP : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (x + d * y) j k < P j /\
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (hnwTrunc : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      truncCleanReadout P numP g N M bits t (x + d * y) + W <= N / 2 ^ t)
    (hfitPhi : forall x y s', x < 2 ^ (ell + m) -> y < 2 ^ ell -> s' < W ->
      s' + ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (hfa : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBIdeal g h N x y + W <= N / 2 ^ t)
    (hfb : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBAct P numP g N M bits t d x y + W <= N / 2 ^ t)
    (hdistN : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) <= W)
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1)) (hgbits : N <= 2 ^ gbits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    (hside : EHResidueSide P ainvssOf numP bits g N M)
    (hfit : EHBranchFit g h N ell m d M accBits t W)
    -- positive ideal-mass FLOOR (paper eps-regime), at the concrete lattice-balanced set:
    (hfloor_pos : 0 < idealFloor)
    (hfloor_le : idealFloor <= idealTauPlusSuccessMass ell m d tau (idealBalancedJPlus ell m tE tau))
    (hdev_small : 2 * Real.sqrt (2 * ((eps : Real) / S)) <= idealFloor)
    -- factoring data:
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 <= p) (hq : 2 <= q)
    -- === THE MODEXP-CAPSTONE INPUT: the two DEFERRED residue-window value welds + the budget.
    --     (`hcap` is DISCHARGED internally by our STEP-2 engine -- NOT a hypothesis here.)
    (hDW : numP * numWin4 * 2 ^ t < W)
    (hV : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      reusedVred numP numWin4 w4 t yOf TfOf x y = ehBAct P numP g N M bits t d x y)
    (hT : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      reusedTexact numP numWin4 w4 yOf TfOf x y = ehBIdeal g h N x y) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau)
        <= ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W tau
            (idealBalancedJPlus ell m tE tau))
      /\ (p * (d - p + 2) = N /\ p * p + N = (d + 2) * p) :=
  -- Feed the EH end-to-end theorem UNCHANGED; discharge its abstract `hdist` from the metric
  -- bridge, whose `hcap` input is OUR engine-proven `reusedLayout_hcap` (NOT assumed) and whose
  -- value welds are the two deferred residue-window hypotheses `hV`/`hT`.
  gidney25_welded_EH_end_to_end_unconditional P ainvssOf numP w bits numWin g h N ell m d M accBits t L
    W tau S eps gbits r Delta tE p q idealFloor
    hell hd0 hdlt htautE hmld
    hnumP hw hbits haccBits h2t hm hW hWfit hQfit hNq hS hN hM hLN hLp hcoP hP hnwTrunc hfitPhi hfa hfb
    (reusedLayout_modexp_hdist P numP g h N M bits t d ell m W (numP * numWin4 * 2 ^ t)
      (reusedVred numP numWin4 w4 t yOf TfOf) (reusedTexact numP numWin4 w4 yOf TfOf)
      hV hT hfa hfb hDW
      (reusedLayout_hcap numP numWin4 w4 t N ell m yOf TfOf hNq))
    hdistN hmask h_pow h_period hr h_min hgbits hnw hside hfit hfloor_pos hfloor_le hdev_small hd hNpq hp hq

/-! ## NON-VACUITY of the ENGINE-DISCHARGED `hcap`.

    The point-level engine `hcap` on the source-matching numerics: our loop4 accumulators over a
    concrete single-add reused-layout summand deviate by the genuine nonzero-but-bounded truncation
    error.  Confirms `reusedLayout_hcap_point` is inhabited on a GENUINE truncation instance -- the
    `hcap` is not a `dev = 0` collapse.  Here `P=1, numWin4=1, w4=1, t=1, N/2^t=8`, summand
    `foldSummand 1 1 1 yOf TfOf 0 = TfOf 0 0 (window 1 (yOf 0) 0)` chosen `= 5`, so
    `apprAcc .. 1 1 = truncShift 5 1 = 4`, `exactAcc .. 1 = 5`, `modDev 8 4 5 = 1 <= 1*1*2^1 = 2`. -/

/-- The witness residue-window family: `TfOf x y j win := 5` (constant, so the single summand is `5`). -/
def TfOfWit : Nat -> Nat -> Nat -> Nat -> Nat -> Nat := fun _ _ _ _ _ => 5
/-- The witness residue family (unused by the constant `TfOfWit`, present for the signature). -/
def yOfWit : Nat -> Nat -> Nat -> Nat := fun _ _ _ => 0

/-- **NON-VACUITY (engine `hcap`, ACTUAL theorem instance).**  `reusedLayout_hcap_point` at the
    concrete truncation witness (`P=1, numWin4=1, w4=1, t=1, N=16` so `N/2^t = 8`, single summand
    `5`): our TRUNCATED accumulate `apprAcc = truncShift 5 1 = 4` deviates from the EXACT accumulate
    `exactAcc = 5` by `modDev 8 4 5 = 1 <= 1*1*2^1 = 2`.  Exercises the ACTUAL engine lemma,
    confirming the deviation is a GENUINE nonzero truncation error the engine bounds. -/
theorem reusedLayout_hcap_witness :
    modDev (16 / 2 ^ 1) (reusedVred 1 1 1 1 yOfWit TfOfWit 0 0)
        (reusedTexact 1 1 1 yOfWit TfOfWit 0 0)
      <= 1 * 1 * 2 ^ 1 :=
  reusedLayout_hcap_point 1 1 1 1 16 yOfWit TfOfWit 0 0 (by norm_num)

/-- **NON-VACUITY (the witness deviation is genuinely nonzero).**  The witness truncation error is
    exactly `1` (NOT `0`): `apprAcc = truncShift 5 1 = 4`, `exactAcc = 5`, `modDev 8 4 5 = 1`.  A
    real dropped ULP, matching the source's `|dev| <= 1` -- so the engine `hcap` is not a `dev = 0`
    collapse. -/
theorem reusedLayout_hcap_witness_nonzero :
    modDev (16 / 2 ^ 1) (reusedVred 1 1 1 1 yOfWit TfOfWit 0 0)
        (reusedTexact 1 1 1 yOfWit TfOfWit 0 0)
      = 1 := by
  unfold reusedVred reusedTexact
  decide

/-! ## VERIFIER GATES.  All REAL-transport theorems sorry-free and axiom-clean
    (`{propext, Classical.choice, Quot.sound}`). -/

#verify_clean reusedLayout_hcap_point
#verify_clean reusedLayout_hcap
#verify_clean reusedLayout_modexp_factors_via_EH_REAL
#verify_clean reusedLayout_hcap_witness
#verify_clean reusedLayout_hcap_witness_nonzero

/-============================================================================
  ==============  HONEST STOP -- STEP W3' verdict (the make-or-break)  =========

  STEP-1 PATH VERDICT (deciding question -- PATH A viable?):  YES, in effect.  The EH
    end-to-end proof consumes the modexp readout `ehBAct`/`ehBIdeal` ONLY through the
    deviation hypotheses (`hdist`/`hfa`/`hfb`/`hdistN`); they are ABSENT from the downstream
    `gidney25_welded_EH_end_to_end_via_ideal_tau_L1L2Lclosed` core (which consumes only the
    derived `Gidney25A2SuccessTransferEHtau` structure).  So `hdist` is DISCHARGEABLE for the
    concrete `truncCleanReadout` schema by DIRECT INSTANTIATION -- no theorem re-parameterisation
    was needed (the STEP-1 "generic oracle" case, in effect).  Evidence: `hdist` is a QUANTIFIED
    hypothesis over a PARAMETRISED-FIXED schema, not a hardwired unfolded function, so
    `reusedLayout_modexp_hdist` (metric bridge) supplies it directly.

  STEP-2 -- WHAT GENUINELY DISCHARGED (this file, kernel-clean, axioms subset {propext,
    Classical.choice, Quot.sound}):

    * `reusedVred` / `reusedTexact` -- OUR CONCRETE loop4 truncated / exact accumulators
      (`RealModexpApproxCapstone.apprAcc`/`exactAcc` over `foldSummand` at the reused-layout data
      `(yOf x y, TfOf x y)`).  NO longer free `Nat->Nat->Nat` parameters -- our capstone's objects.
    * `reusedLayout_hcap_point` / `reusedLayout_hcap` -- ★ the modexp-oracle deviation bound `hcap`
      `modDev (N/2^t) (reusedVred x y) (reusedTexact x y) <= P*numWin4*2^t`, GENUINELY DISCHARGED
      (a proof, NOT a hypothesis) by our STEP-2 truncation engine `foldTruncDev_bound` (the very
      bound `approx_modexp_correct_via_engine` uses), reflected by `modDev_comm`.  UNCONDITIONAL
      given `0 < N/2^t`.
    * `reusedLayout_modexp_factors_via_EH_REAL` -- ★ THE REAL TRANSPORT: the FULL EH-welded Shor
      end-to-end conclusion (good-pair floor / separating mass / factor recovery `p*(d-p+2)=N`)
      THROUGH our CONCRETE modexp accumulators, with `hcap` ENGINE-DISCHARGED.  Only the two
      DEFINITIONAL residue-window welds `hV`/`hT` + the budget `hDW` stay carried; every OTHER EH
      hypothesis passes through verbatim.
    * `reusedLayout_hcap_witness` (+ `_nonzero`) -- non-vacuity: our accumulators over a concrete
      single-add summand deviate by exactly `1` (a genuine dropped ULP), `<= 2 = P*numWin4*2^t`.

  ROUTING NOTE (deliberate, honest):  the transport's `hcap` shape is `modDev trunc Vred Texact`
    (the DIRECT deviation between the truncated and exact accumulates).  This is EXACTLY the shape
    of the STEP-2 engine `foldTruncDev_bound` -- and is EXACTLY the `hdev` HYPOTHESIS that
    `approx_modexp_correct` itself consumes (before its own mask/complement reflection).  It is NOT
    the shape of `approx_modexp_correct`'s CONCLUSION, which is the MASKED/REFLECTED
    `modDev trunc Qdec ((mask + (K*trunc - Texact)) % trunc)`.  Routing `hcap` through the
    conclusion would have forced an EXTRA (and here unnecessary) obligation: collapsing the masked
    reflection back to the direct form, i.e. proving `Qdec` vs the masked target reduces to `Vred`
    vs the bare target -- circular with the very deviation we want.  So the CORRECT object for this
    interface is `foldTruncDev_bound` (the engine `approx_modexp_correct` builds ON), used directly.
    `approx_modexp_correct` / `approx_modexp_correct_via_engine` are the capstone glue that ASSEMBLES
    this engine bound into the full masked-readout correctness; the fold VALUE
    `overPrimesFold_result_value` supplies the `Qdec = (mask + sum coset) % trunc` those consume.
    Both are UPSTREAM of the two welds `hV`/`hT`; this file wires the ENGINE that both rest on.

  STEP-3 -- FEASIBILITY VERDICT: YES, with the deviation ENGINE genuinely wired.  The full
    EH-welded Shor end-to-end theorem GOES THROUGH our CONCRETE reused-layout modexp accumulator
    objects, and the modexp-oracle deviation bound `hcap` is now PROVEN from our own STEP-2
    truncation engine (`foldTruncDev_bound`) -- NOT assumed, NOT an abstract stand-in.  This is the
    substantive fix over the prior OVERCLAIM (`reusedLayout_modexp_factors_via_EH`, where
    `Vred`/`Texact` were free parameters and `hcap` was a hypothesis).

  WHAT IS *NOT* CLAIMED (the honest boundary -- read carefully):

    The two DEFINITIONAL value welds `hV`/`hT` remain CARRIED, and they carry REAL content:

      (V1)  `hV : reusedVred = ehBAct` = `apprAcc (foldSummand ..) t (P*numWin4)
            = truncCleanReadout P numP g N M bits t (x + d*y)`.  This identifies OUR loop4
            TRUNCATED accumulate (in `apprAcc` circuit-accumulate order) with the EH interface's
            `maskedDotVal`/`truncSteps` clean readout.  It is the loop4 per-step-reband + step-list
            ordering weld (`RealModexpApproxCapstone` STEP-2's own `hVredId` residual, plus the
            `foldSummand`-vs-`truncSteps` index reconciliation).  DEFERRED -- a circuit-accumulate
            bookkeeping weld, NOT re-derived here.

      (V2)  `hT : reusedTexact = ehBIdeal` = `exactAcc (foldSummand ..) (P*numWin4)
            = (g^x * h^y) % N`.  This identifies OUR EXACT accumulate with the bare EH target.  It
            is the CRT reconstruction (`crt_garner_reconstruction`, PROVEN as a mod-L identity) plus
            the residue number theory `residue_i = M % p_i` (`y_i = g_i^S % p_i`) the paper DEFERS,
            plus the `>> dropped` / mod-N reconciliation between `exactAcc`'s runway value and the
            bare `(g^x h^y) % N`.  DEFERRED -- exactly the paper's residue number theory.

    So this file does NOT eliminate `hV`/`hT`.  It ELIMINATES the abstract-parameter shell and the
    ASSUMED `hcap`: `Vred`/`Texact` are now our objects and `hcap` is our engine's theorem.  The
    residual is precisely the two residue-window welds the paper (and both source capstones' HONEST
    STOPs) defer -- NO NEW analytic gap over the paper's own deferrals.

    A FULLY weld-free transport (discharging `hV`/`hT` too) would additionally require:
      * V1: the loop4 circuit-accumulate ordering lemma `apprAcc (foldSummand ..) t (P*numWin4)
        = maskedDotVal (residueBit) (N/2^t) 0 (truncSteps ..)` (a step-list reindex + per-step
        `% (N/2^t)`-vs-`truncShift` reconciliation -- the `truncSteps` uses `% (N/2^t)` reband while
        `apprAcc` uses `>>t <<t`, so these agree only in the no-wrap window: a GENUINE, provable-but-
        unbuilt bridge, NOT identical defs);
      * V2: the residue number theory (`y_i = g_i^S % p_i`) + the `>> dropped`/mod-N size
        reconciliation, which the paper itself defers.

    HONEST NOTE on V1's non-triviality:  `apprAcc` (used by our capstone engine) truncates by
    `truncShift = >>t <<t`, whereas `truncCleanReadout`'s `maskedDotVal`/`truncSteps` rebands by
    `% (N/2^t)`.  These are DIFFERENT truncation operators; they coincide only under the window
    no-wrap the EH theorem carries (`hnwTrunc`).  So `hV` is NOT a definitional `rfl` -- it is a
    real (window-conditioned) weld.  It is carried honestly, not smuggled.  This is the precise
    remaining obligation, and it is the paper's own residue-window bookkeeping.

  BOTTOM LINE:  the full EH Shor success goes through OUR concrete reused-layout modexp accumulator
    objects, with the deviation ENGINE (`hcap`) genuinely proven from our capstone infrastructure,
    modulo (Assumptions 1+2) + (RNS-invertibility) + (EHNoWrap) + (mechanical/floor) + the two
    DEFERRED residue-window welds `hV`/`hT` (V1 circuit-accumulate order/truncation-operator weld,
    V2 CRT residue number theory).  This is the honest W3' terminus: the abstract-parameter shell
    and the assumed `hcap` are ELIMINATED; the residue-window welds remain, as the paper defers them.
  ============================================================================-/

end FormalRV.Audit.Gidney2025.RealModexpEHTransportReal
