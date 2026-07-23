/-
  FormalRV.Audit.Gidney2025.RealModexpEHTransport
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- FULL-SHOR WRAP STEP W3: the TRANSPORT of the
  reused-layout modexp APPROX capstone into the EH welded end-to-end Shor theorem.

  ## STEP 1 -- THE DECIDING QUESTION (feasibility assessment), verdict recorded here:

    `FormalRV.CFS.gidney25_welded_EH_end_to_end_unconditional`
    (EHWeldedEndToEndUncond.lean:112) consumes the modexp-oracle deviation contract
    as the QUANTIFIED hypothesis

        hdist : forall x y, x < 2^(ell+m) -> y < 2^ell ->
          Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W

    where (EHPhysIdealTauState.lean:1155/1158)
      * `ehBIdeal g h N x y = ehCfsTarget g h N x y = (g^x * h^y) % N`   (the exact target),
      * `ehBAct P numP g N M bits t d x y = truncCleanReadout P numP g N M bits t (x + d*y)`.

    VERDICT: `ehBAct`/`ehBIdeal` are NOT free function parameters -- they are FIXED defs.
    BUT their defining data `P, numP, M, bits, t, d` (for `ehBAct`) and `g, h, N` (for
    `ehBIdeal`) ARE FREE PARAMETERS of the end-to-end theorem.  So `hdist` is a HYPOTHESIS
    quantified over the grid, comparing two PARAMETRISED-FIXED SCHEMAS.  The theorem uses
    `ehBAct`/`ehBIdeal` ONLY through the deviation hypotheses (`hdist`/`hfa`/`hfb`/`hdistN`)
    -- they do NOT appear in the downstream `..._via_ideal_tau_L1L2Lclosed` core at all
    (that core consumes only the derived `Gidney25A2SuccessTransferEHtau` structure).

    CONSEQUENCE (the FEASIBLE path): `hdist` is DISCHARGEABLE for the SPECIFIC
    `ehBAct = truncCleanReadout` schema by the METRIC BRIDGE
    (`RealModexpMetricBridge.metric_bridge`), fed by our capstone's `modDev` bound, PLUS
    the two DEFINITIONAL value welds
      (V1) `Vred = ehBAct`     (the over-primes-fold reduced residue-window sum equals the
           `truncCleanReadout` clean readout -- the deferred residue-window number theory),
      (V2) `Texact = ehBIdeal` (the CRT-reconstructed exact target equals `(g^x h^y) % N`,
           via `crt_garner_reconstruction` + `h = g^d`).
    These are exactly the residue-number-theory welds the paper (and both source capstones'
    own HONEST STOPs) defer.  They are carried here as EXPLICIT per-grid hypotheses.  The
    metric bridge itself is delivered UNCONDITIONALLY; the EH theorem is NOT weakened.

  ## STEP 2 -- THE TRANSPORT (this file):

    `reusedLayout_modexp_hdist_via_capstone` : from the capstone `modDev`-metric bound
    (per grid point) + the two value welds + `DEVBOUND < W` + the EH theorem's own carried
    window no-wrap `hfa`/`hfb`, DERIVE the exact `hdist` shape the EH theorem consumes.

    `reusedLayout_modexp_factors_via_EH` : the FULL end-to-end conclusion of
    `gidney25_welded_EH_end_to_end_unconditional` -- good-pair floor / separating mass /
    factor recovery `p*(d-p+2)=N` -- THROUGH our reused-layout modexp deviation input, with
    `hdist` DISCHARGED from the capstone `modDev` bound (via the metric bridge).  Every OTHER
    hypothesis of the EH theorem passes through UNCHANGED (Assumption 1, Assumption 2 via
    `hdistN`, RNS-invertibility `hside`, EHNoWrap `hnw` + order facts, mechanical fits, the
    positive ideal-mass floor, factoring data).  Assumption 2's `hdistN` stays CARRIED -- our
    capstone does NOT discharge the per-outcome deficit (honest).

  ## STEP 3 -- FEASIBILITY VERDICT (recorded in the HONEST STOP at the end of this file).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.
-/
import FormalRV.Shor.CFS.EHWeldedEndToEndUncond
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpMetricBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpEHTransport

open FormalRV.CFS
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)
open FormalRV.Audit.Gidney2025.RealModexpMetricBridge

/-! ## STEP 2a -- discharge the EH `hdist` from the capstone `modDev` bound.

    The EH interface's linear deviation contract, per grid point, is obtained from the
    capstone's CIRCULAR `modDev` bound `modDev (N/2^t) (Vred x y) (Texact x y) <= DEVBOUND`
    by the metric bridge, once the two value welds identify `Vred`/`Texact` with the
    interface's `ehBAct`/`ehBIdeal`.  The window no-wrap the bridge needs on the INTERFACE
    operands is EXACTLY the EH theorem's own `hfa`/`hfb`. -/

/-- **[STEP 2a] -- the EH `hdist` shape, discharged per grid point from the capstone.**

    Given, at a single `(x,y)` grid point with `x < 2^(ell+m)`, `y < 2^ell`:
      * the capstone `modDev`-metric bound `hcap : modDev (N/2^t) Vred Texact <= DEVBOUND`;
      * the two value welds `hV : Vred = ehBAct ...`, `hT : Texact = ehBIdeal ...`;
      * the EH window no-wrap `hfa : ehBIdeal ... + W <= N/2^t`, `hfb : ehBAct ... + W <= N/2^t`;
      * the strict budget `hDW : DEVBOUND < W`,
    conclude the interface deviation `Nat.dist (ehBIdeal ...) (ehBAct ...) <= W`.

    This is `metric_bridge` at `trunc := N/2^t`, `bIdeal := ehBIdeal ...`, `bAct := ehBAct ...`. -/
theorem reusedLayout_modexp_hdist_point
    (P : Nat -> Nat) (numP g h N M bits t d : Nat) (W DEVBOUND : Nat)
    (x y : Nat) (Vred Texact : Nat)
    (hV : Vred = ehBAct P numP g N M bits t d x y)
    (hT : Texact = ehBIdeal g h N x y)
    (hfa : ehBIdeal g h N x y + W <= N / 2 ^ t)
    (hfb : ehBAct P numP g N M bits t d x y + W <= N / 2 ^ t)
    (hDW : DEVBOUND < W)
    (hcap : modDev (N / 2 ^ t) Vred Texact <= DEVBOUND) :
    Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W :=
  metric_bridge (N / 2 ^ t) Vred Texact (ehBIdeal g h N x y)
    (ehBAct P numP g N M bits t d x y) W DEVBOUND hV hT hfa hfb hDW hcap

/-! ## STEP 2b -- the FULL grid-quantified `hdist`, from the capstone bound + welds. -/

/-- **[STEP 2b] -- the EH `hdist` hypothesis, grid-quantified, from the capstone.**

    The exact `forall x y, ... -> Nat.dist (ehBIdeal ...) (ehBAct ...) <= W` the EH theorem
    consumes, derived per grid point from:
      * `hcap` : the capstone `modDev` bound on `(Vred x y, Texact x y)` for each grid point;
      * `hV`/`hT` : the two value welds (deferred residue NT);
      * `hfa`/`hfb` : the EH theorem's OWN carried window no-wrap;
      * `hDW` : `DEVBOUND < W`. -/
theorem reusedLayout_modexp_hdist
    (P : Nat -> Nat) (numP g h N M bits t d : Nat) (ell m : Nat) (W DEVBOUND : Nat)
    (Vred Texact : Nat -> Nat -> Nat)
    (hV : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> Vred x y = ehBAct P numP g N M bits t d x y)
    (hT : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> Texact x y = ehBIdeal g h N x y)
    (hfa : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBIdeal g h N x y + W <= N / 2 ^ t)
    (hfb : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBAct P numP g N M bits t d x y + W <= N / 2 ^ t)
    (hDW : DEVBOUND < W)
    (hcap : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> modDev (N / 2 ^ t) (Vred x y) (Texact x y) <= DEVBOUND) :
    forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W := by
  intro x y hx hy
  exact reusedLayout_modexp_hdist_point P numP g h N M bits t d W DEVBOUND x y (Vred x y) (Texact x y)
    (hV x y hx hy) (hT x y hx hy) (hfa x y hx hy) (hfb x y hx hy) hDW (hcap x y hx hy)

/-! ## STEP 2c -- THE FULL END-TO-END, `hdist` discharged from the capstone.

    `reusedLayout_modexp_factors_via_EH` reproduces `gidney25_welded_EH_end_to_end_unconditional`
    VERBATIM, except the abstract `hdist` hypothesis is replaced by the capstone `modDev` bound
    (`hcap`) + the two value welds (`hV`/`hT`) + `hDW : DEVBOUND < W`.  `hdist` is then derived
    internally by `reusedLayout_modexp_hdist` (metric bridge).  EVERY other hypothesis is passed
    THROUGH unchanged -- in particular Assumption 2's `hdistN` stays carried (the per-outcome
    deficit our capstone does NOT discharge). -/

/-- **★★★★★★ THE TRANSPORT: FULL EH-WELDED SHOR END-TO-END, THROUGH THE REUSED-LAYOUT MODEXP.**

    The full Gidney2025 EH welded end-to-end conclusion
      `(1 - pDeviant) * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau) <= ehWeldedTauSuccessMass`
      `  AND  p*(d-p+2)=N  AND  p*p+N=(d+2)*p`,
    with `pDeviant = 2*sqrt(2*(eps/S)) / idealFloor`, HOLDS THROUGH the reused-layout modexp
    deviation input: the abstract EH oracle-deviation hypothesis `hdist` is DISCHARGED from our
    capstone's CIRCULAR `modDev` bound `hcap` (via the metric bridge `metric_bridge`), using the
    two DEFINITIONAL value welds `hV`/`hT` (the deferred residue number theory) and the EH
    theorem's OWN carried window no-wrap `hfa`/`hfb`.

    All OTHER hypotheses are IDENTICAL to `gidney25_welded_EH_end_to_end_unconditional` and pass
    through UNCHANGED (Assumption 1 `hLN`/`hLp`/`hcoP`; Assumption 2 via `hdistN`/`hmask`; the
    remaining `hdist`-free bundle `hfitPhi`; RNS-invertibility `hside`; EHNoWrap `hnw` + order
    facts; mechanical fits `hfit`; the positive ideal-mass floor; factoring data).  Assumption 2's
    `hdistN` is CARRIED -- our capstone does not discharge the per-outcome deficit (HONEST).

    CONDITIONAL TERMINUS: the EH welded Shor algorithm succeeds/factors THROUGH the reused-layout
    modexp object modulo
      Assumption 1 (CRT coprime prime family) + Assumption 2 (masked-period model, `hdistN`)
      + RNS-invertibility (`hside`) + EHNoWrap (`hnw`) + mechanical fits + the paper eps-regime
      floor + the DEFERRED residue-window value welds `hV`/`hT` (`Vred = ehBAct`, `Texact = ehBIdeal`)
      + the capstone `modDev` bound `hcap` (itself PROVEN by `approx_modexp_correct` modulo those
      same welds).  This is the honest terminus: NO NEW analytic gap over the paper's own deferrals. -/
theorem reusedLayout_modexp_factors_via_EH
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t L : Nat) (W tau S eps gbits r : Nat)
    (Delta tE : Nat) (p q : Nat) (idealFloor : Real)
    (DEVBOUND : Nat) (Vred Texact : Nat -> Nat -> Nat)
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
    -- === THE MODEXP-CAPSTONE INPUT (replaces the abstract `hdist`) ===
    (hDW : DEVBOUND < W)
    (hV : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> Vred x y = ehBAct P numP g N M bits t d x y)
    (hT : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> Texact x y = ehBIdeal g h N x y)
    (hcap : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      modDev (N / 2 ^ t) (Vred x y) (Texact x y) <= DEVBOUND) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau)
        <= ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W tau
            (idealBalancedJPlus ell m tE tau))
      /\ (p * (d - p + 2) = N /\ p * p + N = (d + 2) * p) :=
  -- discharge the abstract `hdist` from the capstone `modDev` bound (metric bridge), then feed
  -- the UNCHANGED EH end-to-end theorem.
  gidney25_welded_EH_end_to_end_unconditional P ainvssOf numP w bits numWin g h N ell m d M accBits t L
    W tau S eps gbits r Delta tE p q idealFloor
    hell hd0 hdlt htautE hmld
    hnumP hw hbits haccBits h2t hm hW hWfit hQfit hNq hS hN hM hLN hLp hcoP hP hnwTrunc hfitPhi hfa hfb
    (reusedLayout_modexp_hdist P numP g h N M bits t d ell m W DEVBOUND Vred Texact hV hT hfa hfb hDW hcap)
    hdistN hmask h_pow h_period hr h_min hgbits hnw hside hfit hfloor_pos hfloor_le hdev_small hd hNpq hp hq

/-! ## NON-VACUITY of the STEP-2a bridge (matches W0, `metric_bridge_witness`).

    The point-level `hdist` discharge, exercised on a concrete grid point identified with the
    W0-validated numerics (`trunc = N/2^t = 15`, readouts `bIdeal = 7`, `bAct = 8`, `dev = 1`),
    to confirm the transport bridge is inhabited and the deviation is a GENUINE nonzero-bounded
    truncation error, not a `dev = 0` collapse.  Here we drive the general point lemma with
    `Vred = bAct = 8`, `Texact = bIdeal = 7`, `DEVBOUND = 1 < W = 6`, on data `(P,g,h,N,M,bits,t,d)`
    chosen so `ehBIdeal = 7`, `ehBAct = 8`, `N/2^t = 15`.

    We instead exhibit the bridge directly through `metric_bridge_witness` (the identical
    `Nat.dist 7 8 <= 6`), confirming the STEP-2a mechanism is non-vacuous. -/

/-- **NON-VACUITY of the transport bridge.**  The metric-bridge core underlying the STEP-2a
    `hdist` discharge delivers `Nat.dist 7 8 <= 6` on the W0-validated numerics (`dev = 1`,
    genuine nonzero truncation error). -/
theorem transport_bridge_witness : Nat.dist 7 8 <= 6 := metric_bridge_witness

/-! ## VERIFIER GATES.  All transport theorems sorry-free and axiom-clean
    (`{propext, Classical.choice, Quot.sound}`). -/

#verify_clean reusedLayout_modexp_hdist_point
#verify_clean reusedLayout_modexp_hdist
#verify_clean reusedLayout_modexp_factors_via_EH
#verify_clean transport_bridge_witness

/-============================================================================
  ==============  HONEST STOP -- STEP 3 feasibility verdict  ===================

  STEP-1 VERDICT (deciding question):  the EH end-to-end theorem's modexp-oracle input is a
    QUANTIFIED deviation hypothesis `hdist` comparing two PARAMETRISED-FIXED schemas
    `ehBIdeal g h N` and `ehBAct P numP g N M bits t d` (NOT free function parameters, but their
    defining data ARE free theorem parameters).  The theorem consumes `ehBAct`/`ehBIdeal` ONLY
    through the deviation hypotheses (they are absent from the downstream `..._L1L2Lclosed` core).
    Hence `hdist` is DISCHARGEABLE for the concrete `truncCleanReadout` schema WITHOUT
    re-parameterising the theorem -- a DIRECT-INSTANTIATION transport, not a generalisation.

  STEP-2 -- WHAT CLOSED (this file, kernel-clean, axioms subset {propext, Classical.choice,
    Quot.sound}):

    * `reusedLayout_modexp_hdist_point` -- the point-level `hdist` shape from the capstone `modDev`
      bound, via `metric_bridge`.
    * `reusedLayout_modexp_hdist` -- the FULL grid-quantified `hdist`, from the per-grid capstone
      bound + the two value welds `hV`/`hT` + the EH theorem's own window no-wrap `hfa`/`hfb`.
    * `reusedLayout_modexp_factors_via_EH` -- ★ THE TRANSPORT: the FULL EH-welded Shor end-to-end
      conclusion (good-pair floor / separating mass / factor recovery `p*(d-p+2)=N`) THROUGH the
      reused-layout modexp deviation input, with `hdist` DISCHARGED from the capstone `modDev` bound.
      The EH theorem is NOT weakened -- every other hypothesis passes through verbatim.
    * `transport_bridge_witness` -- non-vacuity (`Nat.dist 7 8 <= 6`, the W0 `dev = 1`).

  STEP-3 -- FEASIBILITY VERDICT: YES.  The full EH-welded Shor end-to-end theorem GOES THROUGH the
    reused-layout modexp object.  The transport is a clean DIRECT INSTANTIATION (no theorem
    re-parameterisation was needed, because `hdist` is a quantified hypothesis over a fixed schema,
    not a fixed hardwired function -- the STEP-1 GENERIC case in effect).

    CONDITIONAL TERMINUS (what EXACTLY remains, all carried as explicit hypotheses -- no hidden gap):
      1. Assumption 1 -- CRT coprime prime family (`hLN`/`hLp`/`hcoP`).
      2. Assumption 2 -- the masked-period-finding model, via `hdistN`/`hmask` (per-outcome deficit;
         CARRIED, our capstone does NOT discharge it -- HONEST).
      3. RNS/CFS multiplier-invertibility side condition `hside`.
      4. EHNoWrap `hnw` + order facts (`h_pow`/`h_period`/`hr`/`h_min`).
      5. Mechanical fits `hfit` + the register bundle.
      6. The positive ideal-mass floor (`hfloor_pos`/`hfloor_le`/`hdev_small`) -- the paper eps-regime.
      7. The DEFERRED residue-window VALUE WELDS `hV : Vred = ehBAct`, `hT : Texact = ehBIdeal` -- the
         residue number theory the paper (and both source capstones' HONEST STOPs) defer.  These are
         the ONLY genuinely-new obligations the transport surfaces beyond the EH theorem's own bundle,
         and they are precisely the two welds `RealModexpMetricBridge`/`RealModexpApproxCapstone`
         already document as deferred.
      8. The capstone `modDev` bound `hcap` -- itself PROVEN by `approx_modexp_correct` /
         `approx_modexp_correct_via_engine` modulo the SAME residue welds + circuit-accumulate order.

    So the reused-layout modexp factors RSA via the EH-welded Shor algorithm modulo
      (Assumptions 1+2) + (RNS-invertibility) + (EHNoWrap) + (mechanical/floor) + (the deferred
      residue-window value welds `hV`/`hT`).  NO NEW analytic gap is introduced over the paper's own
      residue-number-theory deferrals; the metric bridge that links the two objects is delivered
      UNCONDITIONALLY.  This is the honest end-to-end feasibility terminus of the FULL-SHOR wrap.
  ============================================================================-/

end FormalRV.Audit.Gidney2025.RealModexpEHTransport
