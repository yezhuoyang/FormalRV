/-
  FormalRV.Shor.CFS.EHWeldedEndToEndUncond -- WIRE the proven A2 additive endpoint into the
  Gidney2025 EH end-to-end capstone, DISCHARGING the `Gidney25A2SuccessTransferEHtau` assumption.

  The end-to-end `gidney25_welded_EH_end_to_end_via_ideal_tau` (and its L1/L2-closed variants) consumes an
  `hA2 : Gidney25A2SuccessTransferEHtau ... pDeviant` structure carrying the multiplicative transfer
  `(1 - pDeviant) * idealTauPlusSuccessMass <= ehWeldedTauSuccessMass`.  Previously this was RE-ASSUMED.

  Here we DERIVE that structure from the ADDITIVE endpoint
  `ehPhiUnit_A2_transfer_unconditional : idealTauPlusSuccessMass - 2*sqrt(2*(eps/S)) <= ehWeldedTauSuccessMass`
  (unconditional modulo Assumption 1 + Assumption 2 + RNS-invertibility + EHNoWrap + mechanical fits),
  via the ADDITIVE->MULTIPLICATIVE floor bridge `Gidney25A2SuccessTransferEHtau_of_additive_sqrt`
  (which routes through the pure algebra `mul_transfer_of_additive_floor`), taking `delta := eps/S`,
  `dev := 2*sqrt(2*(eps/S))`, `pDeviant := dev/idealFloor`.

  RESULT: `gidney25_welded_EH_end_to_end_unconditional` -- the full end-to-end conclusion
  `(1 - pDeviant) * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau) <= ehWeldedTauSuccessMass  AND  factoring`,
  with `hA2` DISCHARGED (no `Gidney25A2SuccessTransferEHtau` hypothesis).  Remaining hypotheses:
  Assumption 1 + Assumption 2 (deviation/mask inputs) + RNS-invertibility (`hside`) + EHNoWrap (`hnw` + order facts)
  + mechanical fits (`hfit` + register bundle) + a POSITIVE ideal-mass FLOOR (the paper's eps-regime condition)
  + the ideal-side paper side conditions (1<=ell, 0<d<2^m, tE+tau<=m, m<=ell+Delta) + factoring data.

  Pure ASCII.  No `sorry`/`admit`/`axiom`/`native_decide`.
-/
import FormalRV.Shor.CFS.EHWiringPhiCharSumClose
import FormalRV.Shor.CFS.EHWeldedEndToEndTau
import FormalRV.Shor.CFS.EHWeldedA2Transfer

namespace FormalRV.CFS

open scoped BigOperators
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)

/-! ## The A2 transfer STRUCTURE, DISCHARGED unconditionally from the additive endpoint.

    We consume `ehPhiUnit_A2_transfer_unconditional` (the proven additive endpoint) and feed its conclusion
    into `Gidney25A2SuccessTransferEHtau_of_additive_sqrt` with `delta := eps/S`.  This produces the exact
    `Gidney25A2SuccessTransferEHtau` object the end-to-end consumes, with NO re-assumption of the transfer. -/

/-- **(star star star) A2 TRANSFER STRUCTURE, UNCONDITIONAL.**  The `Gidney25A2SuccessTransferEHtau` structure at
    `pDeviant = 2*sqrt(2*(eps/S)) / idealFloor` holds with NO abstract A2 assumption -- its `transfer` field is
    GENUINELY derived from the proven additive endpoint `ehPhiUnit_A2_transfer_unconditional` via the pure floor
    algebra `mul_transfer_of_additive_floor` (inside `Gidney25A2SuccessTransferEHtau_of_additive_sqrt`).  Carries
    the endpoint's full assumption bundle (Assumption 1 `hLN`/`hLp`/`hcoP` + Assumption 2 via
    `hdistN`/`hmask`/`hdist` + RNS-invertibility `hside` + EHNoWrap `hnw` + order facts + mechanical `hfit`),
    plus the positive ideal-mass FLOOR (`hfloor_pos`/`hfloor_le`/`hdev_small`). -/
theorem ehTau_A2_transfer_unconditional (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t L : Nat) (W tau S eps gbits r : Nat) (balancedJ : Finset Nat)
    (idealFloor : Real)
    (hsub : HasSubset.Subset balancedJ (Finset.range (2 ^ (ell + m))))
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W) (hWfit : W <= 2 ^ (accBits + 1))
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
    (hdist : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W)
    (hdistN : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) <= W)
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1)) (hgbits : N <= 2 ^ gbits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    (hside : EHResidueSide P ainvssOf numP bits g N M)
    (hfit : EHBranchFit g h N ell m d M accBits t W)
    (hfloor_pos : 0 < idealFloor)
    (hfloor_le : idealFloor <= idealTauPlusSuccessMass ell m d tau balancedJ)
    (hdev_small : 2 * Real.sqrt (2 * ((eps : Real) / S)) <= idealFloor) :
    Gidney25A2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ell m d M accBits t W tau balancedJ
      (2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor) :=
  Gidney25A2SuccessTransferEHtau_of_additive_sqrt P ainvssOf numP w bits numWin g N ell m d M accBits t W tau
    balancedJ ((eps : Real) / S) idealFloor
    (ehPhiUnit_A2_transfer_unconditional P ainvssOf numP w bits numWin g h N ell m d M accBits t L W tau S eps
      gbits r balancedJ hsub hnumP hw hbits haccBits h2t hell hm hW hWfit hQfit hNq hS hN hM hLN hLp hcoP hP
      hnwTrunc hfitPhi hfa hfb hdist hdistN hmask h_pow h_period hr h_min hgbits hnw hside hfit)
    hfloor_pos hfloor_le hdev_small

/-! ## THE UNCONDITIONAL END-TO-END: `hA2` DISCHARGED.

    Feed `ehTau_A2_transfer_unconditional` into `gidney25_welded_EH_end_to_end_via_ideal_tau_L1L2Lclosed`
    (both ideal-side Lemmas 1 and 2 already proven internally, at the concrete lattice-balanced set
    `idealBalancedJPlus ell m tE tau`).  The result carries NO `Gidney25A2SuccessTransferEHtau` hypothesis. -/

/-- **(star star star star star star) UNCONDITIONAL EH END-TO-END, A2 TRANSFER DISCHARGED.**  The full Gidney2025
    EH welded end-to-end conclusion
    `(1 - pDeviant) * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau) <= ehWeldedTauSuccessMass  AND  factoring`,
    with `pDeviant = 2*sqrt(2*(eps/S)) / idealFloor`, and with the A2 success-transfer structure NO LONGER carried
    as a hypothesis: it is DERIVED from the proven additive endpoint `ehPhiUnit_A2_transfer_unconditional`
    (consumed inside `ehTau_A2_transfer_unconditional`).  The ideal-side Ekera Lemmas 1 and 2 are also proven
    internally (`..._L1L2Lclosed`) at the concrete lattice-balanced set `idealBalancedJPlus ell m tE tau`.

    REMAINING hypotheses (the honest residual):
      * **Assumption 1** (CRT coprime prime family: `hLN`/`hLp`/`hcoP`);
      * **Assumption 2** (paper masked-period-finding model, via deviation/mask inputs `hdistN`/`hmask`/`hdist`);
      * **RNS/CFS multiplier-invertibility** side condition `hside` (`EHResidueSide`);
      * **EHNoWrap** (`hnw`) + order facts (`h_pow`/`h_period`/`hr`/`h_min`);
      * **mechanical fits** (`hfit` `EHBranchFit` + the register bundle);
      * the **positive ideal-mass FLOOR** (`hfloor_pos`/`hfloor_le`/`hdev_small`) -- the paper's eps-regime condition;
      * the **ideal-lattice paper side conditions** (`1<=ell`, `0<d<2^m`, `tE+tau<=m`, `m<=ell+Delta`);
      * **factoring data** (`hd`/`hNpq`/`hp`/`hq`).
    NO `Gidney25A2SuccessTransferEHtau` hypothesis; NO `(1-pDeviant)*... <=` hypothesis. -/
theorem gidney25_welded_EH_end_to_end_unconditional (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t L : Nat) (W tau S eps gbits r : Nat)
    (Delta tE : Nat) (p q : Nat) (idealFloor : Real)
    -- ideal-lattice paper side conditions (discharge Ekera Lemmas 1 and 2 internally):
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
    (hdist : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W)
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
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 <= p) (hq : 2 <= q) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (ekeraGoodFactor tau * ekeraBalancedFactor Delta tE tau)
        <= ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W tau
            (idealBalancedJPlus ell m tE tau))
      /\ (p * (d - p + 2) = N /\ p * p + N = (d + 2) * p) :=
  gidney25_welded_EH_end_to_end_via_ideal_tau_L1L2Lclosed P ainvssOf numP w bits numWin g N ell m d M accBits t W
    tau Delta tE (2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor) p q hell hd0 hdlt htautE hmld
    (ehTau_A2_transfer_unconditional P ainvssOf numP w bits numWin g h N ell m d M accBits t L W tau S eps gbits r
      (idealBalancedJPlus ell m tE tau) idealFloor (idealBalancedJPlus_subset ell m tE tau)
      hnumP hw hbits haccBits h2t hell hm hW hWfit hQfit hNq hS hN hM hLN hLp hcoP hP hnwTrunc hfitPhi hfa hfb
      hdist hdistN hmask h_pow h_period hr h_min hgbits hnw hside hfit hfloor_pos hfloor_le hdev_small)
    hd hNpq hp hq

/-! ## NON-VACUITY of the carried FLOOR bundle.

    The three new carried floor hypotheses (`0 < idealFloor`, `idealFloor <= idealTauPlusSuccessMass`,
    `2*sqrt(2*(eps/S)) <= idealFloor`) are SATISFIABLE whenever the ideal success mass is positive (the paper's
    eps-regime precondition).  Witness: `eps = 0` (so the deviation `2*sqrt(2*(0/S)) = 0`) and `idealFloor` set to
    the positive ideal mass itself -- then all three hold.  This proves the bundle is not self-contradictory. -/

/-- Non-vacuity of the floor bundle: given ANY positive ideal mass `M` (`0 < M`), there is a floor and a smallness
    regime (`eps = 0`, `idealFloor = M`) satisfying all three floor conditions.  Genuine `0 < idealFloor`,
    `idealFloor <= M`, `2*sqrt(2*(eps/S)) <= idealFloor`. -/
theorem ehTau_floor_bundle_nonvacuous (M : Real) (S : Nat) (hM : 0 < M) :
    Exists (fun (idealFloor : Real) => Exists (fun (eps : Nat) =>
      0 < idealFloor /\ idealFloor <= M /\ 2 * Real.sqrt (2 * ((eps : Real) / S)) <= idealFloor)) := by
  refine Exists.intro M (Exists.intro 0 (And.intro hM (And.intro (le_refl M) ?_)))
  have h0 : (2 : Real) * (((0 : Nat) : Real) / (S : Real)) = 0 := by
    simp
  rw [h0, Real.sqrt_zero, mul_zero]
  exact le_of_lt hM

#verify_clean ehTau_A2_transfer_unconditional
#verify_clean gidney25_welded_EH_end_to_end_unconditional
#verify_clean ehTau_floor_bundle_nonvacuous

end FormalRV.CFS
