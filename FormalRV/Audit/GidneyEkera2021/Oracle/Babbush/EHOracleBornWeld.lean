/-
  FormalRV.Audit.GidneyEkera2021.EHOracleBornWeld
  ════════════════════════════════════════════════════════════════════════════
  ORACLE-BORN WELD (GE2021 correctness gap #1) — the single GLUING CAPSTONE.

  Composes two already-proven theorems into ONE statement that reduces the whole
  oracle side of the faithful Ekerå–Håstad measurement to a SINGLE hypothesis
  `hfibre` (the group-fibre equality, gap #2) — which is IN TURN provable from the
  paper-faithful order-size assumption `EHNoWrap` (gap #3) via the kernel-clean
  `EHNoWrapReindex.groupFibreSum_eq_ehCircuitMeasProb_of_noWrap` (see the
  `…_of_noWrap` corollary below).  NB: `EHNoWrap` is NOT baked into the
  `ehCircuitMeasProb` / `groupFibreSum` definitions — both are order-free (the former
  is `qft2MeasProb` over the integer target `ehTarget d = x − y·d`; the latter a plain
  nonneg fibre sum over `ehModexpGroupTarget`).  `EHNoWrap` is precisely the condition
  under which `hfibre`'s equality becomes TRUE:

    • `EHFullFootprintMarginal.ehFaithfulModexp_composedCircuit_eq_compact_marginal`
        — the REAL syntactic circuit `ladderThenQFT` (the flat windowed-modexp
          ladder then the lifted two-register QFT) applied to the all-ones
          footprint superposition has a control Born marginal EQUAL to the compact
          width-`bits` `twoRegQFTMeasState … (ehModexpGroupTarget g y_inv N)`
          (Task 4C step E — real-oracle → compact-group-marginal half);
    • `EkeraHastadFaithfulOracleWeld.faithfulEHMeasurementWeld_of_fibre`
        — that compact group-target marginal equals `ehCircuitMeasProb`, GIVEN the
          group-fibre equality `hfibre : groupFibreSum = ehCircuitMeasProb`
          (compact-marginal → fibre half).

  Gluing them, the ACTUAL EH-oracle circuit's control-measurement probability at a
  measured outcome `(j,k)` equals the EH measurement formula `ehCircuitMeasProb`,
  MODULO `hfibre`.  This is PURE composition — neither the marginal weld nor the
  fibre reduction is re-proved, and `hfibre` is kept as a HYPOTHESIS (it is the
  fibre peak law, gap #2, and is NOT faked/discharged here).

  ⚠️ WHAT `hfibre` IS (do not read as unconditional).  `hfibre` is the group-fibre
  EQUALITY `groupFibreSum = ehCircuitMeasProb` — exactly the DEMOTED equality target
  that `faithfulEHMeasurementWeld_of_fibre` reduces to.  That equality is REFUTED in
  general (the integer consumer treats distinct exponents as orthogonal; the real
  oracle coherently MERGES equal group elements mod the order `r`), and holds only in
  the NO-COLLISION / no-wrap regime `2^(ℓ+m)+2^ℓ·d ≤ r` (`EHNoWrap`, GE2021's
  `ℓ = m − 20`).  So this capstone is a CONDITIONAL reduction, honest exactly to the
  extent `hfibre` is: it does not assert the equality holds, only that IF the fibre
  bridge holds THEN the real circuit reproduces `ehCircuitMeasProb`.  The paper's
  per-run `≥ 1/8` success bound rides the SEPARATE INEQUALITY route
  (`GoodGroupFibreSumBound` / `GroupDominatesEhProb`), not this equality.

  ──────────────────────────────────────────────────────────────────────────────
  ★ HONEST SCOPE.  This closes the oracle-Born weld for the FLAT EXACT windowed-
  modexp ladder `ladderThenQFT` — the FAITHFUL correctness oracle.  It does NOT
  connect to:
    (a) the approximate in-place fold `ehTwoBaseWindowedInPlaceReducedFoldAtMul`
        used in the ≥ 1/16 (from-|0…0⟩) success bound — a SEPARATE weld; nor
    (b) the resource-optimized gray/coset/runway circuit — also a SEPARATE weld.
  After this capstone, the ONLY remaining oracle-side correctness obligation is
  `hfibre` (the group-fibre equality, gap #2) — and even that is discharged from the
  paper-faithful `EHNoWrap` (gap #3) by the `…_of_noWrap` corollary below (via the
  proven `groupFibreSum_eq_ehCircuitMeasProb_of_noWrap`), so the flat-ladder oracle
  side rests on `EHNoWrap` ALONE.  `EHNoWrap` is an explicit HYPOTHESIS (a lower bound
  on the multiplicative order `r`), NOT hidden inside the order-free consumer defs.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.Babbush.EHFullFootprintMarginal
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EkeraHastadFaithfulOracleWeld
import FormalRV.Audit.GidneyEkera2021.Setting.EHNoWrapReindex
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHOracleBornWeld

open FormalRV.Framework (uc_eval basis_vector kron_vec_combine)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.Shor.TwoRegFullMulInputState (twoRegFullMulInputState)
open FormalRV.Shor.TwoRegFullMulInputMarginal (ladderThenQFT)
open FormalRV.Audit.GidneyEkera2021.EHFullFootprintMarginal
  (ehFaithfulModexp_composedCircuit_eq_compact_marginal)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  (EHWeldSetting EHNoWrap groupFibreSum faithfulEHMeasurementWeld_of_fibre)
open FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex
  (groupFibreSum_eq_ehCircuitMeasProb_of_noWrap)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput ehCircuitMeasProb)

/-- **★ ORACLE-BORN WELD — the flat exact windowed-modexp ladder capstone. ★**
    The REAL syntactic EH-oracle circuit `ladderThenQFT` (the flat windowed-modexp
    ladder then the lifted two-register QFT) applied to the all-ones footprint
    superposition has a control Born probability at the measured outcome `(j,k)`
    EQUAL to the EH measurement formula `ehCircuitMeasProb S.ℓ S.m S.d j k`, GIVEN
    the group-fibre equality `hfibre` (the fibre peak law, gap #2 — a HYPOTHESIS,
    NOT discharged here).

    Proof = the two-theorem chain:
      LHS
        = (`ehFaithfulModexp_composedCircuit_eq_compact_marginal`, instantiated
           `a := S.ℓ+S.m`, `b := S.ℓ`, `bits := S.bits`, `c := ehInput S.ℓ S.m`,
           group target from `S.g, S.y_inv, S.N`)
          the compact `twoRegQFTMeasState … (ehModexpGroupTarget S.g S.y_inv S.N)`
          control marginal
        = (`faithfulEHMeasurementWeld_of_fibre S j k hj hk hfibre`, whose statement
           `faithfulEHMeasurementWeld S j k hj hk` IS that marginal `= ehCircuitMeasProb`)
          `ehCircuitMeasProb S.ℓ S.m S.d j k`.

    `hN2 : 2*S.N ≤ 2^S.bits` (strictly stronger than the setting's
    `S.h_bits : N ≤ 2^bits`) is the residue-fit the marginal weld requires;
    `0 < S.ℓ+S.m` and `0 < S.ℓ` come from `S.h_ℓ`. -/
theorem ehFaithfulOracle_measurement_eq_ehCircuitMeasProb
    (S : EHWeldSetting) (w numWin ginv y_inv_inv : ℕ)
    (hbits : numWin * w = S.bits) (hw : 0 < w) (hN1 : 1 < S.N)
    (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (j k : ℕ) (hj : j < 2 ^ (S.ℓ + S.m)) (hk : k < 2 ^ S.ℓ)
    (hfibre : groupFibreSum S j k hj hk = ehCircuitMeasProb S.ℓ S.m S.d j k) :
    prob_partial_meas
        (basis_vector (2 ^ ((S.ℓ + S.m) + S.ℓ))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (S.ℓ + S.m)))
            (⟨k, hk⟩ : Fin (2 ^ S.ℓ))).val)
        (uc_eval (ladderThenQFT w S.bits S.N numWin S.g ginv S.y_inv y_inv_inv
              (S.ℓ + S.m) S.ℓ)
          * twoRegFullMulInputState w S.bits S.N numWin (S.ℓ + S.m) S.ℓ
              (ehInput S.ℓ S.m) (fun _ _ => 1))
      = ehCircuitMeasProb S.ℓ S.m S.d j k := by
  have ha : 0 < S.ℓ + S.m := by have := S.h_ℓ; omega
  have hb : 0 < S.ℓ := by have := S.h_ℓ; omega
  rw [ehFaithfulModexp_composedCircuit_eq_compact_marginal w S.bits S.N numWin S.g
        ginv S.y_inv y_inv_inv (S.ℓ + S.m) S.ℓ ha hb hbits (ehInput S.ℓ S.m)
        hw hN1 hN2 hg hyi j k hj hk]
  exact faithfulEHMeasurementWeld_of_fibre S j k hj hk hfibre

#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHOracleBornWeld.ehFaithfulOracle_measurement_eq_ehCircuitMeasProb

/-- **★ ORACLE-BORN WELD under the paper-faithful `EHNoWrap` (gap #2 discharged, honestly). ★**
    The same flat-ladder oracle-Born equality as `ehFaithfulOracle_measurement_eq_ehCircuitMeasProb`,
    but with the group-fibre hypothesis `hfibre` DISCHARGED from the paper-faithful order-size
    assumption `EHNoWrap S` (`2^(ℓ+m)+2^ℓ·d ≤ S.r`, satisfiable with GE2021's `ℓ = m − 20`) via the
    already-proven, kernel-clean `EHNoWrapReindex.groupFibreSum_eq_ehCircuitMeasProb_of_noWrap`.
    Nothing is faked: `hfibre` is not asserted — it is SUPPLIED by an existing theorem that genuinely
    needs `EHNoWrap`.  Consequently the whole FLAT EXACT windowed-modexp ladder oracle side reduces to
    `EHNoWrap` (gap #3) ALONE — a number-theoretic lower bound on the multiplicative order `S.r`, the
    single remaining open obligation.  (Still scoped to `ladderThenQFT`; the ≥ 1/16 approximate in-place
    fold and the resource-optimized gray/coset/runway circuit remain SEPARATE welds.) -/
theorem ehFaithfulOracle_measurement_eq_ehCircuitMeasProb_of_noWrap
    (S : EHWeldSetting) (w numWin ginv y_inv_inv : ℕ)
    (hbits : numWin * w = S.bits) (hw : 0 < w) (hN1 : 1 < S.N)
    (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hnw : EHNoWrap S)
    (j k : ℕ) (hj : j < 2 ^ (S.ℓ + S.m)) (hk : k < 2 ^ S.ℓ) :
    prob_partial_meas
        (basis_vector (2 ^ ((S.ℓ + S.m) + S.ℓ))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (S.ℓ + S.m)))
            (⟨k, hk⟩ : Fin (2 ^ S.ℓ))).val)
        (uc_eval (ladderThenQFT w S.bits S.N numWin S.g ginv S.y_inv y_inv_inv
              (S.ℓ + S.m) S.ℓ)
          * twoRegFullMulInputState w S.bits S.N numWin (S.ℓ + S.m) S.ℓ
              (ehInput S.ℓ S.m) (fun _ _ => 1))
      = ehCircuitMeasProb S.ℓ S.m S.d j k :=
  ehFaithfulOracle_measurement_eq_ehCircuitMeasProb S w numWin ginv y_inv_inv hbits hw hN1 hN2 hg hyi
    j k hj hk (groupFibreSum_eq_ehCircuitMeasProb_of_noWrap S hnw j k hj hk)

#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHOracleBornWeld.ehFaithfulOracle_measurement_eq_ehCircuitMeasProb_of_noWrap

end FormalRV.Audit.GidneyEkera2021.EHOracleBornWeld
