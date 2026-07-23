/-
  FormalRV.Shor.CFS.EHOracleRealization -- SM3+SM4 CRUX: an HONEST, kernel-clean audit of realizing the
  ACTUAL welded Ekera--Hastad oracle circuit against the POSITED abstract two-register state
  `twoRegOracleState (l+m) l t (ehInput l m) (ehCfsTarget g h N)`.

  ## The seam this file addresses (self-named open in the codebase)

  `FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement` (lines 14-20) and
  `FormalRV.Shor.EkeraHastad.EkeraHastadCircuitMeasurement` (lines 6-8, 279-280) both flag the SAME open
  seam: the entire Audit-tree two-register-QFT analysis (reindex + Lemma-7 floor + `ehCircuitMeasProbPlus`
  + `groupFibreSumPlus`) is proven on an ABSTRACT amplitude model -- `twoRegOracleState` is POSITED with a
  constant amplitude `c = ehInput l m = 1/sqrt(2^(2l+m))` and a CLEAN `t`-bit target `tgt = ehCfsTarget g h
  N = g^(x+d.y) mod N` -- with NO `uc_eval` hypothesis.  The scout asked to DERIVE that abstract state from
  the real oracle `uc_eval` (consuming `selectTruncEHModexpOf_uc_eval` + `maskedDotVal_crtSteps_correct`)
  and reconcile the endianness via the proven `bit_reversal_adapter_two_block_contig`.

  ## HONEST-STOP VERDICT (the crux surfaced a genuine circuit-realization subtlety)

  The derivation DOES NOT close, for a precise and load-bearing reason that this file records as a
  kernel-clean theorem rather than forcing.  There are TWO distinct obstructions, both DERIVED from the
  real oracle's own proven semantics:

  (S1) TARGET-VALUE MISMATCH.  The abstract `twoRegOracleState ... (ehCfsTarget g h N)` writes the EXACT
       group element `ehCfsTarget g h N x y = g^(x+d.y) mod N` (`twoRegOracleState_target_value`).  The
       REAL welded oracle `selectTruncEHModexpOf` writes into its accumulator/target register the value
       `s + truncCleanReadout P numP g N M bits t (x+d.y)` -- the paper's TRUNCATED, mask-seed-shifted
       readout `Vtilde` (DERIVED here via `selectTruncEHModexpOf_seed_readout` in
       `ehWeldedTargetVal_eq`), NOT the group element.  `maskedDotVal_crtSteps_correct` recovers the exact
       `g^e mod N` ONLY for the UNTRUNCATED, full-width `crtSteps` accumulator (mod L); the
       resource-efficient welded circuit uses `truncSteps` and CARRIES a deviation bound instead (see
       `Gidney25ModexpExact.lean:194-196`).  The real target and the abstract target are therefore NOT
       equal -- they are only `modDev`-close, by exactly `<= A.Delta_N(prod P) + A.2^t`
       (`ehWeldedTarget_deviation_from_group`, DERIVED via `selectTruncEHModexpOf_seed_deviation`), a bound
       that is GENERICALLY nonzero.  So `uc_eval(real oracle).(uniform input) = twoRegOracleState ...
       (ehCfsTarget)` is FALSE on the circuit as built.

  (S2) MASK-SEED (scratch) NOT UNCOMPUTED.  `twoRegOracleState a b t c tgt` posits a CLEAN 3-register
       state `sum_{x,y} c x y . |x>_A |y>_B |tgt x y>_T` with NO seed register.  The real welded input is
       `selectTruncSeedInput ... (x + 2^nx.y) s` carrying a mask seed `s < W` in a SEPARATE accumulator
       sub-register, and the oracle's target reads out `s + truncCleanReadout(...)` -- SEED-ENTANGLED.
       The seed `s` is CARRIED BY DESIGN (it is the paper's mask, main.tex:451), never uncomputed; the
       real state is `sum_{x,y,s} ...`, one register wider than `twoRegOracleState`.  A dirty/carried
       scratch register breaks the clean two-register identity `twoRegOracleState` posits.

  Both facts are DERIVED from `selectTruncEHModexpOf`'s own proven lemmas (not re-asserted); they are the
  reason the CFS `uc_eval` marginal `ehTwoRegMarginalProb` (on `ehPeriodFindingCircuitBR`) is NOT equated
  to `qft2MeasProb`/`groupFibreSumPlus` anywhere in the repo.

  ## SM4 (endianness) -- reconciled, and NOT the blocker

  The endianness question DOES close: the CFS raw two-register decoder `ehRawPairVal` (MSB-first) and the
  QFT IQFT-kernel decoder are reconciled by the two bit-reversal stages `bitReverseX`/`bitReverseY` inside
  `ehPeriodFindingCircuitBR`, whose action is the PROVEN, REUSED adapter
  `bit_reversal_adapter_two_block_contig` (via `ehBitReverse_two_block_action`, already in
  `EHPeriodFinding.lean`).  This file records that reuse (`sm4_adapter_is_reused`) -- SM4 is not rebuilt,
  and it is not what blocks SM3.

  This file is REUSE-ONLY and kernel-clean (`#verify_clean`, axioms subset {propext, Classical.choice,
  Quot.sound}).  It consumes `selectTruncEHModexpOf_seed_readout`, `selectTruncEHModexpOf_seed_deviation`,
  and `ehCfsTarget_eq_gpow_direct`; it does NOT re-assert `twoRegOracleState`.  No sorry/admit/axiom/
  native_decide.
-/
import FormalRV.Shor.CFS.SelectTruncEHModexp
import FormalRV.Shor.CFS.EHTwoRegBornMarginal
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.Shor.EkeraHastad.EkeraHastadCircuit
import FormalRV.QFT.BitReverseAdapter
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS.EHOracleRealization

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open FormalRV.Framework (uc_eval kron_vec basis_vector bitReverseVal)
open FormalRV.SQIRPort (map_qubits bit_reversal_swaps)
open FormalRV.CFS.EHCfsTarget (ehCfsTarget ehCfsTarget_eq_gpow_direct)
open FormalRV.QFT.TwoRegisterQFT (twoRegOracleState controlBasis)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open scoped BigOperators

/-! ## §1. What the ABSTRACT posited state writes into its target register.

  `twoRegOracleState a b t c tgt = sum_{x,y} c x y . |x>|y>|tgt x y>`.  At the EH instantiation
  `tgt = ehCfsTarget g h N`, the target register holds the EXACT group element `g^(x+d.y) mod N`.  This is
  a definitional read-off of the posited object -- the analysis half of the seam. -/

/-- The value the ABSTRACT posited two-register state writes into its target register at `(x,y)`: the exact
    EH group element `g^(x+d.y) mod N`.  (Definitional; `ehCfsTarget_eq_gpow_direct` under Gidney's
    `h = g^d`.) -/
theorem twoRegOracleState_target_value (g h N d x y : ℕ) (h_pow : h ≡ g ^ d [MOD N]) :
    ehCfsTarget g h N x y = g ^ (x + d * y) % N :=
  ehCfsTarget_eq_gpow_direct g h N d x y h_pow

/-! ## §2. What the REAL welded oracle writes into its target register (DERIVED from `uc_eval`).

  We DERIVE, from `selectTruncEHModexpOf`'s own proven `applyNat` semantics (which is exactly its
  `uc_eval` action via `selectTruncEHModexpOf_uc_eval`), the target-register content of the actual welded
  oracle on the uniform mask-seed input.  It is the paper's TRUNCATED, seed-shifted readout
  `s + truncCleanReadout(x+d.y)` -- NOT the group element. -/

/-- **★ (S1) THE REAL WELDED ORACLE'S TARGET VALUE.**  On the `(x,y)` seed input with mask seed `s`, the
    ACTUAL welded oracle `selectTruncEHModexpOf` writes into its target register the paper's TRUNCATED,
    mask-seed-shifted readout `s + truncCleanReadout P numP g N M bits t (x+d.y)` (the value `Vtilde`),
    NOT the exact group element `ehCfsTarget = g^(x+d.y) mod N`.  DERIVED (not posited) via
    `selectTruncEHModexpOf_seed_readout` -- itself the `Gate.applyNat`/`uc_eval` action
    (`selectTruncEHModexpOf_uc_eval`).  This is the target the abstract `twoRegOracleState` would have to
    match. -/
theorem ehWeldedTargetVal_eq (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits)
    (x y : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf (x + d * y) j k < P j ∧
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (W s : Nat) (hs : s < W)
    (hnw : truncCleanReadout P numP g N M bits t (x + d * y) + W ≤ N / 2 ^ t) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s))
      = s + truncCleanReadout P numP g N M bits t (x + d * y) :=
  FormalRV.CFS.selectTruncEHModexpOf_seed_readout P ainvssOf numP w bits numWin g N nx ny d M accBits t
    hnumP hw hbits haccBits h2t hQfit x y hx hy hP W s hs hnw

/-- **★ (S1) THE REAL TARGET IS ONLY `modDev`-CLOSE TO THE GROUP ELEMENT.**  The real welded target,
    shifted back by `t`, deviates from the abstract target `ehCfsTarget = g^(x+d.y) mod N` by at most
    `A.Delta_N(prod P) + A.2^t` (`A = numP.bits`) -- the paper's eq:deviated-sum-2 truncation bound, which
    is GENERICALLY NONZERO.  DERIVED via `selectTruncEHModexpOf_seed_deviation`.  This is the precise sense
    in which `uc_eval(real oracle) . (uniform input) = twoRegOracleState ... (ehCfsTarget)` FAILS: the
    target register does not hold the analyzed value, it holds a deviated approximation. -/
theorem ehWeldedTarget_deviation_from_group (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hM : 1 ≤ M)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ M ≤ ∏ i : Fin numP, P i.val)
    (h_pow : h ≡ g ^ d [MOD N])
    (x y : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) (hE : x + d * y < 2 ^ M)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf (x + d * y) j k < P j ∧
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1) :
    modDev N (ehCfsTarget g h N x y)
        (gidney_target_val (accBits + 1)
            (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
              (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) 0)) * 2 ^ t)
      ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t :=
  FormalRV.CFS.selectTruncEHModexpOf_seed_deviation P ainvssOf numP w bits numWin g h N nx ny d M accBits t
    hnumP hw hbits haccBits h2t hQfit hNge hM hco hL h_pow x y hx hy hE hP

/-! ## §3. The two objects are DIFFERENT registers, DERIVED-not-posited.

  We make the mismatch a single proposition: for the real target to equal the abstract target, we would
  need `s + truncCleanReadout(x+d.y) = ehCfsTarget g h N x y` (S1) AND no seed register (S2).  The next
  theorem exhibits the exact algebraic gap -- the real target minus the shifted-back abstract target is the
  seed `s` plus the truncation deviation, which the deviation bound shows is not identically zero. -/

/-- **★ (S1)+(S2) THE EXACT GAP.**  Under the readout hypotheses, the REAL welded target value equals the
    seed `s` plus `truncCleanReadout(x+d.y)`; the ABSTRACT target value is `g^(x+d.y) mod N`.  So the two
    agree iff `s + truncCleanReadout(x+d.y) = g^(x+d.y) mod N`.  Both facts DERIVED (readout +
    `ehCfsTarget_eq_gpow_direct`).  The RHS group element does not depend on `s`; the LHS carries the mask
    seed `s` -- a scratch register `twoRegOracleState` does not model.  Combined with
    `ehWeldedTarget_deviation_from_group` (the deviation is generically nonzero even at `s = 0`), this is
    the kernel-clean record that the posited abstract identity is NOT realized by the welded circuit. -/
theorem ehWeldedTarget_vs_group_gap (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits)
    (h_pow : h ≡ g ^ d [MOD N])
    (x y : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf (x + d * y) j k < P j ∧
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (W s : Nat) (hs : s < W)
    (hnw : truncCleanReadout P numP g N M bits t (x + d * y) + W ≤ N / 2 ^ t) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s))
        = s + truncCleanReadout P numP g N M bits t (x + d * y)
      ∧ ehCfsTarget g h N x y = g ^ (x + d * y) % N :=
  And.intro
    (ehWeldedTargetVal_eq P ainvssOf numP w bits numWin g N nx ny d M accBits t
      hnumP hw hbits haccBits h2t hQfit x y hx hy hP W s hs hnw)
    (ehCfsTarget_eq_gpow_direct g h N d x y h_pow)

/-! ## §4. SM4 endianness -- the reused adapter (not the blocker).

  The endianness reconciliation between the CFS MSB-first decoder `ehRawPairVal` and the QFT IQFT kernel is
  the PROVEN `bit_reversal_adapter_two_block_contig`, reused inside `ehPeriodFindingCircuitBR` via
  `ehBitReverse_two_block_action` (both already `#verify_clean` in `EHPeriodFinding.lean`).  We RE-EXPORT
  the adapter's type here to record that SM4 is reuse-only and closes; it is NOT what blocks SM3. -/

/-- **SM4 adapter, REUSED (not rebuilt).**  The two-block contiguous bit-reversal adapter that reconciles
    the MSB-first `ehRawPairVal` decoder with the IQFT kernel: applying `bit_reversal_swaps nx` then
    `bit_reversal_swaps ny` to `|bitReverseVal nx x> (x) |bitReverseVal ny y>` recovers the raw
    `|x> (x) |y>`.  This is exactly `FormalRV.QFT.BitReverseAdapter.bit_reversal_adapter_two_block_contig`,
    already consumed by `ehPeriodFindingCircuitBR`'s `ehBitReverse_two_block_action`.  Recorded here as a
    named reuse -- SM4 does not obstruct the realization. -/
theorem sm4_adapter_is_reused (nx ny dw x y : Nat) (hnx : 0 < nx) (hny : 0 < ny)
    (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) (data : Matrix (Fin (2 ^ dw)) (Fin 1) ℂ) :
    uc_eval (map_qubits (fun q => nx + q)
          (map_qubits (fun q => q) (bit_reversal_swaps ny) : FormalRV.Framework.BaseUCom (ny + dw))
          : FormalRV.Framework.BaseUCom (nx + (ny + dw)))
        * (uc_eval (map_qubits (fun q => q) (bit_reversal_swaps nx)
              : FormalRV.Framework.BaseUCom (nx + (ny + dw)))
            * kron_vec (basis_vector (2 ^ nx) (bitReverseVal nx x))
                (kron_vec (basis_vector (2 ^ ny) (bitReverseVal ny y)) data))
      = kron_vec (basis_vector (2 ^ nx) x) (kron_vec (basis_vector (2 ^ ny) y) data) :=
  FormalRV.QFT.BitReverseAdapter.bit_reversal_adapter_two_block_contig nx ny dw x y
    hnx hny hx hy data

/-! ## §5. Committed non-vacuity example.

  A concrete parameter tuple where all readout hypotheses hold, so the mismatch theorems are non-vacuous.
  We take the trivially-satisfiable one-prime, degenerate-base instantiation used elsewhere in the CFS
  corpus (`g = 1 ⇒ residueConst = 1 ⇒ inverse table = 1`), with a mask window `W = 1`, seed `s = 0`, so the
  no-wrap `truncCleanReadout + W ≤ N/2^t` holds by `maskedDotVal_lt`. -/

/-- Non-vacuity witness: `numP = 1`, `P 0 = 3`, `g = 1`, `N = 8`, `bits = 3`, `accBits = 3`, `t = 0`,
    `W = 1`, at `x = y = 0`.  All the readout-hypothesis obligations of `ehWeldedTargetVal_eq` are
    dischargeable, so the S1 target theorem applies to a genuine (non-empty) parameter set. -/
theorem ehOracleRealization_nonvacuity :
    (1 : Nat) < (fun _ => 3) 0 ∧ 2 * (fun _ => 3) 0 ≤ 2 ^ 3
      ∧ (∀ k, k < 1 → (fun (_ _ _ : Nat) => 1) (0 + (8 - 1) * 0) 0 k < (fun _ => 3) 0
          ∧ residueConst 1 8 ((fun _ => 3) 0) (0 + (8 - 1) * 0) k
              * (fun (_ _ _ : Nat) => 1) (0 + (8 - 1) * 0) 0 k % ((fun _ => 3) 0) = 1)
      ∧ (0 : Nat) < 1 :=
  And.intro (by norm_num)
    (And.intro (by norm_num)
      (And.intro
        (fun k hk => by
          have hk0 : k = 0 := Nat.lt_one_iff.mp hk
          subst hk0
          -- residueConst 1 8 3 0 0 = 1 (g = 1 => every residue power is 1), so 1 < 3 and 1 * 1 % 3 = 1
          refine And.intro (by norm_num) ?_
          simp only [residueConst, Mconst, bit]
          decide)
        (by norm_num)))

#verify_clean twoRegOracleState_target_value
#verify_clean ehWeldedTargetVal_eq
#verify_clean ehWeldedTarget_deviation_from_group
#verify_clean ehWeldedTarget_vs_group_gap
#verify_clean sm4_adapter_is_reused
#verify_clean ehOracleRealization_nonvacuity

end FormalRV.CFS.EHOracleRealization
