/-
  FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset — Deliverable D (Round 29): the STATE-LEVEL
  action of the actual reduced combined-address in-place multiply `ehWindowInPlaceReduced` on a genuinely
  TWO-COSET input — BOTH registers (accumulator/workspace AND the multiplicand/running register) prepared
  into coset representation, per GE2021 main.tex l.1007-1009 ("preparing two registers, storing zero and
  one respectively, into the coset representation").

  ★ WHY (reviewer P1).  The single-register `ExpWindowPassReduced.cosetBandState` carries the accumulator in
  coset representation but the multiplicand `y` as a fixed BASIS value.  For the in-place modular MULTIPLY
  the paper prepares BOTH registers into coset form, so the correct semantic object is a DOUBLE coset
  superposition.  This file defines it (`cosetBandStateTwo`) and proves the genuine
  `uc_eval (Gate.toUCom … (ehWindowInPlaceReduced …))` action on it (`ehWindowInPlaceReduced_on_cosetBandStateTwo`),
  landing the physical post-state as the double sum with the per-term footprint values from
  `ehWindowInPlaceReduced_per_term` (accumulator ← `cleared`, multiplicand ← `V`, exponent PRESERVED).

  ★ Landed here (all `#verify_clean`):
    • `cosetBandStateTwo` — the two-coset EH band input (double sum over the accumulator coset window AND
      the multiplicand coset window, of the ACTUAL footprint `expMulInputAccOf`).
    • `ehWindowInPlaceReduced_on_cosetBandStateTwo` — the genuine `uc_eval` state action of the actual gate
      on it: ONE `uc_eval_toUCom_acts_on_basis` call (the gate is a single well-typed `Gate` with the
      proven whole-gate basis action `ehWindowInPlaceReduced_per_term`) distributed over the double sum.
    • `bandEmbed2` / `bandEmbed2_injective` — the PAIRED embedding of `(accumulator, multiplicand)` values
      into footprint basis indices (recovering BOTH registers: augend band via `writeReg_at`, multiplicand
      band via `expMulInputOf_y`), the two-register transport device.

  ★ Round 30 additions (all `#verify_clean`) — toward the joint off-bad theorem:
    • [A] `jointWrapBad2` — the JOINT two-register wrap bad set `(accTopWrapBad ×ˢ univ) ∪ (univ ×ˢ accTopWrapBad)`
      (a pair is bad iff either coordinate is single-register wrap-bad); per-state mass `≤ 2·numWin/2^cm`.
    • [B] `cosetBandStateTwo_apply_embed2` / `_apply_offEmbed2` — the two-coset amplitude classifier: the
      band-state amplitude at `bandEmbed2 e (za,zy)` is the product uniform amplitude iff both coordinates are
      in their coset windows, and `0` off the paired embedding (reuses `bandEmbed2_injective`).
    • [C] `ehWindowInPlaceReduced_twoCoset_good_output_residues` — at coset reps `va ≡ 0`, `vy ≡ rY (mod N)`,
      off the fit budgets, the per-term output sits at the IDEAL residues (result `≡ (g_k^{window e k}·rY) % N`,
      accumulator `≡ 0`) — the residue core identifying the ideal target `cosetBandStateTwo … 0 (g_k^{ek}·rY%N) e`.

  ★ Round 31 additions (all `#verify_clean`) — the mass theorem + the named coupled-map helpers:
    • [B-helpers] `Sfwd`, `Vout`, `Sinv`, `Cout`, `targetResidue` — the coupled in-place-multiply map's named
      pieces, matching the transformed values in the state action EXACTLY (`_on_cosetBandStateTwo_helpers`).
    • [A-mass] `cosetBandStateTwo_jointWrapBad2_mass_le` — the JOINT bad-set mass bound FORMALIZED (no longer
      prose): the ideal product two-coset state's Born mass on `jointWrapBad2.image bandEmbed2` is
      `≤ 2·numWin/2^cm`.  Via the per-index normSq factorization `cosetBandStateTwo_normSq_embed2_factor`
      (into two single-register `cosetState` masses) + `bornWeightOn_union_le` (doubling) + `Finset.sum_mul_sum`
      + `cosetState_bornWeightOn_accTopWrapBad_le` (≤ numWin/2^cm) × `cosetState_normalized` (total mass 1).

  ★ Round 32 additions (all `#verify_clean`) — the coupled-map ARITHMETIC + the EXISTENCE half of the bijection:
    • [A] `Sfwd_lt` / `Sinv_lt` (`< numWin·N`); `off_bad_ge` (a coset rep off the wrap bad set is `≥ numWin·N`);
      and the crux `sub_mem_cosetWindow` — the GOOD-COMPLEMENT SUBTRACTION: a coset-window rep `z ∈ W_r` off
      the wrap bad set, minus `S < numWin·N` with `(r'+S)%N = r`, lands in `W_r'`.
    • [B] `twoCoset_good_output_preimage` — the coupled-inverse EXISTENCE (⟸): for a GOOD output `(za,zy)`
      (`za ∈ W₀`, `zy ∈ W_targetResidue`, both off-bad) there IS a good input `(va ∈ W₀, vy ∈ W_rY)` with
      `Cout va vy = za`, `Vout va vy = zy` — the explicit inverse `vy = za − Sinv zy`, `va = zy − Sfwd vy`,
      on the ACTUAL coupled map, via `sub_mem_cosetWindow` + `clearing_residue_modY` + `foldShift_modEq_mul`.

  ★ Round 33 additions (all `#verify_clean`) — the OTHER direction of the bijection (the coupled inverse is now
    fully characterized):
    • `twoCoset_good_output_preimage_forced` — the ⟹ / UNIQUENESS: ANY input `(va ∈ W₀, vy ∈ W_rY)` mapping to
      a GOOD output `(za,zy)` (both off-bad) FORCES `za ∈ W₀`, `zy ∈ W_targetResidue` AND equals the explicit
      inverse (`vy = za − Sinv zy`, `va = zy − Sfwd vy`).  The crux is the FORWARD WRAP ANALYSIS: a wrapped
      forward/inverse step lands the output `< numWin·N` (the BOTTOM bad band), contradicting off-bad — so no
      wrap, the shifts are exact, and the window bounds (`va, vy < 2^cm·N`) + off-bad force the ideal windows.

  ⚠ REMAINING (the coupled-map bijection / joint Born-mass — the state off-bad theorem D).  The single-register
  off-bad engine `accMapState_shift_offBad_cosetState_univ` handles ONE shifted register `v ↦ v + S`; the
  in-place multiply's map `(va, vy) ↦ (cleared, V)` is genuinely COUPLED — `V = va + Sfwd(vy)` and
  `cleared = vy + Sinv(V)` — so the physical post-state (the double sum from the state action, with these
  transformed values) is NOT `cosetBandStateTwo` and its amplitude classifier requires inverting the 2D map
  off-bad (`vy = za − Sinv(zy)`, `va = zy − Sfwd(vy)`).  That coupled coset-window bijection — showing the
  off-bad image of `W₀ × W_rY` is exactly `W₀ × W_(g_k^{ek}·rY%N)` — is the genuinely new infrastructure the
  full `ehWindowInPlaceReduced_onePass_twoCoset_offBad_univ` needs; it is NOT a product-factorization of two
  independent single-register shifts (the runway offsets couple).  The IDEAL-side mass is now proved
  (`cosetBandStateTwo_jointWrapBad2_mass_le`, ≤ 2·numWin/2^cm) and the coupled inverse is now FULLY CHARACTERIZED
  — BOTH `twoCoset_good_output_preimage` (⟸ existence) AND `twoCoset_good_output_preimage_forced` (⟹ uniqueness).
  The ONE-PASS TWO-COSET OFF-BAD THEOREM is now COMPLETE on the actual gate — AGREEMENT + BOTH MASSES:
  `ehWindowInPlaceReduced_onePass_twoCoset_offBad_univ` (physical post-state AGREES entrywise with the ideal
  two-coset state off jointWrapBad2), `cosetBandStateTwo_jointWrapBad2_mass_le` (ideal mass ≤ 2·numWin/2^cm),
  and `ehWindowInPlaceReduced_onePass_twoCoset_phys_badMass_univ` (PHYSICAL mass ≤ 2·numWin/2^cm — via
  `cosetBandStateTwo_normalized` + `bornWeightOn_univ_uc_eval_preserved` unitarity ⇒ total-mass equality, fed
  with the agreement to the generic `bornWeightOn_eq_of_agree_off_of_total_eq`).  The exponent-superposition
  `DataRelabelAgreeOff` wrapper is now CLOSED (Round 36 `..._pre_qft_DataRelabelAgreeOff_R`) together with the
  summed masses (Round 37) and the pre- and post-QFT summed transfers (Rounds 37, 38); the multi-window fold + the
  two-base EH oracle land in `EHWindowInPlaceFold` / `EHTwoBaseFold` (Rounds 39–41).

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceReduced
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.ExpWindowPassReduced
import FormalRV.Shor.GidneyInPlace.InPlace.Proof.Mass.InPlaceTargetMassLeg
import FormalRV.Core.UComUnitary
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (expMulInputAccOf expMulInputOf expMulInputOf_y expMulInputOf_ctrl
  expMulInputOf_low expMulInputOf_e expTopIdx writeReg_at writeReg_frame cuccaroAdder_augendIdx_inj
  encodeReg_at eBaseDefault)
open FormalRV.Shor.WindowedArith (window)
open FormalRV.Shor.GidneyInPlace.CosetMul (runningSum)
open FormalRV.Shor.GidneyInPlace.CosetTableSum (cosetWindowConst cosetWindowConst_lt)
open FormalRV.Shor.GidneyInPlace.CosetFoldWindowed (runningSum_lt)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow mem_cosetWindow)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState cosetState_normSq cosetState_normalized)
open FormalRV.Shor.CosetBornWeight (bornWeightOn bornWeightOn_union_le)
open FormalRV.Shor.SelectedCosetAccumulatorBridge (accMapState accTopWrapBad
  cosetState_bornWeightOn_accTopWrapBad_le)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (expTableModN ehWindowPassReduced
  foldShift_modEq_mul expBasis kron_sum_left f_to_vec_footprint_kron
  expMulInputAccOf_e_indep_below combIdx kron_vec_apply_at expBasis_at_bitRev cosetBandSwap
  cosetBand_quot_eq permState_swap_kronSum_marginal expMulInputAccOf_expReg expBasis_sum_collapse
  sum_normSq_bitReverse)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Shor.GidneyInPlace.PhaseMarginalLift (DataRelabelAgreeOff)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced (ehWindowInPlaceReduced
  ehWindowInPlaceReduced_per_term ehWindowInPlaceReduced_wellTyped
  ehWindowInPlaceReduced_per_term_residues ehWindowInPlaceReduced_clearing_residue_modY
  pow_inv_pairing)

/-- **★★ Deliverable D — the TWO-COSET EH band input.**  BOTH registers of the actual footprint in coset
    representation: the accumulator (augend) band a uniform `(1/√2^cm)` coset-window superposition of
    residue `rAcc`, AND the multiplicand (y-register) band a uniform coset-window superposition of residue
    `rY`, at fixed exponent `e`.  A genuine DOUBLE sum over the actual `expMulInputAccOf` footprint — the
    paper's "two registers, storing zero and one, into the coset representation" (main.tex l.1007-1009). -/
noncomputable def cosetBandStateTwo (wE wM bits numWin numExpWin N cm rAcc rY e : Nat) :
    Matrix (Fin (2 ^ expTopIdx wE wM bits numWin numExpWin)) (Fin 1) ℂ :=
  ∑ va ∈ cosetWindow (2 ^ bits) N cm rAcc, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
    ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      f_to_vec (expTopIdx wE wM bits numWin numExpWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (va : Nat) (vy : Nat) e)

/-- **★★★ Deliverable D — the genuine `uc_eval` STATE ACTION of the actual in-place gate on the TWO-COSET
    input.**  `uc_eval (Gate.toUCom (expTopIdx …) (ehWindowInPlaceReduced …)) * cosetBandStateTwo … rAcc rY e`
    equals the double sum with each footprint carrying the per-term transformed values of
    `ehWindowInPlaceReduced_per_term`: the accumulator ← the CLEARED value, the multiplicand ← the forward
    output `V`, exponent `e` PRESERVED.  Both registers coset-represented (reviewer P1); a genuine `uc_eval`
    state theorem on the ACTUAL syntactic gate (reviewer P2).  ONE `uc_eval_toUCom_acts_on_basis` call (the
    gate is one well-typed `Gate` with the proven whole-gate basis action) distributed over the double sum —
    no budget hypothesis, the `% 2^bits` coset numerators kept literal exactly as in the per-term. -/
theorem ehWindowInPlaceReduced_on_cosetBandStateTwo
    (wE wM bits g_k g_kinv N numWin numExpWin cm rAcc rY e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) :
    uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
        (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
      * cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e
    = ∑ va ∈ cosetWindow (2 ^ bits) N cm rAcc, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
        ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
          f_to_vec (expTopIdx wE wM bits numWin numExpWin)
            (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
              (((vy : Nat) + runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM
                  (((va : Nat) + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM (vy : Nat))
                      numWin) % 2 ^ bits)) numWin) % 2 ^ bits)
              (((va : Nat) + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM (vy : Nat)) numWin)
                % 2 ^ bits)
              e) := by
  have hwt : Gate.WellTyped (expTopIdx wE wM bits numWin numExpWin)
      (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k) :=
    ehWindowInPlaceReduced_wellTyped wE wM bits g_k g_kinv N numWin numExpWin k _ hwEM hb1 hbits hk
      (le_refl _)
  unfold cosetBandStateTwo
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun va hva => ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun vy hvy => ?_)
  rw [Matrix.mul_smul, Matrix.mul_smul,
      FormalRV.BQAlgo.uc_eval_toUCom_acts_on_basis _ _ hwt _,
      ehWindowInPlaceReduced_per_term wE wM bits g_k g_kinv N numWin numExpWin (va : Nat) (vy : Nat)
        e k hwM hk hbits]

/-- **★★ Deliverable D — the PAIRED embedding** of an `(accumulator, multiplicand)` value pair into a
    footprint basis index (writes `p.1` into the augend band, `p.2` into the y-register band, exponent `e`
    fixed).  The two-register transport device: it moves BOTH register coordinates up to the full footprint
    `Fin (2^expTopIdx)`, so the joint Born algebra can be pushed to `Fin (2^bits) × Fin (2^bits)`. -/
noncomputable def bandEmbed2 (wE wM bits numWin numExpWin e : Nat)
    (p : Fin (2 ^ bits) × Fin (2 ^ bits)) : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin) :=
  ⟨funbool_to_nat (expTopIdx wE wM bits numWin numExpWin)
      (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat) e),
   funbool_to_nat_lt _ _⟩

/-- **★★ Deliverable D — the paired embedding is INJECTIVE** (given `numWin·wM = bits`, so the y-register
    band actually holds `bits` bits).  BOTH registers are recovered from the footprint funbool: `p.1` from
    the augend band (`writeReg_at`), `p.2` from the disjoint multiplicand band (`expMulInputOf_y` +
    `encodeReg_at`).  The augend/multiplicand band disjointness is what makes the pair recoverable. -/
theorem bandEmbed2_injective (wE wM bits numWin numExpWin e : Nat) (hbits : numWin * wM = bits) :
    Function.Injective (bandEmbed2 wE wM bits numWin numExpWin e) := by
  intro p p' hpp
  have htop : expTopIdx wE wM bits numWin numExpWin
      = 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE := rfl
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hidx : ∀ i, cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
      = 1 + 2 * (wE + wM) + 2 * i + 1 := fun _ => rfl
  have hinj : ∀ i j, i < bits → j < bits →
      cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
        = cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wE + wM)) i j h
  have hval := congrArg Fin.val hpp
  -- the two footprint funbools agree at every in-range position
  have hFG : ∀ q, q < expTopIdx wE wM bits numWin numExpWin →
      expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat) e q
        = expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (p'.1 : Nat) (p'.2 : Nat) e q := by
    intro q hq
    have h1 := FormalRV.Framework.funbool_to_nat_testBit
      (expTopIdx wE wM bits numWin numExpWin)
      (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat) e)
      (expTopIdx wE wM bits numWin numExpWin - 1 - q) (by omega)
    have h2 := FormalRV.Framework.funbool_to_nat_testBit
      (expTopIdx wE wM bits numWin numExpWin)
      (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (p'.1 : Nat) (p'.2 : Nat) e)
      (expTopIdx wE wM bits numWin numExpWin - 1 - q) (by omega)
    have harg : expTopIdx wE wM bits numWin numExpWin - 1
        - (expTopIdx wE wM bits numWin numExpWin - 1 - q) = q := by omega
    rw [harg] at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fun t => t.testBit (expTopIdx wE wM bits numWin numExpWin - 1 - q)) hval
  -- augend band recovers p.1
  have hfst : (p.1 : Nat) = (p'.1 : Nat) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < bits
    · have hp : cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
          < expTopIdx wE wM bits numWin numExpWin := by rw [hidx i]; omega
      have h := hFG _ hp
      unfold expMulInputAccOf at h
      rw [writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits _ _ hinj i hi,
          writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits _ _ hinj i hi] at h
      exact h
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le p.1.isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le p'.1.isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  -- multiplicand band recovers p.2
  have hyreg : ∀ (z v : Nat) i, i < bits →
      expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin z v e
          (1 + 2 * (wE + wM) + cuccaroAdder.span bits + i) = v.testBit i := by
    intro z v i hi
    unfold expMulInputAccOf
    rw [writeReg_frame _ _ _ _ _ (fun l _ heq => by rw [hidx l] at heq; omega),
        expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin v e _
          (by unfold ulookup_ctrl_idx; omega) (by omega)]
    exact encodeReg_at (1 + 2 * (wE + wM) + cuccaroAdder.span bits) (numWin * wM) v i (by omega)
  have hsnd : (p.2 : Nat) = (p'.2 : Nat) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < bits
    · have hp : 1 + 2 * (wE + wM) + cuccaroAdder.span bits + i
          < expTopIdx wE wM bits numWin numExpWin := by omega
      have h := hFG _ hp
      rw [hyreg (p.1 : Nat) (p.2 : Nat) i hi, hyreg (p'.1 : Nat) (p'.2 : Nat) i hi] at h
      exact h
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le p.2.isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le p'.2.isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  exact Prod.ext (Fin.ext hfst) (Fin.ext hsnd)

/-- **★ Deliverable B (Round 30/31) — named helper functions for the coupled in-place-multiply map**, matching
    EXACTLY the transformed register values in `ehWindowInPlaceReduced_on_cosetBandStateTwo`:
    `Sfwd vy` = forward window-sum on the multiplicand; `Vout va vy = (va + Sfwd vy) % 2^bits` = the RESULT
    register; `Sinv V` = inverse window-sum; `Cout va vy = (vy + Sinv (Vout va vy)) % 2^bits` = the CLEARED
    accumulator; `targetResidue` = `(g_k^{window e k}·rY) % N` = the y-register's ideal residue. -/
def Sfwd (wE wM g_k N numWin e k vy : Nat) : Nat :=
  runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM vy) numWin

def Vout (wE wM bits g_k N numWin e k va vy : Nat) : Nat :=
  (va + Sfwd wE wM g_k N numWin e k vy) % 2 ^ bits

def Sinv (wE wM g_kinv N numWin e k V : Nat) : Nat :=
  runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM V) numWin

def Cout (wE wM bits g_k g_kinv N numWin e k va vy : Nat) : Nat :=
  (vy + Sinv wE wM g_kinv N numWin e k (Vout wE wM bits g_k N numWin e k va vy)) % 2 ^ bits

def targetResidue (wE g_k N e k rY : Nat) : Nat := g_k ^ window wE e k * rY % N

/-- The state action, restated in the named helper functions (`Cout` in the accumulator, `Vout` in the
    multiplicand) — definitionally the RHS of `ehWindowInPlaceReduced_on_cosetBandStateTwo`. -/
theorem ehWindowInPlaceReduced_on_cosetBandStateTwo_helpers
    (wE wM bits g_k g_kinv N numWin numExpWin cm rAcc rY e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) :
    uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
        (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
      * cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e
    = ∑ va ∈ cosetWindow (2 ^ bits) N cm rAcc, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
        ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
          f_to_vec (expTopIdx wE wM bits numWin numExpWin)
            (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
              (Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat))
              (Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat)) e) :=
  ehWindowInPlaceReduced_on_cosetBandStateTwo wE wM bits g_k g_kinv N numWin numExpWin cm rAcc rY e k
    hwM hk hwEM hb1 hbits

/-- **★ Deliverable A (Round 32) — the forward window-sum is `< numWin·N`** (`runningSum_lt`). -/
theorem Sfwd_lt (wE wM g_k N numWin e k vy : Nat) (hN : 0 < N) (hnw : 0 < numWin) :
    Sfwd wE wM g_k N numWin e k vy < numWin * N :=
  runningSum_lt (cosetWindowConst (g_k ^ window wE e k % N) N wM vy) N
    (fun i => cosetWindowConst_lt _ N wM vy hN i) numWin hnw

/-- **★ Deliverable A (Round 32) — the inverse window-sum is `< numWin·N`** (`runningSum_lt`). -/
theorem Sinv_lt (wE wM g_kinv N numWin e k V : Nat) (hN : 0 < N) (hnw : 0 < numWin) :
    Sinv wE wM g_kinv N numWin e k V < numWin * N :=
  runningSum_lt (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM V) N
    (fun i => cosetWindowConst_lt _ N wM V hN i) numWin hnw

/-- **★★★ Deliverable A (Round 32) — the GOOD-COMPLEMENT SUBTRACTION lemma** (the crux arithmetic of the
    coupled inverse).  A coset-window rep `z ∈ W_r` that is OFF the wrap bad set (so its window index
    `z/N ∈ [numWin, 2^cm)`), minus a shift `S < numWin·N` whose residue completes `r'` to `r`
    (`(r' + S) % N = r`), lands in the coset window `W_r'` — no underflow, correct residue and window index.
    This is what makes `vy = za − Sinv zy ∈ W_rY` and `va = zy − Sfwd vy ∈ W₀` in the coupled inverse. -/
theorem sub_mem_cosetWindow (bits N cm numWin r r' S : Nat) (z w : Fin (2 ^ bits))
    (hN : 0 < N) (hr : r < N) (hr' : r' < N)
    (hz : z ∈ cosetWindow (2 ^ bits) N cm r) (hzbad : z ∉ accTopWrapBad bits N cm numWin)
    (hS : S < numWin * N) (hres : (r' + S) % N = r) (hw : (w : Nat) = (z : Nat) - S) :
    w ∈ cosetWindow (2 ^ bits) N cm r' := by
  obtain ⟨jz, hjz, hzval⟩ := (mem_cosetWindow (2 ^ bits) N cm r hN z).mp hz
  -- window index of z is jz; off-bad forces numWin ≤ jz
  have hzdiv : (z : Nat) / N = jz := by
    rw [hzval, Nat.add_mul_div_right r jz hN, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hjzlo : numWin ≤ jz := by
    by_contra hlt
    exact hzbad (by
      rw [accTopWrapBad, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl (by rw [hzdiv]; omega)⟩)
  -- decompose S = jS·N + rS with jS, rS FRESH variables (avoids omega's S/N vs jS*N disconnect)
  obtain ⟨jS, rS, hrSlt, hSeq⟩ : ∃ jS rS, rS < N ∧ S = jS * N + rS :=
    ⟨S / N, S % N, Nat.mod_lt _ hN, by rw [Nat.mul_comm]; exact (Nat.div_add_mod S N).symm⟩
  have hjSlt : jS < numWin := by
    by_contra h
    have hle : numWin * N ≤ jS * N := Nat.mul_le_mul (Nat.not_lt.mp h) (le_refl N)
    omega
  -- residue: (r' + rS) is r or r + N
  have hmod : (r' + rS) % N = r := by
    have hh : (r' + S) % N = (r' + rS) % N := by
      rw [hSeq, show r' + (jS * N + rS) = r' + rS + jS * N by ring, Nat.add_mul_mod_self_right]
    rw [← hh]; exact hres
  rw [mem_cosetWindow (2 ^ bits) N cm r' hN w]
  rcases Nat.lt_or_ge (r' + rS) N with hlt | hge
  · -- case A: r' + rS = r, window index jz - jS
    have hcase : r' + rS = r := by rw [← Nat.mod_eq_of_lt hlt]; exact hmod
    have hkey : (jz - jS) * N + jS * N = jz * N := by rw [← Nat.add_mul]; congr 1; omega
    refine ⟨jz - jS, by omega, ?_⟩
    have hsum : r' + (jz - jS) * N + S = (z : Nat) := by rw [hzval, hSeq, ← hkey]; omega
    omega
  · -- case B: r' + rS = r + N, window index jz - jS - 1
    have hcase : r' + rS = r + N := by
      have h1 : (r' + rS) % N = r' + rS - N := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hmod; omega
    have hkey : (jz - jS - 1) * N + jS * N + N = jz * N := by
      rw [show (jz - jS - 1) * N + jS * N + N = (jz - jS - 1 + jS + 1) * N by
            rw [Nat.add_mul, Nat.add_mul, one_mul]]
      congr 1; omega
    refine ⟨jz - jS - 1, by omega, ?_⟩
    have hsum : r' + (jz - jS - 1) * N + S = (z : Nat) := by rw [hzval, hSeq, ← hkey]; omega
    omega

/-- **★ Deliverable A (Round 32) — a coset-window rep OFF the wrap bad set is `≥ numWin·N`** (its window
    index `≥ numWin`).  This gives the no-underflow bounds `Sinv zy ≤ za` and `Sfwd vy ≤ zy` in the
    coupled inverse (the shifts are `< numWin·N`). -/
theorem off_bad_ge (bits N cm numWin r : Nat) (z : Fin (2 ^ bits)) (hN : 0 < N) (hr : r < N)
    (hz : z ∈ cosetWindow (2 ^ bits) N cm r) (hzbad : z ∉ accTopWrapBad bits N cm numWin) :
    numWin * N ≤ (z : Nat) := by
  obtain ⟨jz, hjz, hzval⟩ := (mem_cosetWindow (2 ^ bits) N cm r hN z).mp hz
  have hzdiv : (z : Nat) / N = jz := by
    rw [hzval, Nat.add_mul_div_right r jz hN, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hjzlo : numWin ≤ jz := by
    by_contra hlt
    exact hzbad (by
      rw [accTopWrapBad, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl (by rw [hzdiv]; exact Nat.not_le.mp hlt)⟩)
  calc numWin * N ≤ jz * N := Nat.mul_le_mul hjzlo (le_refl N)
    _ ≤ (z : Nat) := by rw [hzval]; omega

/-- **★★★ Deliverable B (Round 32) — the coupled-inverse EXISTENCE (⟸ direction of the output bijection).**
    For a GOOD output pair `(za, zy)` — `za ∈ W₀`, `zy ∈ W_targetResidue`, both OFF the wrap bad set — there
    exists a good input pair `(va ∈ W₀, vy ∈ W_rY)` with `Cout va vy = za` and `Vout va vy = zy`.  The explicit
    inverse from the header: `vy = za − Sinv zy`, `va = zy − Sfwd vy`.  The window memberships are the
    good-complement subtraction lemma (`sub_mem_cosetWindow`) with the residues from `clearing_residue_modY`
    (for `vy ≡ rY`) and `foldShift_modEq_mul` (for `va ≡ 0`); the inverse pairing is `pow_inv_pairing hgg`;
    the no-underflow bounds are `off_bad_ge` + `Sinv_lt`/`Sfwd_lt`. -/
theorem twoCoset_good_output_preimage
    (wE wM bits g_k g_kinv N numWin cm rY e k : Nat) (za zy : Fin (2 ^ bits))
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hrY : rY < N)
    (hgg : g_k * g_kinv % N = 1)
    (hza : za ∈ cosetWindow (2 ^ bits) N cm 0)
    (hzy : zy ∈ cosetWindow (2 ^ bits) N cm (targetResidue wE g_k N e k rY))
    (hzabad : za ∉ accTopWrapBad bits N cm numWin)
    (hzybad : zy ∉ accTopWrapBad bits N cm numWin) :
    ∃ va ∈ cosetWindow (2 ^ bits) N cm 0, ∃ vy ∈ cosetWindow (2 ^ bits) N cm rY,
      Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat) = (za : Nat)
      ∧ Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat) = (zy : Nat) := by
  have htlt : targetResidue wE g_k N e k rY < N := Nat.mod_lt _ hN
  have h2b : (2 ^ wM) ^ numWin = 2 ^ bits := by rw [← pow_mul, Nat.mul_comm wM numWin, hbits]
  have hinv := pow_inv_pairing g_k g_kinv N (window wE e k) hgg
  -- zy residue = target, zy < (2^wM)^numWin
  have hzyres : (zy : Nat) % N = targetResidue wE g_k N e k rY := by
    obtain ⟨j, _, hval⟩ := (mem_cosetWindow (2 ^ bits) N cm _ hN zy).mp hzy
    rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htlt]
  have hzyVmod : (zy : Nat) % N = g_k ^ window wE e k % N * rY % N := by
    rw [hzyres]; unfold targetResidue
    exact Nat.ModEq.mul_right rY (Nat.mod_modEq _ N).symm
  -- vy = za - Sinv zy
  have hSinvlt : Sinv wE wM g_kinv N numWin e k (zy : Nat) < numWin * N :=
    Sinv_lt wE wM g_kinv N numWin e k _ hN hnw
  have hzage : numWin * N ≤ (za : Nat) := off_bad_ge bits N cm numWin 0 za hN hN hza hzabad
  have hclear : (rY + Sinv wE wM g_kinv N numWin e k (zy : Nat)) % N = 0 :=
    ehWindowInPlaceReduced_clearing_residue_modY wE wM N g_k g_kinv numWin rY (zy : Nat) e k hN
      (by rw [h2b]; exact zy.isLt) hzyVmod hinv
  have hvy_lt : (za : Nat) - Sinv wE wM g_kinv N numWin e k (zy : Nat) < 2 ^ bits := by
    have := za.isLt; omega
  set vy : Fin (2 ^ bits) := ⟨(za : Nat) - Sinv wE wM g_kinv N numWin e k (zy : Nat), hvy_lt⟩ with hvydef
  have hvy_mem : vy ∈ cosetWindow (2 ^ bits) N cm rY :=
    sub_mem_cosetWindow bits N cm numWin 0 rY (Sinv wE wM g_kinv N numWin e k (zy : Nat)) za vy
      hN hN hrY hza hzabad hSinvlt hclear rfl
  -- vy residue = rY, then Sfwd vy residue = target
  have hvyres : (vy : Nat) % N = rY := by
    obtain ⟨j, _, hval⟩ := (mem_cosetWindow (2 ^ bits) N cm rY hN vy).mp hvy_mem
    rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrY]
  have hSfwdres : Sfwd wE wM g_k N numWin e k (vy : Nat) % N = targetResidue wE g_k N e k rY := by
    have h1 : Sfwd wE wM g_k N numWin e k (vy : Nat) % N = g_k ^ window wE e k % N * (vy : Nat) % N :=
      foldShift_modEq_mul (g_k ^ window wE e k) N wM numWin (vy : Nat) hN (by rw [h2b]; exact vy.isLt)
    rw [h1]; unfold targetResidue
    have h2 : (vy : Nat) ≡ rY [MOD N] := by
      show (vy : Nat) % N = rY % N
      rw [hvyres, Nat.mod_eq_of_lt hrY]
    exact (Nat.mod_modEq (g_k ^ window wE e k) N).mul h2
  -- va = zy - Sfwd vy
  have hSfwdlt : Sfwd wE wM g_k N numWin e k (vy : Nat) < numWin * N :=
    Sfwd_lt wE wM g_k N numWin e k _ hN hnw
  have hzyge : numWin * N ≤ (zy : Nat) := off_bad_ge bits N cm numWin _ zy hN htlt hzy hzybad
  have hva_lt : (zy : Nat) - Sfwd wE wM g_k N numWin e k (vy : Nat) < 2 ^ bits := by
    have := zy.isLt; omega
  set va : Fin (2 ^ bits) := ⟨(zy : Nat) - Sfwd wE wM g_k N numWin e k (vy : Nat), hva_lt⟩ with hvadef
  have hva_mem : va ∈ cosetWindow (2 ^ bits) N cm 0 :=
    sub_mem_cosetWindow bits N cm numWin (targetResidue wE g_k N e k rY) 0
      (Sfwd wE wM g_k N numWin e k (vy : Nat)) zy va hN htlt hN hzy hzybad hSfwdlt
      (by rw [Nat.zero_add]; exact hSfwdres) rfl
  -- map identities
  have hVout : Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat) = (zy : Nat) := by
    unfold Vout
    rw [show (va : Nat) + Sfwd wE wM g_k N numWin e k (vy : Nat) = (zy : Nat) by
          simp only [hvadef]; omega, Nat.mod_eq_of_lt zy.isLt]
  have hCout : Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat) = (za : Nat) := by
    unfold Cout
    rw [hVout, show (vy : Nat) + Sinv wE wM g_kinv N numWin e k (zy : Nat) = (za : Nat) by
          simp only [hvydef]; omega, Nat.mod_eq_of_lt za.isLt]
  exact ⟨va, hva_mem, vy, hvy_mem, hCout, hVout⟩

/-- **★★★ Deliverable A (Round 33) — the coupled-inverse UNIQUENESS / ⟹ direction (forward wrap analysis).**
    ANY input pair `(va ∈ W₀, vy ∈ W_rY)` mapping to a GOOD output `(za, zy)` (both off the wrap bad set)
    FORCES the output into the ideal windows (`za ∈ W₀`, `zy ∈ W_targetResidue`) AND equals the explicit
    inverse (`vy = za − Sinv zy`, `va = zy − Sfwd vy`).  The crux is the wrap analysis: if the forward step
    wrapped (`va + Sfwd vy ≥ 2^bits`) the output `zy` would be `< numWin·N`, i.e. in the BOTTOM bad band —
    contradicting `zy` off-bad; likewise for the inverse step and `za`.  So no wrap, the shifts are exact, and
    the good-complement window bounds (`va < 2^cm·N`, `vy < 2^cm·N`) + off-bad force the windows. -/
theorem twoCoset_good_output_preimage_forced
    (wE wM bits g_k g_kinv N numWin cm rY e k : Nat) (za zy va vy : Fin (2 ^ bits))
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hrY : rY < N)
    (hfit : numWin * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1)
    (hva : va ∈ cosetWindow (2 ^ bits) N cm 0) (hvy : vy ∈ cosetWindow (2 ^ bits) N cm rY)
    (hzabad : za ∉ accTopWrapBad bits N cm numWin) (hzybad : zy ∉ accTopWrapBad bits N cm numWin)
    (hCout : Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat) = (za : Nat))
    (hVout : Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat) = (zy : Nat)) :
    za ∈ cosetWindow (2 ^ bits) N cm 0
    ∧ zy ∈ cosetWindow (2 ^ bits) N cm (targetResidue wE g_k N e k rY)
    ∧ (vy : Nat) = (za : Nat) - Sinv wE wM g_kinv N numWin e k (zy : Nat)
    ∧ (va : Nat) = (zy : Nat) - Sfwd wE wM g_k N numWin e k (vy : Nat) := by
  have htlt : targetResidue wE g_k N e k rY < N := Nat.mod_lt _ hN
  have h2b : (2 ^ wM) ^ numWin = 2 ^ bits := by rw [← pow_mul, Nat.mul_comm wM numWin, hbits]
  have hinv := pow_inv_pairing g_k g_kinv N (window wE e k) hgg
  -- window bounds and residues of the inputs
  obtain ⟨ja, hja, hvaval⟩ := (mem_cosetWindow (2 ^ bits) N cm 0 hN va).mp hva
  obtain ⟨jy, hjy, hvyval⟩ := (mem_cosetWindow (2 ^ bits) N cm rY hN vy).mp hvy
  have hva0 : (va : Nat) % N = 0 := by rw [hvaval, Nat.zero_add, Nat.mul_mod_left]
  have hvyres : (vy : Nat) % N = rY := by rw [hvyval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrY]
  have hvalt : (va : Nat) < 2 ^ cm * N := by
    rw [hvaval, Nat.zero_add]; exact mul_lt_mul_of_pos_right hja hN
  have hvylt : (vy : Nat) < 2 ^ cm * N := by
    rw [hvyval]; have h : (jy + 1) * N ≤ 2 ^ cm * N := Nat.mul_le_mul (by omega) (le_refl N)
    rw [Nat.add_mul, one_mul] at h; omega
  have hSfwdlt : Sfwd wE wM g_k N numWin e k (vy : Nat) < numWin * N := Sfwd_lt wE wM g_k N numWin e k _ hN hnw
  have hSinvlt : Sinv wE wM g_kinv N numWin e k (zy : Nat) < numWin * N := Sinv_lt wE wM g_kinv N numWin e k _ hN hnw
  have hSfwdres : Sfwd wE wM g_k N numWin e k (vy : Nat) % N = targetResidue wE g_k N e k rY := by
    have h1 : Sfwd wE wM g_k N numWin e k (vy : Nat) % N = g_k ^ window wE e k % N * (vy : Nat) % N :=
      foldShift_modEq_mul (g_k ^ window wE e k) N wM numWin (vy : Nat) hN (by rw [h2b]; exact vy.isLt)
    rw [h1]; unfold targetResidue
    have h2 : (vy : Nat) ≡ rY [MOD N] := by show (vy : Nat) % N = rY % N; rw [hvyres, Nat.mod_eq_of_lt hrY]
    exact (Nat.mod_modEq (g_k ^ window wE e k) N).mul h2
  have hVd : Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat)
      = ((va : Nat) + Sfwd wE wM g_k N numWin e k (vy : Nat)) % 2 ^ bits := rfl
  -- FORWARD no-wrap: Vout = va + Sfwd vy = zy (else zy in bottom bad band)
  have hnowrapV : (va : Nat) + Sfwd wE wM g_k N numWin e k (vy : Nat) < 2 ^ bits := by
    by_contra h
    have hzysmall : (zy : Nat) < numWin * N := by
      rw [← hVout, hVd, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := va.isLt; omega)]
      have := va.isLt; omega
    exact hzybad (by
      rw [accTopWrapBad, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hzysmall))⟩)
  have hVeq : (va : Nat) + Sfwd wE wM g_k N numWin e k (vy : Nat) = (zy : Nat) := by
    rw [hVd, Nat.mod_eq_of_lt hnowrapV] at hVout; exact hVout
  -- Cout in terms of Sinv zy
  have hCval : Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat)
      = ((vy : Nat) + Sinv wE wM g_kinv N numWin e k (zy : Nat)) % 2 ^ bits := by
    have hd : Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat)
        = ((vy : Nat) + Sinv wE wM g_kinv N numWin e k
            (Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat))) % 2 ^ bits := rfl
    rw [hd, hVout]
  -- INVERSE no-wrap: Cout = vy + Sinv zy = za (else za in bottom bad band)
  have hnowrapC : (vy : Nat) + Sinv wE wM g_kinv N numWin e k (zy : Nat) < 2 ^ bits := by
    by_contra h
    have hzasmall : (za : Nat) < numWin * N := by
      rw [← hCout, hCval, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := vy.isLt; omega)]
      have := vy.isLt; omega
    exact hzabad (by
      rw [accTopWrapBad, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hzasmall))⟩)
  have hCeq : (vy : Nat) + Sinv wE wM g_kinv N numWin e k (zy : Nat) = (za : Nat) := by
    rw [← hCout, hCval, Nat.mod_eq_of_lt hnowrapC]
  -- zy ∈ W_target
  have hzyres : (zy : Nat) % N = targetResidue wE g_k N e k rY := by
    rw [← hVeq, Nat.add_mod, hva0, Nat.zero_add, Nat.mod_mod, hSfwdres]
  have hzy_mem : zy ∈ cosetWindow (2 ^ bits) N cm (targetResidue wE g_k N e k rY) := by
    have hb : (zy : Nat) < (2 ^ cm + numWin) * N := by rw [← hVeq, Nat.add_mul]; omega
    have h1 : (zy : Nat) / N < 2 ^ cm + numWin :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb)
    have hzydiv : (zy : Nat) / N < 2 ^ cm := by
      by_contra hge
      exact hzybad (by
        rw [accTopWrapBad, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inr ⟨Nat.not_lt.mp hge, h1⟩⟩)
    rw [mem_cosetWindow (2 ^ bits) N cm _ hN zy]
    refine ⟨(zy : Nat) / N, hzydiv, ?_⟩
    conv_lhs => rw [← Nat.div_add_mod (zy : Nat) N, hzyres]
    rw [Nat.mul_comm]; omega
  -- za ∈ W_0
  have hclear : (rY + Sinv wE wM g_kinv N numWin e k (zy : Nat)) % N = 0 := by
    have hzyVmod : (zy : Nat) % N = g_k ^ window wE e k % N * rY % N := by
      rw [hzyres]; unfold targetResidue; exact Nat.ModEq.mul_right rY (Nat.mod_modEq _ N).symm
    exact ehWindowInPlaceReduced_clearing_residue_modY wE wM N g_k g_kinv numWin rY (zy : Nat) e k hN
      (by rw [h2b]; exact zy.isLt) hzyVmod hinv
  have hzares : (za : Nat) % N = 0 := by
    have hvyme : (vy : Nat) ≡ rY [MOD N] := by
      show (vy : Nat) % N = rY % N; rw [hvyres, Nat.mod_eq_of_lt hrY]
    rw [← hCeq]
    calc ((vy : Nat) + Sinv wE wM g_kinv N numWin e k (zy : Nat)) % N
        = (rY + Sinv wE wM g_kinv N numWin e k (zy : Nat)) % N := hvyme.add_right _
      _ = 0 := hclear
  have hza_mem : za ∈ cosetWindow (2 ^ bits) N cm 0 := by
    have hb : (za : Nat) < (2 ^ cm + numWin) * N := by rw [← hCeq, Nat.add_mul]; omega
    have h1 : (za : Nat) / N < 2 ^ cm + numWin :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb)
    have hzadiv : (za : Nat) / N < 2 ^ cm := by
      by_contra hge
      exact hzabad (by
        rw [accTopWrapBad, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inr ⟨Nat.not_lt.mp hge, h1⟩⟩)
    rw [mem_cosetWindow (2 ^ bits) N cm _ hN za]
    refine ⟨(za : Nat) / N, hzadiv, ?_⟩
    conv_lhs => rw [← Nat.div_add_mod (za : Nat) N, hzares]
    rw [Nat.mul_comm]; omega
  exact ⟨hza_mem, hzy_mem, by omega, by omega⟩

/-- **★★ Deliverable A — the JOINT two-register wrap bad set.**  A pair `(za, zy)` is bad iff EITHER the
    accumulator coordinate `za` OR the multiplicand coordinate `zy` is in the single-register universal
    top/bottom-wrap set `accTopWrapBad` — the product/union `(accTopWrapBad ×ˢ univ) ∪ (univ ×ˢ accTopWrapBad)`.
    Its footprint image is `jointWrapBad2.image (bandEmbed2 …)`.  Both single-register masses are `≤ numWin/2^cm`
    (`cosetState_bornWeightOn_accTopWrapBad_le`), so the joint per-state bad mass is `≤ 2·numWin/2^cm`. -/
def jointWrapBad2 (bits N cm numWin : Nat) : Finset (Fin (2 ^ bits) × Fin (2 ^ bits)) :=
  (accTopWrapBad bits N cm numWin ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ accTopWrapBad bits N cm numWin)

/-- **★★ Deliverable B — the two-coset amplitude classifier (embedded index).**  Via `bandEmbed2_injective`,
    the two-coset band state's amplitude at the paired index `bandEmbed2 e (za, zy)` is the product uniform
    amplitude `(1/√2^cm)²` exactly when BOTH coordinates lie in their coset windows, and `0` otherwise —
    the double sum collapses on the single term `(va, vy) = (za, zy)`.  Reuses `bandEmbed2_injective`; no
    ad-hoc Born algebra. -/
theorem cosetBandStateTwo_apply_embed2 (wE wM bits numWin numExpWin N cm rAcc rY e : Nat)
    (hbits : numWin * wM = bits) (za zy : Fin (2 ^ bits)) :
    cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e
        (bandEmbed2 wE wM bits numWin numExpWin e (za, zy)) 0
      = (if za ∈ cosetWindow (2 ^ bits) N cm rAcc ∧ zy ∈ cosetWindow (2 ^ bits) N cm rY
          then ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) else 0) := by
  unfold cosetBandStateTwo
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have key : ∀ (va vy : Fin (2 ^ bits)),
      f_to_vec (expTopIdx wE wM bits numWin numExpWin)
          (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (va : Nat) (vy : Nat) e)
          (bandEmbed2 wE wM bits numWin numExpWin e (za, zy)) 0
        = (if va = za ∧ vy = zy then (1 : ℂ) else 0) := by
    intro va vy
    unfold f_to_vec
    rw [basis_vector_apply]
    congr 1
    apply propext
    constructor
    · intro h
      have hbe : bandEmbed2 wE wM bits numWin numExpWin e (za, zy)
          = bandEmbed2 wE wM bits numWin numExpWin e (va, vy) := Fin.ext h
      have := bandEmbed2_injective wE wM bits numWin numExpWin e hbits hbe
      exact ⟨(Prod.ext_iff.mp this).1.symm, (Prod.ext_iff.mp this).2.symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [key, mul_ite, mul_one, mul_zero]
  by_cases hcond : za ∈ cosetWindow (2 ^ bits) N cm rAcc ∧ zy ∈ cosetWindow (2 ^ bits) N cm rY
  · obtain ⟨hza, hzy⟩ := hcond
    rw [if_pos ⟨hza, hzy⟩, Finset.sum_eq_single za]
    · rw [Finset.sum_eq_single zy]
      · rw [if_pos ⟨rfl, rfl⟩]
      · intro vy _ hvyne; rw [if_neg]; rintro ⟨_, h⟩; exact hvyne h
      · intro h; exact absurd hzy h
    · intro va _ hvane
      apply Finset.sum_eq_zero; intro vy _; rw [if_neg]; rintro ⟨h, _⟩; exact hvane h
    · intro h; exact absurd hza h
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero; intro va hva
    apply Finset.sum_eq_zero; intro vy hvy
    rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hcond ⟨hva, hvy⟩

/-- **★★ Deliverable B — the two-coset band state VANISHES off the paired embedding.**  At any footprint
    index that is not `bandEmbed2 e (va, vy)` for some pair, the amplitude is `0` (every summand is a basis
    vector supported on its own paired index).  Together with `cosetBandStateTwo_apply_embed2` this is the
    full support characterization needed to compare physical vs ideal off the joint bad set. -/
theorem cosetBandStateTwo_apply_offEmbed2 (wE wM bits numWin numExpWin N cm rAcc rY e : Nat)
    (i : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin))
    (hi : ∀ va vy : Fin (2 ^ bits), i ≠ bandEmbed2 wE wM bits numWin numExpWin e (va, vy)) :
    cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e i 0 = 0 := by
  unfold cosetBandStateTwo
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero; intro va _
  apply Finset.sum_eq_zero; intro vy _
  rw [show f_to_vec (expTopIdx wE wM bits numWin numExpWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (va : Nat) (vy : Nat) e) i 0 = 0 from
      basis_vector_apply_ne _ _ i 0 (fun habs => hi va vy (Fin.ext habs)), mul_zero, mul_zero]

/-- **★★ Deliverable C — the good-output RESIDUES at coset representatives.**  For a coset-0 accumulator rep
    `va ∈ cosetWindow … 0` and a residue-`rY` multiplicand rep `vy ∈ cosetWindow … rY`, OFF the wrap bad set
    (the forward/inverse fit budgets hold), the per-term output pair `(cleared, V)` sits at the IDEAL residues:
    the RESULT register `V ≡ (g_k^{window e k}·rY) % N`, the CLEARED accumulator `≡ 0 (mod N)`.  Combines
    `ehWindowInPlaceReduced_per_term_residues` with the coset-membership facts (`va ≡ 0`, `vy ≡ rY (mod N)`).
    This identifies the ideal two-coset target `cosetBandStateTwo … 0 ((g_k^{window e k}·rY) % N) e` — the
    residue core of the off-bad agreement (the remaining seam being the coupled-map bijection, see header). -/
theorem ehWindowInPlaceReduced_twoCoset_good_output_residues
    (wE wM bits g_k g_kinv N numWin numExpWin cm rY e k : Nat) (va vy : Fin (2 ^ bits))
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hrY : rY < N)
    (hva : va ∈ cosetWindow (2 ^ bits) N cm 0) (hvy : vy ∈ cosetWindow (2 ^ bits) N cm rY)
    (hbudgetF : (va : Nat) + numWin * N ≤ 2 ^ bits) (hbudgetI : (vy : Nat) + numWin * N ≤ 2 ^ bits)
    (hgg : g_k * g_kinv % N = 1) :
    (((va : Nat) + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM (vy : Nat)) numWin) % 2 ^ bits)
          % N = g_k ^ window wE e k * rY % N
    ∧ (((vy : Nat) + runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM
          (((va : Nat) + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM (vy : Nat)) numWin)
            % 2 ^ bits)) numWin) % 2 ^ bits) % N = 0 := by
  have hva0 : (va : Nat) % N = 0 := by
    obtain ⟨j, _, hval⟩ := (mem_cosetWindow (2 ^ bits) N cm 0 hN va).mp hva
    rw [hval]; simp
  have hvyR : (vy : Nat) ≡ rY [MOD N] := by
    obtain ⟨j, _, hval⟩ := (mem_cosetWindow (2 ^ bits) N cm rY hN vy).mp hvy
    show (vy : Nat) % N = rY % N
    rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrY]
  obtain ⟨hV, hcl⟩ := ehWindowInPlaceReduced_per_term_residues wE wM bits g_k g_kinv N numWin numExpWin
    (va : Nat) (vy : Nat) e k hbits hN hnw hbudgetF hva0 hbudgetI hgg
  refine ⟨?_, hcl⟩
  rw [hV]
  exact (Nat.mod_modEq _ _).mul hvyR

/-- **★★★ Deliverable B (Round 33) — the PHYSICAL amplitude classifier, off the joint bad set.**  The genuine
    physical post-state `uc_eval (Gate.toUCom … (ehWindowInPlaceReduced …)) * cosetBandStateTwo … 0 rY e`
    evaluated at `bandEmbed2 e (za,zy)` OFF `jointWrapBad2` EQUALS the ideal two-coset amplitude
    `cosetBandStateTwo … 0 (targetResidue …) e` at the same index.  The physical amplitude is `cf²·#preimages`
    (each footprint is a paired basis vector, via `bandEmbed2` injectivity), and by the now-complete coupled
    bijection (`twoCoset_good_output_preimage` ⟸ + `_forced` ⟹) `#preimages = [za∈W₀ ∧ zy∈W_target]` — exactly
    the ideal amplitude (`cosetBandStateTwo_apply_embed2`).  No new Born algebra — the state action + a finite
    sum collapse over the unique preimage. -/
theorem twoCoset_phys_apply_embed2
    (wE wM bits g_k g_kinv N numWin numExpWin cm rY e k : Nat) (za zy : Fin (2 ^ bits))
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hrY : rY < N)
    (hfit : numWin * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1)
    (hbad : (za, zy) ∉ jointWrapBad2 bits N cm numWin) :
    (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
          (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
        * cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 rY e)
        (bandEmbed2 wE wM bits numWin numExpWin e (za, zy)) 0
      = cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (targetResidue wE g_k N e k rY) e
        (bandEmbed2 wE wM bits numWin numExpWin e (za, zy)) 0 := by
  have hzabad : za ∉ accTopWrapBad bits N cm numWin := fun h =>
    hbad (by rw [jointWrapBad2, Finset.mem_union]
             exact Or.inl (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩))
  have hzybad : zy ∉ accTopWrapBad bits N cm numWin := fun h =>
    hbad (by rw [jointWrapBad2, Finset.mem_union]
             exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩))
  rw [cosetBandStateTwo_apply_embed2 wE wM bits numWin numExpWin N cm 0
        (targetResidue wE g_k N e k rY) e hbits za zy,
      ehWindowInPlaceReduced_on_cosetBandStateTwo_helpers wE wM bits g_k g_kinv N numWin numExpWin cm 0
        rY e k hwM hk hwEM hb1 hbits]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hkey : ∀ (va vy : Fin (2 ^ bits)),
      f_to_vec (expTopIdx wE wM bits numWin numExpWin)
          (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
            (Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat))
            (Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat)) e)
          (bandEmbed2 wE wM bits numWin numExpWin e (za, zy)) 0
        = if (Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat) = (za : Nat)
              ∧ Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat) = (zy : Nat))
            then (1 : ℂ) else 0 := by
    intro va vy
    have hClt : Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat) < 2 ^ bits :=
      Nat.mod_lt _ (by positivity)
    have hVlt : Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat) < 2 ^ bits :=
      Nat.mod_lt _ (by positivity)
    unfold f_to_vec
    rw [basis_vector_apply]
    congr 1
    apply propext
    constructor
    · intro h
      have hbe : bandEmbed2 wE wM bits numWin numExpWin e (za, zy)
          = bandEmbed2 wE wM bits numWin numExpWin e (⟨_, hClt⟩, ⟨_, hVlt⟩) := Fin.ext h
      have heq := bandEmbed2_injective wE wM bits numWin numExpWin e hbits hbe
      exact ⟨(congrArg (fun p => (p.1 : Nat)) heq).symm, (congrArg (fun p => (p.2 : Nat)) heq).symm⟩
    · rintro ⟨h1, h2⟩
      show funbool_to_nat (expTopIdx wE wM bits numWin numExpWin)
          (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (za : Nat) (zy : Nat) e)
        = funbool_to_nat (expTopIdx wE wM bits numWin numExpWin)
          (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
            (Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat))
            (Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat)) e)
      rw [h1, h2]
  simp only [hkey, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_product']
  by_cases hc : za ∈ cosetWindow (2 ^ bits) N cm 0
      ∧ zy ∈ cosetWindow (2 ^ bits) N cm (targetResidue wE g_k N e k rY)
  · rw [if_pos hc]
    obtain ⟨hzaW, hzyW⟩ := hc
    obtain ⟨va₀, hva₀, vy₀, hvy₀, hC₀, hV₀⟩ := twoCoset_good_output_preimage wE wM bits g_k g_kinv N
      numWin cm rY e k za zy hbits hN hnw hrY hgg hzaW hzyW hzabad hzybad
    rw [Finset.sum_eq_single_of_mem (va₀, vy₀) (Finset.mem_product.mpr ⟨hva₀, hvy₀⟩)]
    · rw [if_pos ⟨hC₀, hV₀⟩]
    · rintro ⟨va, vy⟩ hmem hne
      rw [if_neg]
      rintro ⟨hC, hV⟩
      obtain ⟨hva_mem, hvy_mem⟩ := Finset.mem_product.mp hmem
      obtain ⟨_, _, hvyeq, hvaeq⟩ := twoCoset_good_output_preimage_forced wE wM bits g_k g_kinv N numWin
        cm rY e k za zy va vy hbits hN hnw hrY hfit hgg hva_mem hvy_mem hzabad hzybad hC hV
      obtain ⟨_, _, hvyeq0, hvaeq0⟩ := twoCoset_good_output_preimage_forced wE wM bits g_k g_kinv N numWin
        cm rY e k za zy va₀ vy₀ hbits hN hnw hrY hfit hgg hva₀ hvy₀ hzabad hzybad hC₀ hV₀
      apply hne
      have hvyeq' : (vy : Nat) = (vy₀ : Nat) := by rw [hvyeq, hvyeq0]
      have hvaeq' : (va : Nat) = (va₀ : Nat) := by rw [hvaeq, hvaeq0, hvyeq']
      exact Prod.ext (Fin.ext hvaeq') (Fin.ext hvyeq')
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    rintro ⟨va, vy⟩ hmem
    rw [if_neg]
    rintro ⟨hC, hV⟩
    obtain ⟨hva_mem, hvy_mem⟩ := Finset.mem_product.mp hmem
    obtain ⟨hza_mem, hzy_mem, _, _⟩ := twoCoset_good_output_preimage_forced wE wM bits g_k g_kinv N numWin
      cm rY e k za zy va vy hbits hN hnw hrY hfit hgg hva_mem hvy_mem hzabad hzybad hC hV
    exact hc ⟨hza_mem, hzy_mem⟩

/-- **★★★ Deliverable C (Round 33) — THE ONE-PASS TWO-COSET OFF-BAD AGREEMENT, on the actual syntactic gate.**
    OFF the joint wrap bad set `(jointWrapBad2 …).image (bandEmbed2 …)`, the genuine physical post-state
    `uc_eval (Gate.toUCom … (ehWindowInPlaceReduced …)) * cosetBandStateTwo … 0 rY e` (BOTH registers
    coset-represented, accumulator residue `0`, multiplicand residue `rY`) AGREES entrywise with the ideal
    two-coset state `cosetBandStateTwo … 0 (targetResidue …) e` (accumulator residue `0`, multiplicand residue
    `(g_k^{window e k}·rY) % N`).  Embedded good indices via the physical amplitude classifier
    (`twoCoset_phys_apply_embed2`); non-paired indices vanish on BOTH sides.  This is the theorem the
    downstream QFT transfer / `DataRelabelAgreeOff` consumes. -/
theorem ehWindowInPlaceReduced_onePass_twoCoset_offBad_univ
    (wE wM bits g_k g_kinv N numWin numExpWin cm rY e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hrY : rY < N)
    (hfit : numWin * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1) :
    ∀ i, i ∉ (jointWrapBad2 bits N cm numWin).image (bandEmbed2 wE wM bits numWin numExpWin e) →
      (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
          * cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 rY e) i 0
        = cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (targetResidue wE g_k N e k rY) e i 0 := by
  intro i hi
  by_cases hex : ∃ p : Fin (2 ^ bits) × Fin (2 ^ bits), i = bandEmbed2 wE wM bits numWin numExpWin e p
  · obtain ⟨p, rfl⟩ := hex
    have hbad : p ∉ jointWrapBad2 bits N cm numWin := fun h => hi (Finset.mem_image_of_mem _ h)
    exact twoCoset_phys_apply_embed2 wE wM bits g_k g_kinv N numWin numExpWin cm rY e k p.1 p.2
      hwM hk hwEM hb1 hbits hN hnw hrY hfit hgg hbad
  · simp only [not_exists] at hex
    rw [cosetBandStateTwo_apply_offEmbed2 wE wM bits numWin numExpWin N cm 0
          (targetResidue wE g_k N e k rY) e i (fun va vy => hex (va, vy)),
        ehWindowInPlaceReduced_on_cosetBandStateTwo_helpers wE wM bits g_k g_kinv N numWin numExpWin cm 0
          rY e k hwM hk hwEM hb1 hbits]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero; intro va _
    apply Finset.sum_eq_zero; intro vy _
    have hClt : Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat) < 2 ^ bits :=
      Nat.mod_lt _ (by positivity)
    have hVlt : Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat) < 2 ^ bits :=
      Nat.mod_lt _ (by positivity)
    rw [show f_to_vec (expTopIdx wE wM bits numWin numExpWin)
          (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
            (Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat))
            (Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat)) e) i 0 = 0 from
        basis_vector_apply_ne _ _ i 0 (fun habs => hex (⟨_, hClt⟩, ⟨_, hVlt⟩) (Fin.ext habs)),
        mul_zero, mul_zero]

/-- The two-coset band state's per-index Born weight FACTORS into the two single-register `cosetState`
    Born weights: `‖cosetBandStateTwo … rAcc rY e (bandEmbed2 e (za,zy))‖² = ‖cosetState rAcc za‖²·‖cosetState rY zy‖²`.
    (`‖(1/√2^cm)²‖² = (1/2^cm)² = ‖cosetState rAcc za‖·‖cosetState rY zy‖` on the paired-window support.) -/
theorem cosetBandStateTwo_normSq_embed2_factor (wE wM bits numWin numExpWin N cm rAcc rY e : Nat)
    (hbits : numWin * wM = bits) (za zy : Fin (2 ^ bits)) :
    Complex.normSq (cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e
        (bandEmbed2 wE wM bits numWin numExpWin e (za, zy)) 0)
      = Complex.normSq (cosetState (2 ^ bits) N cm rAcc za 0)
        * Complex.normSq (cosetState (2 ^ bits) N cm rY zy 0) := by
  rw [cosetBandStateTwo_apply_embed2 wE wM bits numWin numExpWin N cm rAcc rY e hbits za zy,
      cosetState_normSq, cosetState_normSq]
  have hns : Complex.normSq ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) = 1 / 2 ^ cm := by
    rw [Complex.normSq_ofReal, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
  by_cases h : za ∈ cosetWindow (2 ^ bits) N cm rAcc ∧ zy ∈ cosetWindow (2 ^ bits) N cm rY
  · obtain ⟨hza, hzy⟩ := h
    rw [if_pos ⟨hza, hzy⟩, if_pos hza, if_pos hzy, Complex.normSq_mul, hns]
  · rw [if_neg h, Complex.normSq_zero]
    rcases not_and_or.mp h with hza | hzy
    · rw [if_neg hza, zero_mul]
    · rw [if_neg hzy, mul_zero]

/-- **★★★ Deliverable A (Round 31) — the JOINT bad-set MASS BOUND, formalized (not prose).**  For the ideal
    PRODUCT two-coset state `cosetBandStateTwo … 0 r' e` (accumulator residue `0`, multiplicand residue
    `r' < N`), the Born mass on the footprint image of the joint wrap bad set `jointWrapBad2.image bandEmbed2`
    is `≤ 2·numWin/2^cm`.  Proof: `jointWrapBad2 = (accTopWrapBad ×ˢ univ) ∪ (univ ×ˢ accTopWrapBad)`, so the
    image splits and `bornWeightOn_union_le` doubles; each side factors (via `cosetBandStateTwo_normSq_embed2_factor`
    + `Finset.sum_mul_sum`) into `bornWeightOn(cosetState …, accTopWrapBad)·bornWeightOn(cosetState …, univ)`,
    i.e. one single-register wrap mass (`≤ numWin/2^cm`, `cosetState_bornWeightOn_accTopWrapBad_le`) times the
    total mass `1` (`cosetState_normalized`).  This is the mass the eventual QFT transfer will consume. -/
theorem cosetBandStateTwo_jointWrapBad2_mass_le
    (wE wM bits numWin numExpWin N cm r' e : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hr' : r' < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitT : r' + (2 ^ cm - 1) * N < 2 ^ bits) :
    bornWeightOn (cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 r' e)
        ((jointWrapBad2 bits N cm numWin).image (bandEmbed2 wE wM bits numWin numExpWin e))
      ≤ 2 * (numWin : ℝ) / 2 ^ cm := by
  have hinj : ∀ (x : Fin (2 ^ bits) × Fin (2 ^ bits)), x ∈ (Finset.univ : Finset _) →
      ∀ (y : Fin (2 ^ bits) × Fin (2 ^ bits)), y ∈ (Finset.univ : Finset _) →
      bandEmbed2 wE wM bits numWin numExpWin e x = bandEmbed2 wE wM bits numWin numExpWin e y → x = y :=
    fun x _ y _ h => bandEmbed2_injective wE wM bits numWin numExpWin e hbits h
  have hn0 : (0 : Nat) / N ≤ numWin := by simp
  have hnT : r' / N ≤ numWin := by rw [Nat.div_eq_of_lt hr']; omega
  -- side masses
  have hside : ∀ (A B : Finset (Fin (2 ^ bits))),
      bornWeightOn (cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 r' e)
          ((A ×ˢ B).image (bandEmbed2 wE wM bits numWin numExpWin e))
        = (∑ za ∈ A, Complex.normSq (cosetState (2 ^ bits) N cm 0 za 0))
          * (∑ zy ∈ B, Complex.normSq (cosetState (2 ^ bits) N cm r' zy 0)) := by
    intro A B
    unfold bornWeightOn
    rw [Finset.sum_image (fun x _ y _ h => hinj x (Finset.mem_univ _) y (Finset.mem_univ _) h),
        Finset.sum_congr rfl (fun p _ =>
          cosetBandStateTwo_normSq_embed2_factor wE wM bits numWin numExpWin N cm 0 r' e hbits p.1 p.2),
        Finset.sum_mul_sum]
    exact Finset.sum_product' (s := A) (t := B)
      (f := fun a b => Complex.normSq (cosetState (2 ^ bits) N cm 0 a 0)
        * Complex.normSq (cosetState (2 ^ bits) N cm r' b 0))
  have htot0 : (∑ za ∈ Finset.univ, Complex.normSq (cosetState (2 ^ bits) N cm 0 za 0)) = 1 :=
    cosetState_normalized (2 ^ bits) N cm 0 hN (by omega)
  have htotT : (∑ zy ∈ Finset.univ, Complex.normSq (cosetState (2 ^ bits) N cm r' zy 0)) = 1 :=
    cosetState_normalized (2 ^ bits) N cm r' hN (by omega)
  have hm0 : (∑ za ∈ accTopWrapBad bits N cm numWin,
      Complex.normSq (cosetState (2 ^ bits) N cm 0 za 0)) ≤ (numWin : ℝ) / 2 ^ cm :=
    cosetState_bornWeightOn_accTopWrapBad_le bits N cm numWin 0 hN hn0
  have hmT : (∑ zy ∈ accTopWrapBad bits N cm numWin,
      Complex.normSq (cosetState (2 ^ bits) N cm r' zy 0)) ≤ (numWin : ℝ) / 2 ^ cm :=
    cosetState_bornWeightOn_accTopWrapBad_le bits N cm numWin r' hN hnT
  rw [jointWrapBad2, Finset.image_union]
  refine le_trans (bornWeightOn_union_le _ _ _) ?_
  rw [hside (accTopWrapBad bits N cm numWin) Finset.univ,
      hside Finset.univ (accTopWrapBad bits N cm numWin), htotT, htot0]
  have hmass_nn : (0 : ℝ) ≤ (numWin : ℝ) / 2 ^ cm := by positivity
  have h1 : (∑ za ∈ accTopWrapBad bits N cm numWin,
      Complex.normSq (cosetState (2 ^ bits) N cm 0 za 0)) * 1 ≤ (numWin : ℝ) / 2 ^ cm := by
    rw [mul_one]; exact hm0
  have h2 : (1 : ℝ) * (∑ zy ∈ accTopWrapBad bits N cm numWin,
      Complex.normSq (cosetState (2 ^ bits) N cm r' zy 0)) ≤ (numWin : ℝ) / 2 ^ cm := by
    rw [one_mul]; exact hmT
  have : (numWin : ℝ) / 2 ^ cm + (numWin : ℝ) / 2 ^ cm = 2 * (numWin : ℝ) / 2 ^ cm := by ring
  linarith

/-- The paired-image Born weight factorizes into two single-register `cosetState` sums (the mass theorem's
    `hside`, extracted for general `A B` and general accumulator residue). -/
theorem cosetBandStateTwo_bornWeightOn_image_factor (wE wM bits numWin numExpWin N cm rAcc rY e : Nat)
    (hbits : numWin * wM = bits) (A B : Finset (Fin (2 ^ bits))) :
    bornWeightOn (cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e)
        ((A ×ˢ B).image (bandEmbed2 wE wM bits numWin numExpWin e))
      = (∑ za ∈ A, Complex.normSq (cosetState (2 ^ bits) N cm rAcc za 0))
        * (∑ zy ∈ B, Complex.normSq (cosetState (2 ^ bits) N cm rY zy 0)) := by
  unfold bornWeightOn
  rw [Finset.sum_image (fun x _ y _ h => bandEmbed2_injective wE wM bits numWin numExpWin e hbits h),
      Finset.sum_congr rfl (fun p _ =>
        cosetBandStateTwo_normSq_embed2_factor wE wM bits numWin numExpWin N cm rAcc rY e hbits p.1 p.2),
      Finset.sum_mul_sum]
  exact Finset.sum_product' (s := A) (t := B)
    (f := fun a b => Complex.normSq (cosetState (2 ^ bits) N cm rAcc a 0)
      * Complex.normSq (cosetState (2 ^ bits) N cm rY b 0))

/-- **★★ Deliverable A (Round 34) — the TWO-COSET state is NORMALIZED** (total Born mass `1`).  Off the paired
    embedding the amplitude vanishes (`cosetBandStateTwo_apply_offEmbed2`), so the total sum reduces to the
    paired image, which factors (via `_bornWeightOn_image_factor`) into `cosetState_normalized × cosetState_normalized`. -/
theorem cosetBandStateTwo_normalized (wE wM bits numWin numExpWin N cm rAcc rY e : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N)
    (hfitA : rAcc + (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    bornWeightOn (cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e) Finset.univ = 1 := by
  have himg : bornWeightOn (cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e) Finset.univ
      = bornWeightOn (cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e)
          ((Finset.univ ×ˢ Finset.univ).image (bandEmbed2 wE wM bits numWin numExpWin e)) := by
    unfold bornWeightOn
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hni
    rw [cosetBandStateTwo_apply_offEmbed2 wE wM bits numWin numExpWin N cm rAcc rY e i
          (fun va vy hib => hni (by rw [hib]
                                    exact Finset.mem_image_of_mem _
                                      (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))),
        Complex.normSq_zero]
  rw [himg, cosetBandStateTwo_bornWeightOn_image_factor wE wM bits numWin numExpWin N cm rAcc rY e hbits
        Finset.univ Finset.univ,
      show (∑ za ∈ (Finset.univ : Finset (Fin (2 ^ bits))),
              Complex.normSq (cosetState (2 ^ bits) N cm rAcc za 0)) = 1 from
        cosetState_normalized (2 ^ bits) N cm rAcc hN hfitA,
      show (∑ zy ∈ (Finset.univ : Finset (Fin (2 ^ bits))),
              Complex.normSq (cosetState (2 ^ bits) N cm rY zy 0)) = 1 from
        cosetState_normalized (2 ^ bits) N cm rY hN hfitY, mul_one]

/-- `uc_eval` of a well-typed circuit preserves total Born mass (unitarity; the
    `sum_normSq_uc_eval_preserved` argument reproduced Framework-locally). -/
theorem bornWeightOn_univ_uc_eval_preserved {dim : Nat} (c : FormalRV.Framework.BaseUCom dim)
    (h : UCom.WellTyped dim c) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    bornWeightOn (uc_eval c * ψ) Finset.univ = bornWeightOn ψ Finset.univ := by
  unfold bornWeightOn
  have key : ∀ (φ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ),
      (φ.conjTranspose * φ) 0 0 = ((∑ i : Fin (2 ^ dim), Complex.normSq (φ i 0) : ℝ) : ℂ) := by
    intro φ
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have huc : (uc_eval c * ψ).conjTranspose * (uc_eval c * ψ) = ψ.conjTranspose * ψ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (uc_eval c).conjTranspose,
        FormalRV.Framework.uc_eval_unitary_of_wellTyped c h, Matrix.one_mul]
  have h00 := congrArg (fun M => M 0 0) huc
  simp only [key (uc_eval c * ψ), key ψ] at h00
  exact_mod_cast h00

/-- **★★ Deliverable B (Round 34) — the physical and ideal one-pass states have EQUAL total mass** (both `1`):
    physical total = physical-input total (`bornWeightOn_univ_uc_eval_preserved`, `ehWindowInPlaceReduced_wellTyped`)
    = 1 = ideal total (`cosetBandStateTwo_normalized`). -/
theorem ehWindowInPlaceReduced_onePass_twoCoset_total_mass_eq
    (wE wM bits g_k g_kinv N numWin numExpWin cm rY e k : Nat)
    (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hN : 0 < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : targetResidue wE g_k N e k rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    bornWeightOn (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
          (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
        * cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 rY e) Finset.univ
      = bornWeightOn (cosetBandStateTwo wE wM bits numWin numExpWin N cm 0
          (targetResidue wE g_k N e k rY) e) Finset.univ := by
  rw [bornWeightOn_univ_uc_eval_preserved _
        (wellTyped_toUCom_of_Gate_WellTyped _ _
          (ehWindowInPlaceReduced_wellTyped wE wM bits g_k g_kinv N numWin numExpWin k _ hwEM hb1 hbits hk
            (le_refl _)))
        (cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 rY e),
      cosetBandStateTwo_normalized wE wM bits numWin numExpWin N cm 0 rY e hbits hN (by omega) hfitY,
      cosetBandStateTwo_normalized wE wM bits numWin numExpWin N cm 0 (targetResidue wE g_k N e k rY) e
        hbits hN (by omega) hfitT]

/-- **★★★ Deliverable C (Round 34) — THE PHYSICAL-side BAD-MASS BOUND, on the actual gate.**  The genuine
    physical post-state's Born mass on the joint wrap bad set is `≤ 2·numWin/2^cm` — EQUAL to the ideal
    bad-mass (`cosetBandStateTwo_jointWrapBad2_mass_le`), via the total-mass equality (B) + the off-bad
    agreement (Round-33) fed to the generic `bornWeightOn_eq_of_agree_off_of_total_eq`.  Together with the
    off-bad agreement, this is the full pair (agreement + both masses) the QFT summed-transfer consumes. -/
theorem ehWindowInPlaceReduced_onePass_twoCoset_phys_badMass_univ
    (wE wM bits g_k g_kinv N numWin numExpWin cm rY e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hrY : rY < N)
    (hfit : numWin * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : targetResidue wE g_k N e k rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    bornWeightOn (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
          (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
        * cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 rY e)
        ((jointWrapBad2 bits N cm numWin).image (bandEmbed2 wE wM bits numWin numExpWin e))
      ≤ 2 * (numWin : ℝ) / 2 ^ cm := by
  rw [FormalRV.Shor.GidneyInPlace.InPlaceTargetMassLeg.bornWeightOn_eq_of_agree_off_of_total_eq _
        (cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (targetResidue wE g_k N e k rY) e) _
        (ehWindowInPlaceReduced_onePass_twoCoset_offBad_univ wE wM bits g_k g_kinv N numWin numExpWin cm
          rY e k hwM hk hwEM hb1 hbits hN hnw hrY hfit hgg)
        (ehWindowInPlaceReduced_onePass_twoCoset_total_mass_eq wE wM bits g_k g_kinv N numWin numExpWin cm
          rY e k hk hwEM hb1 hbits hN hfit0 hfitY hfitT)]
  exact cosetBandStateTwo_jointWrapBad2_mass_le wE wM bits numWin numExpWin N cm
    (targetResidue wE g_k N e k rY) e hbits hN hnw (Nat.mod_lt _ hN) hfit0 hfitT

/-! ### Deliverable A (Round 35) — the TWO-COSET EXPONENT SUPERPOSITION objects (toward the pre-QFT
    `DataRelabelAgreeOff`).  The multiplicative in-place step over the exponent superposition: input
    multiplicand residue `R e` per branch `e` (accumulator residue `0`), output residue
    `(g_k^{window e k}·R e) % N = targetResidue … (R e)` (accumulator stays `0`). -/

/-- The physical two-coset exponent superposition: `∑_e c e • cosetBandStateTwo … 0 (R e) e`. -/
noncomputable def cosetBandStateTwoExpSuperR (wE wM bits numWin numExpWin N cm : Nat)
    (R : ℕ → ℕ) (c : ℕ → ℂ) : Matrix (Fin (2 ^ expTopIdx wE wM bits numWin numExpWin)) (Fin 1) ℂ :=
  ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
    c e • cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (R e) e

/-- The ideal two-coset exponent superposition: `∑_e c e • cosetBandStateTwo … 0 (targetResidue … (R e)) e`. -/
noncomputable def cosetBandStateTwoIdealSuperR (wE wM bits numWin numExpWin N cm g_k k : Nat)
    (R : ℕ → ℕ) (c : ℕ → ℂ) : Matrix (Fin (2 ^ expTopIdx wE wM bits numWin numExpWin)) (Fin 1) ℂ :=
  ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
    c e • cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (targetResidue wE g_k N e k (R e)) e

/-- **★★ Deliverable A — the gate action on the two-coset exponent superposition, BY LINEARITY.**  The gate
    `ehWindowInPlaceReduced` reads `e` only through the input's exponent register (exponent-addressed), so the
    genuine `uc_eval` distributes over the exponent superposition: `uc_eval · ∑_e c e•|coset₂(R e, e)⟩ =
    ∑_e c e•(uc_eval·|coset₂(R e, e)⟩)` — pure `Matrix.mul_sum`/`Matrix.mul_smul`, no new gate. -/
theorem ehWindowInPlaceReduced_on_cosetBandStateTwoExpSuperR
    (wE wM bits g_k g_kinv N numWin numExpWin cm k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ) :
    uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
        (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
      * cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c
    = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
        c e • (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
          * cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (R e) e) := by
  unfold cosetBandStateTwoExpSuperR
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun e _ => by rw [Matrix.mul_smul])

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_on_cosetBandStateTwoExpSuperR

/-! ### Deliverable B (Round 35) — the exponent-register KRON factorization of the two-coset data band.
    The exponent register `[eBase, expTopIdx)` splits off as `|e⟩`; BOTH coset registers live below `eBase`. -/

/-- The two-coset DATA-band state on `Fin (2^eBase)` (BOTH registers coset, below the exponent register),
    with an accumulator-value relabel `av` (`av = id` for the input). -/
noncomputable def dataBandStateTwo (wE wM bits numWin numExpWin N cm rAcc rY e : Nat) (av : ℕ → ℕ) :
    Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ :=
  ∑ va ∈ cosetWindow (2 ^ bits) N cm rAcc, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
    ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      f_to_vec (eBaseDefault wE wM bits numWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (av (va : Nat)) (vy : Nat) e)

/-- **★★ Deliverable B — the TWO-COSET exponent-register KRON factorization** (the load-bearing new lemma):
    `cosetBandStateTwo … = kron_vec (dataBandStateTwo … id) (|e⟩)`.  Double `kron_sum_left` (one per coset
    register) + `f_to_vec_footprint_kron` per representative pair — the two-coset analogue of
    `cosetBandState_eq_kron`. -/
theorem cosetBandStateTwo_eq_kron (wE wM bits numWin numExpWin N cm rAcc rY e : Nat) :
    cosetBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e
      = kron_vec (dataBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e (fun v => v))
          (expBasis (numExpWin * wE) e) := by
  unfold cosetBandStateTwo dataBandStateTwo
  rw [kron_sum_left]
  refine Finset.sum_congr rfl (fun va _ => ?_)
  rw [kron_sum_left]
  refine Finset.sum_congr rfl (fun vy _ => ?_)
  rw [kron_vec_smul_left, kron_vec_smul_left]
  exact congrArg (fun z => ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • z)
    (f_to_vec_footprint_kron wE wM bits numWin numExpWin (va : Nat) (vy : Nat) e)

/-- **★ Deliverable B — the two-coset data factor is EXPONENT-INDEPENDENT** (only wires `< eBase` are read,
    all `e`-free via `expMulInputAccOf_e_indep_below`) — the control-independence `DataRelabelAgreeOff` needs. -/
theorem dataBandStateTwo_e_indep (wE wM bits numWin numExpWin N cm rAcc rY e e' : Nat) (av : ℕ → ℕ) :
    dataBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e av
      = dataBandStateTwo wE wM bits numWin numExpWin N cm rAcc rY e' av := by
  unfold dataBandStateTwo
  refine Finset.sum_congr rfl (fun va _ => ?_)
  refine Finset.sum_congr rfl (fun vy _ => ?_)
  have hfe : f_to_vec (eBaseDefault wE wM bits numWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (av (va : Nat)) (vy : Nat) e)
      = f_to_vec (eBaseDefault wE wM bits numWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (av (va : Nat)) (vy : Nat) e') := by
    unfold f_to_vec; congr 1
    refine funbool_to_nat_congr (eBaseDefault wE wM bits numWin) _ _ (fun p hp => ?_)
    exact expMulInputAccOf_e_indep_below wE wM bits numWin numExpWin (av (va : Nat)) (vy : Nat) e e' p (by
      have hed : eBaseDefault wE wM bits numWin
          = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
      omega)
  rw [hfe]

/-- The PHYSICAL two-coset data factor: the coupled gate-output double sum restricted to the data band
    (`av`-less — the coupled `Cout`/`Vout` are baked in).  NOT a clean `dataBandStateTwo` (the map couples the
    registers), but it IS a data-band state (the exponent register is preserved, so it factors off as `|e⟩`). -/
noncomputable def physDataBandTwo (wE wM bits g_k g_kinv N numWin numExpWin cm rY e k : Nat) :
    Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ :=
  ∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
    ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      f_to_vec (eBaseDefault wE wM bits numWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
          (Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat))
          (Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat)) e)

/-- **★★ Deliverable C-core — the per-branch PHYSICAL kron factorization.**  Even though the coupled output is
    not a clean `dataBandStateTwo`, the exponent register is preserved, so `uc_eval · cosetBandStateTwo … 0 rY e`
    factors as `kron_vec (physDataBandTwo …) (|e⟩)`.  State action + `f_to_vec_footprint_kron` per pair. -/
theorem ehWindowInPlaceReduced_on_cosetBandStateTwo_kron
    (wE wM bits g_k g_kinv N numWin numExpWin cm rY e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) :
    uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
        (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
      * cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 rY e
    = kron_vec (physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm rY e k)
        (expBasis (numExpWin * wE) e) := by
  rw [ehWindowInPlaceReduced_on_cosetBandStateTwo_helpers wE wM bits g_k g_kinv N numWin numExpWin cm 0
        rY e k hwM hk hwEM hb1 hbits]
  unfold physDataBandTwo
  rw [kron_sum_left]
  refine Finset.sum_congr rfl (fun va _ => ?_)
  rw [kron_sum_left]
  refine Finset.sum_congr rfl (fun vy _ => ?_)
  rw [kron_vec_smul_left, kron_vec_smul_left]
  exact congrArg (fun z => ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • z)
    (f_to_vec_footprint_kron wE wM bits numWin numExpWin
      (Cout wE wM bits g_k g_kinv N numWin e k (va : Nat) (vy : Nat))
      (Vout wE wM bits g_k N numWin e k (va : Nat) (vy : Nat)) e)

/-- **★★ Deliverable C-core — the PHYSICAL exponent-superposition kron SUM.**  `uc_eval · cosetBandStateTwoExpSuperR
    = ∑_e c_e·kron_vec (physDataBandTwo e) (|e⟩)` — linearity (`_on_cosetBandStateTwoExpSuperR`) + the per-branch
    physical kron.  The physical input to `permState_swap_kronSum_marginal`. -/
theorem uc_eval_cosetBandStateTwoExpSuperR_eq_kronSum
    (wE wM bits g_k g_kinv N numWin numExpWin cm k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) :
    uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
        (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
      * cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c
    = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), c e •
        kron_vec (physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm (R e) e k)
          (expBasis (numExpWin * wE) e) := by
  rw [ehWindowInPlaceReduced_on_cosetBandStateTwoExpSuperR]
  refine Finset.sum_congr rfl (fun e _ => congrArg (fun z => c e • z) ?_)
  exact ehWindowInPlaceReduced_on_cosetBandStateTwo_kron wE wM bits g_k g_kinv N numWin numExpWin cm
    (R e) e k hwM hk hwEM hb1 hbits

/-- **★★ Deliverable C-core — the IDEAL exponent-superposition kron SUM.**  Pure `cosetBandStateTwo_eq_kron`
    per branch (the ideal side IS product-shaped). -/
theorem cosetBandStateTwoIdealSuperR_eq_kronSum
    (wE wM bits numWin numExpWin N cm g_k k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ) :
    cosetBandStateTwoIdealSuperR wE wM bits numWin numExpWin N cm g_k k R c
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), c e •
          kron_vec (dataBandStateTwo wE wM bits numWin numExpWin N cm 0
              (targetResidue wE g_k N e k (R e)) e (fun v => v))
            (expBasis (numExpWin * wE) e) := by
  unfold cosetBandStateTwoIdealSuperR
  refine Finset.sum_congr rfl (fun e _ => ?_)
  congr 1
  exact cosetBandStateTwo_eq_kron wE wM bits numWin numExpWin N cm 0
    (targetResidue wE g_k N e k (R e)) e

/-! ### Deliverable A/B/C/D (Round 36) — the literal pre-QFT `DataRelabelAgreeOff` for the two-coset gate. -/

/-- **★ Deliverable A — the `e`-free DATA-register index for a two-coset representative pair.** -/
noncomputable def dataEnc2 (wE wM bits numWin numExpWin za zy : Nat) :
    Fin (2 ^ eBaseDefault wE wM bits numWin) :=
  ⟨funbool_to_nat (eBaseDefault wE wM bits numWin)
      (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin za zy 0),
   funbool_to_nat_lt _ _⟩

/-- **★ Deliverable A — the block split of the paired footprint embedding** (`bandEmbed2` = data index HIGH,
    bit-reversed exponent LOW), the paired analogue of `bandEmbed_val`. -/
theorem bandEmbed2_val (wE wM bits numWin numExpWin e : Nat) (p : Fin (2 ^ bits) × Fin (2 ^ bits)) :
    (bandEmbed2 wE wM bits numWin numExpWin e p : Nat)
      = (dataEnc2 wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat)).val * 2 ^ (numExpWin * wE)
        + bitReverseVal (numExpWin * wE) e := by
  show funbool_to_nat (eBaseDefault wE wM bits numWin + numExpWin * wE)
      (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat) e) = _
  rw [funbool_to_nat_block_split (eBaseDefault wE wM bits numWin) (numExpWin * wE)]
  congr 1
  · congr 1
    show funbool_to_nat (eBaseDefault wE wM bits numWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat) e)
      = funbool_to_nat (eBaseDefault wE wM bits numWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat) 0)
    refine funbool_to_nat_congr (eBaseDefault wE wM bits numWin) _ _ (fun q hq => ?_)
    have hed : eBaseDefault wE wM bits numWin
        = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
    exact expMulInputAccOf_e_indep_below wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat) e 0 q (by omega)
  · unfold bitReverseVal
    refine funbool_to_nat_congr (numExpWin * wE) _ _ (fun j hj => ?_)
    exact expMulInputAccOf_expReg wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat) e j hj

/-- **★ Deliverable A — the two-coset DATA-register bad set** (control-independent image of `jointWrapBad2`). -/
noncomputable def twoCosetDataBadY (wE wM bits numWin numExpWin N cm : Nat) :
    Finset (Fin (2 ^ eBaseDefault wE wM bits numWin)) :=
  (jointWrapBad2 bits N cm numWin).image
    (fun p : Fin (2 ^ bits) × Fin (2 ^ bits) =>
      dataEnc2 wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat))

/-- **★ Deliverable B — off the DATA bad set, `combIdx` avoids the footprint bad set** (paired analogue). -/
theorem combIdx2_notMem_bandEmbed2 (wE wM bits numWin numExpWin N cm e : Nat)
    (D : Fin (2 ^ eBaseDefault wE wM bits numWin))
    (hD : D ∉ twoCosetDataBadY wE wM bits numWin numExpWin N cm) :
    combIdx wE wM bits numWin numExpWin e D
      ∉ (jointWrapBad2 bits N cm numWin).image (bandEmbed2 wE wM bits numWin numExpWin e) := by
  classical
  intro hcontra
  rw [Finset.mem_image] at hcontra
  obtain ⟨p, hp, hpe⟩ := hcontra
  apply hD
  have hval : (bandEmbed2 wE wM bits numWin numExpWin e p : Nat)
      = (combIdx wE wM bits numWin numExpWin e D).val := congrArg Fin.val hpe
  rw [bandEmbed2_val wE wM bits numWin numExpWin e p] at hval
  have hcomb : (combIdx wE wM bits numWin numExpWin e D).val
      = D.val * 2 ^ (numExpWin * wE) + bitReverseVal (numExpWin * wE) e := rfl
  rw [hcomb] at hval
  have hcancel : (dataEnc2 wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat)).val * 2 ^ (numExpWin * wE)
      = D.val * 2 ^ (numExpWin * wE) := Nat.add_right_cancel hval
  have hDenc : (dataEnc2 wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat)).val = D.val :=
    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hcancel
  rw [show D = dataEnc2 wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat) from Fin.ext hDenc.symm]
  exact Finset.mem_image_of_mem _ hp

/-- **★★ Deliverable C — the DATA-LEVEL off-bad agreement.**  On every DATA index `D ∉ twoCosetDataBadY`, the
    physical data factor `physDataBandTwo` equals the ideal `dataBandStateTwo … (targetResidue …)`.  Extracted
    from the LANDED footprint off-bad (`onePass_twoCoset_offBad_univ`) by evaluating at `combIdx D (bitRev e)` —
    the exponent factor `|e⟩(bitRev e) = 1` peels off, leaving the data equality.  No coupled-map arithmetic redone. -/
theorem dataBandTwo_offBad_R (wE wM bits g_k g_kinv N numWin numExpWin cm e k rY : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hrY : rY < N)
    (hfit : numWin * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1)
    (D : Fin (2 ^ eBaseDefault wE wM bits numWin))
    (hD : D ∉ twoCosetDataBadY wE wM bits numWin numExpWin N cm) :
    physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm rY e k D 0
      = dataBandStateTwo wE wM bits numWin numExpWin N cm 0 (targetResidue wE g_k N e k rY) e
          (fun v => v) D 0 := by
  classical
  have hkron_phys := ehWindowInPlaceReduced_on_cosetBandStateTwo_kron wE wM bits g_k g_kinv N numWin
    numExpWin cm rY e k hwM hk hwEM hb1 hbits
  have hoffi := ehWindowInPlaceReduced_onePass_twoCoset_offBad_univ wE wM bits g_k g_kinv N numWin
    numExpWin cm rY e k hwM hk hwEM hb1 hbits hN hnw hrY hfit hgg
    (combIdx wE wM bits numWin numExpWin e D)
    (combIdx2_notMem_bandEmbed2 wE wM bits numWin numExpWin N cm e D hD)
  rw [hkron_phys, cosetBandStateTwo_eq_kron,
      kron_vec_apply_at wE wM bits numWin numExpWin _ _ D
        ⟨bitReverseVal (numExpWin * wE) e, bitReverseVal_lt _ _⟩
        (combIdx wE wM bits numWin numExpWin e D) rfl,
      kron_vec_apply_at wE wM bits numWin numExpWin _ _ D
        ⟨bitReverseVal (numExpWin * wE) e, bitReverseVal_lt _ _⟩
        (combIdx wE wM bits numWin numExpWin e D) rfl,
      expBasis_at_bitRev, mul_one, mul_one] at hoffi
  exact hoffi

/-- **★★★ Deliverable D HEADLINE — the literal pre-QFT `DataRelabelAgreeOff` for the two-coset in-place multiply.**
    The swapped physical exponent-superposition state agrees, OFF the control-independent data bad set
    `twoCosetDataBadY`, with the swapped ideal two-coset superposition, under the IDENTITY data relabel `σ = 1`.
    The paper-faithful two-coset analogue of `ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff` — the
    predicate `control_qft_summed_good_transfer` consumes.  Physical/ideal kron sums →
    `permState_swap_kronSum_marginal` → branch-by-branch `dataBandTwo_offBad_R`. -/
theorem ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R
    (wE wM bits g_k g_kinv N numWin numExpWin cm k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hR : ∀ e, R e < N)
    (hfit : numWin * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin) :
    DataRelabelAgreeOff (pow_dvd_pow 2 hle)
      (permState (cosetBandSwap wE wM bits numWin numExpWin)
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
          * cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c))
      (permState (cosetBandSwap wE wM bits numWin numExpWin)
        (cosetBandStateTwoIdealSuperR wE wM bits numWin numExpWin N cm g_k k R c))
      1
      ((twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
        (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm)) := by
  classical
  intro x y' hy'
  have hD : Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y'
      ∉ twoCosetDataBadY wE wM bits numWin numExpWin N cm := by
    intro hmem
    apply hy'
    have hround : Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm
        (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') = y' := by apply Fin.ext; rfl
    rw [← hround]
    exact Finset.mem_image_of_mem _ hmem
  have hLHS : permState (cosetBandSwap wE wM bits numWin numExpWin)
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
          * cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          c e * (physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm (R e) e k
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0) := by
    rw [uc_eval_cosetBandStateTwoExpSuperR_eq_kronSum wE wM bits g_k g_kinv N numWin numExpWin cm k R c
      hwM hk hwEM hb1 hbits]
    exact permState_swap_kronSum_marginal wE wM bits numWin numExpWin hle c
      (fun e => physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm (R e) e k)
      (Finset.range ((2 ^ wE) ^ numExpWin)) x y'
  have hRHS : permState (cosetBandSwap wE wM bits numWin numExpWin)
        (cosetBandStateTwoIdealSuperR wE wM bits numWin numExpWin N cm g_k k R c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          c e * (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 (targetResidue wE g_k N e k (R e)) e
              (fun v => v) (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0) := by
    rw [cosetBandStateTwoIdealSuperR_eq_kronSum wE wM bits numWin numExpWin N cm g_k k R c]
    exact permState_swap_kronSum_marginal wE wM bits numWin numExpWin hle c
      (fun e => dataBandStateTwo wE wM bits numWin numExpWin N cm 0
        (targetResidue wE g_k N e k (R e)) e (fun v => v))
      (Finset.range ((2 ^ wE) ^ numExpWin)) x y'
  simp only [Equiv.Perm.coe_one, id_eq]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [dataBandTwo_offBad_R wE wM bits g_k g_kinv N numWin numExpWin cm e k (R e)
    hwM hk hwEM hb1 hbits hN hnw (hR e) hfit hgg
    (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') hD]

/-! ### Deliverable E (Round 37) — summed bad-mass bounds over the exponent superposition. -/

/-- **★ Deliverable A — the paired data encoding is INJECTIVE** (via `bandEmbed2_injective` + `bandEmbed2_val`). -/
theorem dataEnc2_injective (wE wM bits numWin numExpWin : Nat) (hbits : numWin * wM = bits) :
    Function.Injective (fun p : Fin (2 ^ bits) × Fin (2 ^ bits) =>
      dataEnc2 wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat)) := by
  intro p p' hpp
  have hval : (bandEmbed2 wE wM bits numWin numExpWin 0 p : Nat)
      = (bandEmbed2 wE wM bits numWin numExpWin 0 p' : Nat) := by
    rw [bandEmbed2_val wE wM bits numWin numExpWin 0 p,
        bandEmbed2_val wE wM bits numWin numExpWin 0 p', congrArg Fin.val hpp]
  exact bandEmbed2_injective wE wM bits numWin numExpWin 0 hbits (Fin.ext hval)

/-- **★★ Deliverable B — the footprint Born mass over `jointWrapBad2.image bandEmbed2` IS the data mass over
    `twoCosetDataBadY`.**  `bandEmbed2 e p = combIdx e (dataEnc2 p)`, so `kron_vec_apply_at` peels the exponent
    factor `|e⟩(bitRev e)=1` — the paired analogue of `kron_expBasis_bornWeight_eq_dataMass`. -/
theorem kron_expBasis_bornWeight_eq_dataMass_Two (wE wM bits numWin numExpWin N cm e : Nat)
    (hbits : numWin * wM = bits)
    (A : Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ) :
    bornWeightOn (kron_vec A (expBasis (numExpWin * wE) e))
        ((jointWrapBad2 bits N cm numWin).image (bandEmbed2 wE wM bits numWin numExpWin e))
      = ∑ D ∈ twoCosetDataBadY wE wM bits numWin numExpWin N cm, Complex.normSq (A D 0) := by
  classical
  have h1 : bornWeightOn (kron_vec A (expBasis (numExpWin * wE) e))
        ((jointWrapBad2 bits N cm numWin).image (bandEmbed2 wE wM bits numWin numExpWin e))
      = ∑ p ∈ jointWrapBad2 bits N cm numWin,
          Complex.normSq (kron_vec A (expBasis (numExpWin * wE) e)
            (bandEmbed2 wE wM bits numWin numExpWin e p) 0) := by
    unfold bornWeightOn
    exact Finset.sum_image (fun p _ p' _ h => bandEmbed2_injective wE wM bits numWin numExpWin e hbits h)
  have h2 : (∑ D ∈ twoCosetDataBadY wE wM bits numWin numExpWin N cm, Complex.normSq (A D 0))
      = ∑ p ∈ jointWrapBad2 bits N cm numWin,
          Complex.normSq (A (dataEnc2 wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat)) 0) := by
    unfold twoCosetDataBadY
    exact Finset.sum_image (fun p _ p' _ h => dataEnc2_injective wE wM bits numWin numExpWin hbits h)
  rw [h1, h2]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [kron_vec_apply_at wE wM bits numWin numExpWin A (expBasis (numExpWin * wE) e)
        (dataEnc2 wE wM bits numWin numExpWin (p.1 : Nat) (p.2 : Nat))
        ⟨bitReverseVal (numExpWin * wE) e, bitReverseVal_lt _ _⟩
        (bandEmbed2 wE wM bits numWin numExpWin e p)
        (bandEmbed2_val wE wM bits numWin numExpWin e p),
      expBasis_at_bitRev, mul_one]

/-- **★★ Deliverable B — the PHYSICAL per-branch data mass over `twoCosetDataBadY` is `≤ 2·numWin/2^cm`.** -/
theorem physDataBandTwo_twoCosetDataBadY_mass_le_R
    (wE wM bits g_k g_kinv N numWin numExpWin cm e k rY : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hrY : rY < N)
    (hfit : numWin * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : targetResidue wE g_k N e k rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    (∑ D ∈ twoCosetDataBadY wE wM bits numWin numExpWin N cm,
        Complex.normSq (physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm rY e k D 0))
      ≤ 2 * (numWin : ℝ) / 2 ^ cm := by
  rw [← kron_expBasis_bornWeight_eq_dataMass_Two wE wM bits numWin numExpWin N cm e hbits
        (physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm rY e k),
      ← ehWindowInPlaceReduced_on_cosetBandStateTwo_kron wE wM bits g_k g_kinv N numWin numExpWin cm rY
        e k hwM hk hwEM hb1 hbits]
  exact ehWindowInPlaceReduced_onePass_twoCoset_phys_badMass_univ wE wM bits g_k g_kinv N numWin numExpWin
    cm rY e k hwM hk hwEM hb1 hbits hN hnw hrY hfit hgg hfit0 hfitY hfitT

/-- **★★ Deliverable B — the IDEAL per-branch data mass over `twoCosetDataBadY` is `≤ 2·numWin/2^cm`.** -/
theorem idealDataBandTwo_twoCosetDataBadY_mass_le_R
    (wE wM bits g_k N numWin numExpWin cm e k rY : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : targetResidue wE g_k N e k rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    (∑ D ∈ twoCosetDataBadY wE wM bits numWin numExpWin N cm,
        Complex.normSq (dataBandStateTwo wE wM bits numWin numExpWin N cm 0
          (targetResidue wE g_k N e k rY) e (fun v => v) D 0))
      ≤ 2 * (numWin : ℝ) / 2 ^ cm := by
  rw [← kron_expBasis_bornWeight_eq_dataMass_Two wE wM bits numWin numExpWin N cm e hbits
        (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 (targetResidue wE g_k N e k rY) e
          (fun v => v)),
      ← cosetBandStateTwo_eq_kron wE wM bits numWin numExpWin N cm 0 (targetResidue wE g_k N e k rY) e]
  exact cosetBandStateTwo_jointWrapBad2_mass_le wE wM bits numWin numExpWin N cm
    (targetResidue wE g_k N e k rY) e hbits hN hnw (Nat.mod_lt _ hN) hfit0 hfitT

/-- **★★ Deliverable C — the PHYSICAL marginal COLLAPSED** to the single branch `e = bitReverseVal x`. -/
theorem physMarginal_collapse_R_Two
    (wE wM bits g_k g_kinv N numWin numExpWin cm k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (x : Fin (2 ^ (numExpWin * wE)))
    (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))) :
    permState (cosetBandSwap wE wM bits numWin numExpWin)
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
          * cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = c (bitReverseVal (numExpWin * wE) x.val)
        * physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm
            (R (bitReverseVal (numExpWin * wE) x.val)) (bitReverseVal (numExpWin * wE) x.val) k
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0 := by
  rw [show permState (cosetBandSwap wE wM bits numWin numExpWin)
          (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
              (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
            * cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c)
          (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
        = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
            c e * (physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm (R e) e k
                (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
              * expBasis (numExpWin * wE) e x 0)
      from by
        rw [uc_eval_cosetBandStateTwoExpSuperR_eq_kronSum wE wM bits g_k g_kinv N numWin numExpWin cm k R
          c hwM hk hwEM hb1 hbits]
        exact permState_swap_kronSum_marginal wE wM bits numWin numExpWin hle c
          (fun e => physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm (R e) e k)
          (Finset.range ((2 ^ wE) ^ numExpWin)) x y',
    show (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) from by rw [← pow_mul, Nat.mul_comm]]
  rw [show (∑ e ∈ Finset.range (2 ^ (numExpWin * wE)),
          c e * (physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm (R e) e k
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0))
        = ∑ e ∈ Finset.range (2 ^ (numExpWin * wE)),
          c e * (expBasis (numExpWin * wE) e x 0)
            * (physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm (R e) e k
                (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0)
        from Finset.sum_congr rfl (fun e _ => by ring)]
  exact expBasis_sum_collapse (numExpWin * wE) c
    (fun e => physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm (R e) e k
      (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0) x

/-- **★★ Deliverable C — the IDEAL marginal COLLAPSED** to the single branch `e = bitReverseVal x`. -/
theorem idealMarginal_collapse_R_Two
    (wE wM bits g_k N numWin numExpWin cm k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (x : Fin (2 ^ (numExpWin * wE)))
    (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))) :
    permState (cosetBandSwap wE wM bits numWin numExpWin)
        (cosetBandStateTwoIdealSuperR wE wM bits numWin numExpWin N cm g_k k R c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = c (bitReverseVal (numExpWin * wE) x.val)
        * dataBandStateTwo wE wM bits numWin numExpWin N cm 0
            (targetResidue wE g_k N (bitReverseVal (numExpWin * wE) x.val) k
              (R (bitReverseVal (numExpWin * wE) x.val)))
            (bitReverseVal (numExpWin * wE) x.val) (fun v => v)
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0 := by
  rw [show permState (cosetBandSwap wE wM bits numWin numExpWin)
          (cosetBandStateTwoIdealSuperR wE wM bits numWin numExpWin N cm g_k k R c)
          (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
        = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
            c e * (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 (targetResidue wE g_k N e k (R e)) e
                (fun v => v) (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
              * expBasis (numExpWin * wE) e x 0)
      from by
        rw [cosetBandStateTwoIdealSuperR_eq_kronSum wE wM bits numWin numExpWin N cm g_k k R c]
        exact permState_swap_kronSum_marginal wE wM bits numWin numExpWin hle c
          (fun e => dataBandStateTwo wE wM bits numWin numExpWin N cm 0
            (targetResidue wE g_k N e k (R e)) e (fun v => v))
          (Finset.range ((2 ^ wE) ^ numExpWin)) x y',
    show (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) from by rw [← pow_mul, Nat.mul_comm]]
  rw [show (∑ e ∈ Finset.range (2 ^ (numExpWin * wE)),
          c e * (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 (targetResidue wE g_k N e k (R e)) e
              (fun v => v) (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0))
        = ∑ e ∈ Finset.range (2 ^ (numExpWin * wE)),
          c e * (expBasis (numExpWin * wE) e x 0)
            * (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 (targetResidue wE g_k N e k (R e)) e
                (fun v => v) (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0)
        from Finset.sum_congr rfl (fun e _ => by ring)]
  exact expBasis_sum_collapse (numExpWin * wE) c
    (fun e => dataBandStateTwo wE wM bits numWin numExpWin N cm 0 (targetResidue wE g_k N e k (R e)) e
      (fun v => v) (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0) x

/-- The `Fin.cast` reindex of a sum over `twoCosetDataBadY.image (Fin.cast …symm)` back to `twoCosetDataBadY`
    (paired analogue of `ExpWindowPassReduced.sum_cast_badY_eq_dataBadY`). -/
theorem sum_cast_twoCosetDataBadY (wE wM bits numWin numExpWin N cm : Nat)
    (F : Fin (2 ^ eBaseDefault wE wM bits numWin) → ℝ) :
    (∑ y' ∈ (twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
          (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        F (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y'))
      = ∑ D ∈ twoCosetDataBadY wE wM bits numWin numExpWin N cm, F D := by
  classical
  rw [Finset.sum_image (fun a _ b _ hab => by
    have := congrArg Fin.val hab; exact Fin.ext (by simpa using this))]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  rfl

/-- **★★★ Deliverable D — the TOTAL PHYSICAL summed bad mass over the exponent superposition**,
    bounded by `(∑ₑ‖c e‖²)·(2·numWin/2^cm)` (two-coset ⇒ the `2·` constant). -/
theorem ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_phys_badMass_R
    (wE wM bits g_k g_kinv N numWin numExpWin cm k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hR : ∀ e, R e < N)
    (hgg : g_k * g_kinv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin) :
    (∑ x : Fin (2 ^ (numExpWin * wE)),
        ∑ y' ∈ (twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        Complex.normSq
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
              (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
                  (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
                * cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0))
      ≤ (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (2 * (numWin : ℝ) / 2 ^ cm) := by
  classical
  have hstep : ∀ (x : Fin (2 ^ (numExpWin * wE)))
      (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))),
      Complex.normSq
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
              (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
                  (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
                * cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0)
        = Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))
          * Complex.normSq (physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm
              (R (bitReverseVal (numExpWin * wE) x.val)) (bitReverseVal (numExpWin * wE) x.val) k
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0) := by
    intro x y'
    rw [physMarginal_collapse_R_Two wE wM bits g_k g_kinv N numWin numExpWin cm k R c
      hwM hk hwEM hb1 hbits hle x y', Complex.normSq_mul]
  calc (∑ x : Fin (2 ^ (numExpWin * wE)),
        ∑ y' ∈ (twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        Complex.normSq _)
      = ∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))
            * (∑ y' ∈ (twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
                  (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
                Complex.normSq (physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm
                  (R (bitReverseVal (numExpWin * wE) x.val)) (bitReverseVal (numExpWin * wE) x.val) k
                  (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0)) :=
        Finset.sum_congr rfl (fun x _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y' _ => hstep x y'))
    _ ≤ ∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val)) * (2 * (numWin : ℝ) / 2 ^ cm) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
        rw [sum_cast_twoCosetDataBadY wE wM bits numWin numExpWin N cm
          (fun D => Complex.normSq (physDataBandTwo wE wM bits g_k g_kinv N numWin numExpWin cm
            (R (bitReverseVal (numExpWin * wE) x.val)) (bitReverseVal (numExpWin * wE) x.val) k D 0))]
        refine physDataBandTwo_twoCosetDataBadY_mass_le_R wE wM bits g_k g_kinv N numWin numExpWin cm
          (bitReverseVal (numExpWin * wE) x.val) k (R (bitReverseVal (numExpWin * wE) x.val))
          hwM hk hwEM hb1 hbits hN hnw (hR _) (by omega) hgg (by omega)
          (by have := hR (bitReverseVal (numExpWin * wE) x.val); omega) ?_
        have htr : targetResidue wE g_k N (bitReverseVal (numExpWin * wE) x.val) k
            (R (bitReverseVal (numExpWin * wE) x.val)) < N := Nat.mod_lt _ hN
        omega
    _ = (∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))) * (2 * (numWin : ℝ) / 2 ^ cm) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ e ∈ Finset.range (2 ^ (numExpWin * wE)), Complex.normSq (c e)) * (2 * (numWin : ℝ) / 2 ^ cm) := by
        rw [sum_normSq_bitReverse]
    _ = (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (2 * (numWin : ℝ) / 2 ^ cm) := by
        rw [show (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) from by rw [← pow_mul, Nat.mul_comm]]

/-- **★★★ Deliverable D — the TOTAL IDEAL summed bad mass over the exponent superposition** (σ=1),
    bounded by `(∑ₑ‖c e‖²)·(2·numWin/2^cm)`. -/
theorem ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_ideal_badMass_R
    (wE wM bits g_k N numWin numExpWin cm k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin) :
    (∑ x : Fin (2 ^ (numExpWin * wE)),
        ∑ y' ∈ (twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        Complex.normSq
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
              (cosetBandStateTwoIdealSuperR wE wM bits numWin numExpWin N cm g_k k R c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0))
      ≤ (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (2 * (numWin : ℝ) / 2 ^ cm) := by
  classical
  have hstep : ∀ (x : Fin (2 ^ (numExpWin * wE)))
      (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))),
      Complex.normSq
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
              (cosetBandStateTwoIdealSuperR wE wM bits numWin numExpWin N cm g_k k R c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0)
        = Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))
          * Complex.normSq (dataBandStateTwo wE wM bits numWin numExpWin N cm 0
              (targetResidue wE g_k N (bitReverseVal (numExpWin * wE) x.val) k
                (R (bitReverseVal (numExpWin * wE) x.val)))
              (bitReverseVal (numExpWin * wE) x.val) (fun v => v)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0) := by
    intro x y'
    rw [idealMarginal_collapse_R_Two wE wM bits g_k N numWin numExpWin cm k R c hle x y',
      Complex.normSq_mul]
  calc (∑ x : Fin (2 ^ (numExpWin * wE)),
        ∑ y' ∈ (twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        Complex.normSq _)
      = ∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))
            * (∑ y' ∈ (twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
                  (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
                Complex.normSq (dataBandStateTwo wE wM bits numWin numExpWin N cm 0
                  (targetResidue wE g_k N (bitReverseVal (numExpWin * wE) x.val) k
                    (R (bitReverseVal (numExpWin * wE) x.val)))
                  (bitReverseVal (numExpWin * wE) x.val) (fun v => v)
                  (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0)) :=
        Finset.sum_congr rfl (fun x _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y' _ => hstep x y'))
    _ ≤ ∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val)) * (2 * (numWin : ℝ) / 2 ^ cm) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
        rw [sum_cast_twoCosetDataBadY wE wM bits numWin numExpWin N cm
          (fun D => Complex.normSq (dataBandStateTwo wE wM bits numWin numExpWin N cm 0
            (targetResidue wE g_k N (bitReverseVal (numExpWin * wE) x.val) k
              (R (bitReverseVal (numExpWin * wE) x.val)))
            (bitReverseVal (numExpWin * wE) x.val) (fun v => v) D 0))]
        refine idealDataBandTwo_twoCosetDataBadY_mass_le_R wE wM bits g_k N numWin numExpWin cm
          (bitReverseVal (numExpWin * wE) x.val) k (R (bitReverseVal (numExpWin * wE) x.val))
          hbits hN hnw (by omega) ?_
        have htr : targetResidue wE g_k N (bitReverseVal (numExpWin * wE) x.val) k
            (R (bitReverseVal (numExpWin * wE) x.val)) < N := Nat.mod_lt _ hN
        omega
    _ = (∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))) * (2 * (numWin : ℝ) / 2 ^ cm) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ e ∈ Finset.range (2 ^ (numExpWin * wE)), Complex.normSq (c e)) * (2 * (numWin : ℝ) / 2 ^ cm) := by
        rw [sum_normSq_bitReverse]
    _ = (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (2 * (numWin : ℝ) / 2 ^ cm) := by
        rw [show (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) from by rw [← pow_mul, Nat.mul_comm]]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_eq_kron
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.dataBandStateTwo_e_indep
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_on_cosetBandStateTwo_kron
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.uc_eval_cosetBandStateTwoExpSuperR_eq_kronSum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwoIdealSuperR_eq_kronSum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.bandEmbed2_val
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.combIdx2_notMem_bandEmbed2
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.dataBandTwo_offBad_R
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_apply_embed2
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_apply_offEmbed2
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_jointWrapBad2_mass_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_twoCoset_good_output_residues
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.Sfwd_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.Sinv_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.sub_mem_cosetWindow
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.off_bad_ge
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.twoCoset_good_output_preimage
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.twoCoset_good_output_preimage_forced
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.twoCoset_phys_apply_embed2
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_offBad_univ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_normalized
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_total_mass_eq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_phys_badMass_univ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_on_cosetBandStateTwo
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.bandEmbed2_injective

-- Round 37 (Deliverable E) — data injectivity, the footprint→data bad-mass bridge, per-branch data masses,
-- collapsed marginals, and the two summed pre-QFT bad-mass bounds over the exponent superposition.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.dataEnc2_injective
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.kron_expBasis_bornWeight_eq_dataMass_Two
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.physDataBandTwo_twoCosetDataBadY_mass_le_R
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.idealDataBandTwo_twoCosetDataBadY_mass_le_R
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.physMarginal_collapse_R_Two
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.idealMarginal_collapse_R_Two
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.sum_cast_twoCosetDataBadY
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_phys_badMass_R
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_ideal_badMass_R

end FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset
