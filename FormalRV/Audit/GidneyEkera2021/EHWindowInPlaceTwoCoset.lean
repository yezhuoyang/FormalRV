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

  ⚠ REMAINING (the joint Born-mass engine).  The residue identification is already kernel-clean
  (`EHWindowInPlaceReduced.ehWindowInPlaceReduced_per_term_residues`: off the reverse-wrap, accumulator ≡ 0,
  multiplicand ≡ (g_k^{window e k}·y) % N).  What is NOT yet assembled is the two-register off-bad Born-mass
  bound (a joint `accTopWrapBad`-style set over BOTH registers with total mass ≈ 2·numWin/2^cm): the
  single-register engine `SelectedCosetAccumulatorBridge.accMapState_shift_offBad_cosetState_univ` is over
  ONE register, and gluing two copies through `bandEmbed2` needs a product-factorization of the footprint
  band sum (strided augend `augendIdx q i = q+2i+1` vs contiguous multiplicand `encodeReg` layout) that does
  not yet exist.  Documented as the precise seam; the state action + paired embedding here are its prerequisites.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced
import FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (expMulInputAccOf expMulInputOf expMulInputOf_y expMulInputOf_ctrl
  expMulInputOf_low expMulInputOf_e expTopIdx writeReg_at writeReg_frame cuccaroAdder_augendIdx_inj
  encodeReg_at)
open FormalRV.Shor.WindowedArith (window)
open FormalRV.Shor.GidneyInPlace.CosetMul (runningSum)
open FormalRV.Shor.GidneyInPlace.CosetTableSum (cosetWindowConst)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow mem_cosetWindow)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (expTableModN ehWindowPassReduced)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced (ehWindowInPlaceReduced
  ehWindowInPlaceReduced_per_term ehWindowInPlaceReduced_wellTyped)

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

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_on_cosetBandStateTwo
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.bandEmbed2_injective

end FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset
