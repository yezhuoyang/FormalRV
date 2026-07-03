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

  ⚠ REMAINING (the coupled-map bijection / joint Born-mass — the state off-bad theorem D).  The single-register
  off-bad engine `accMapState_shift_offBad_cosetState_univ` handles ONE shifted register `v ↦ v + S`; the
  in-place multiply's map `(va, vy) ↦ (cleared, V)` is genuinely COUPLED — `V = va + Sfwd(vy)` and
  `cleared = vy + Sinv(V)` — so the physical post-state (the double sum from the state action, with these
  transformed values) is NOT `cosetBandStateTwo` and its amplitude classifier requires inverting the 2D map
  off-bad (`vy = za − Sinv(zy)`, `va = zy − Sfwd(vy)`).  That coupled coset-window bijection — showing the
  off-bad image of `W₀ × W_rY` is exactly `W₀ × W_(g_k^{ek}·rY%N)` — is the genuinely new infrastructure the
  full `ehWindowInPlaceReduced_onePass_twoCoset_offBad_univ` needs; it is NOT a product-factorization of two
  independent single-register shifts (the runway offsets couple).  The IDEAL-side mass is now proved
  (`cosetBandStateTwo_jointWrapBad2_mass_le`, ≤ 2·numWin/2^cm); what still requires the coupled bijection are
  (i) the PHYSICAL-side amplitude classifier / mass (the transformed double sum), and (ii) the off-bad
  agreement.  The residue core (C), the amplitude classifier (B), the joint bad set + ideal mass (A), the
  named coupled-map helpers, the injective transport (`bandEmbed2`), and the exact `uc_eval` state action are
  its prerequisites and are all landed kernel-clean here.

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
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState cosetState_normSq cosetState_normalized)
open FormalRV.Shor.CosetBornWeight (bornWeightOn bornWeightOn_union_le)
open FormalRV.Shor.SelectedCosetAccumulatorBridge (accMapState accTopWrapBad
  cosetState_bornWeightOn_accTopWrapBad_le)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (expTableModN ehWindowPassReduced)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced (ehWindowInPlaceReduced
  ehWindowInPlaceReduced_per_term ehWindowInPlaceReduced_wellTyped
  ehWindowInPlaceReduced_per_term_residues)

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

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_apply_embed2
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_apply_offEmbed2
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.cosetBandStateTwo_jointWrapBad2_mass_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_twoCoset_good_output_residues
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.ehWindowInPlaceReduced_on_cosetBandStateTwo
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset.bandEmbed2_injective

end FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset
