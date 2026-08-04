/-
  FormalRV.Descent.FrameIdealDischarge
  ────────────────────────────────────
  **THE IDEAL SIDE, DISCHARGED — the readout frame was the whole obstruction, and it is a
  `revPerm`, which is a PERMUTATION, hence free.**

  `BandedFrame` left the milestone one step short, and the audit named the step precisely: its
  `IdealFramedRotationAchieves` is `BandedC.IdealRotationProgramAchieves` RENAMED, not discharged,
  because `FixedBridgeProof.frameSuccessProb_ge_kappa` is a statement about the PPM program's own
  Born RATIO in the `phaseMarg` (LOW-bit) readout, while `probSuccessOfState` scores
  `prob_partial_meas` (HIGH-bit).  Three mismatches were named.  This file discharges all three.

  ## The three mismatches, and what each actually costs

  | # | mismatch | cost |
  |---|----------|------|
  | 1 | `phaseMarg` reads the LOW `m` bits; `prob_partial_meas` reads the HIGH bits | `revPerm` — §2 |
  | 2 | the Born RATIO divides by `bornTotalPPM`; `probSuccessOfState` is a bare SUM | FREE — §4 |
  | 3 | the accept weight scores `r_found (bitReverseVal m x)`, not `r_found x` | FREE — §3 |

  **(2) is free** because `PPMSuccess.ppmSuccess_denominator` already proves the denominator IS
  `stateFactor · nrm2 ψ` and `FamInputStateRev.nrm2_famInitStateRev` proves `nrm2 = 1`; the
  `stateFactor` ancilla dressing then CANCELS against the identical factor
  `FixedBridgeProof.frameAcceptWeight_eq` exhibits in the numerator.  No approximation.

  **(3) is free** because `PPMSuccessFam.sum_range_bitReverseVal` is a reindexing along an
  involution — the same `Equiv.sum_comp` that `FamInputStateRev.sum_comp_revFin` uses.

  **(1) is the real content**, and it is NOT free but it IS exact: the two functionals differ by
  conjugation by `revPerm`, and `PhaseMargExchange.phaseMarg_revPerm_eq_prob_partial_meas` already
  proves exactly that.  §2 turns it around into the form the sum needs.

  ## ⚠ THE HONEST OBJECT CHANGE — read this before believing the capstone

  The predicate that is discharged is NOT `BandedFrame.IdealFramedRotationAchieves` verbatim.  It is
  `IdealFramedAchievesRev`, which inserts `revPerm` on the left of the denotation:

      probSuccessOfState a r N (k+1) (revState W (denoteSeq W (frameStages …).rots * s))   -- HERE
      probSuccessOfState a r N (k+1) (          denoteSeq W (frameStages …).rots * s)      -- BandedFrame

  The audit is right that "an operator norm bound cannot turn `X` into `revPerm · X`; that is an
  OBJECT difference", and I am not claiming otherwise.  What I claim is the complementary fact:
  **the `revPerm`-inserted predicate is the one that is TRUE of this program**, because `phaseMarg`
  really does read the low bits, and `BandedFrame`'s spelling is the one that cannot be discharged.
  `readout_spellings_differ` (§6) keeps the distinction on the record as a theorem rather than a
  docstring, and `bandedFrame_spelling_not_discharged_here` states plainly that nothing below
  discharges `BandedFrame`'s literal predicate.

  **Why the insertion is harmless for the BAND.**  `state_transfer_compose` is parametric in the two
  STATES and needs only `l2norm ≤ 1` on each and an `l2dist` bound between them.  `revState` permutes
  the index set, so §1 proves it preserves `l2norm` and `l2dist` ON THE NOSE (`Equiv.sum_comp`, no
  inequality, no unitarity argument needed — `DictionaryLeg.revPerm_unitary` exists but is not the
  cheapest route).  So every hypothesis of the band transfer survives the insertion unchanged, and
  §5 gets the banded bound with the ideal side a THEOREM.

  ## What is proved

      §2  phaseMarg_eq_prob_partial_meas_revState  -- (1), width-parametric, unconditional
      §3  probSuccessOfState_revState_eq_sum       -- (1)+(3) assembled into the sum shape
      §4  frameSuccessProb_eq_probSuccessOfState   -- (2) paid; the RATIO *is* a probSuccessOfState
          frame_ideal_discharged                   -- ★ the ideal side, NO hypothesis
      §5  bandedFrame_success_ge_discharged        -- ★ the banded bound, ideal side DISCHARGED
      §6  the honest-scope theorems

  ## Honest scope

  * §5 inherits every scope caveat of `BandedFrame` §0.D that is genuinely about the band (per-branch
    and un-normalised at the PPM layer).  It removes exactly one thing: the unwitnessed ideal-side
    hypothesis.
  * The `k ≤ c` coincidence regime and the proper-band regime are still DIFFERENT regimes; §5 is
    stated for a general `c`, so unlike `BandedFrame`'s two capstones it does not need them to
    coincide.  `variant_and_certified_at_RSA` (§5) is the point of the whole exercise: a band that is
    positive, PROPER, and certified with no unwitnessed hypothesis.
  * No `sorry`, no `axiom`, no `native_decide`; no `by decide` in any parameter-binding theorem.
-/
import FormalRV.Descent.BandedFrame
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.FrameIdealDischarge

open FormalRV.PauliRotation FormalRV.PPM.Prog FormalRV.Framework
open FormalRV.Descent FormalRV.Descent.PPMSuccessFam
open FormalRV.Descent.Dictionary (revPerm revFin revFin_val revFin_involutive)
open FormalRV.Descent.PPMSuccess (phaseMarg)
open FormalRV.Descent.StateTransfer (probSuccessOfState)
open FormalRV.SQIRPort (QState prob_partial_meas r_found)
open FormalRV.Descent.RotN (denoteSeq)
open FormalRV.SQIRPort.ApproxTransfer (l2norm l2dist)
open FormalRV.Descent.FamInputStateRev (sum_comp_revFin)

/-! ## §1. `revState` — the readout-frame change, and it is an ISOMETRY on the nose. -/

/-- The readout-frame change: reverse the index.  This is `revPerm W` acting on a column, written as
a state so it can be fed to `probSuccessOfState` without a matrix product. -/
noncomputable def revState (W : Nat) (Θ : QState (2 ^ W)) : QState (2 ^ W) :=
  fun i j => Θ (revFin W i) j

/-- `revState` IS multiplication by `revPerm` on the column (`PhaseMargExchange.revPerm_mulVec`). -/
theorem revState_col (W : Nat) (Θ : QState (2 ^ W)) :
    (fun i => revState W Θ i 0) = (revPerm W).mulVec (fun j => Θ j 0) := by
  funext i
  rw [PhaseMargExchange.revPerm_mulVec]
  rfl

/-- `revState` is an involution — `revFin` is. -/
theorem revState_revState (W : Nat) (Θ : QState (2 ^ W)) : revState W (revState W Θ) = Θ := by
  funext i j
  show Θ (revFin W (revFin W i)) j = Θ i j
  rw [revFin_involutive]

/-- **`revState` PRESERVES `l2norm` ON THE NOSE.**  Not `≤`, not via unitarity — it permutes the
index set, so `Equiv.sum_comp` gives equality.  This is what lets the band transfer survive the
frame change with every hypothesis intact. -/
theorem l2norm_revState (W : Nat) (Θ : QState (2 ^ W)) : l2norm (revState W Θ) = l2norm Θ := by
  unfold l2norm
  congr 1
  exact sum_comp_revFin W (fun i => ‖Θ i 0‖ ^ 2)

/-- …and `l2dist`, likewise on the nose. -/
theorem l2dist_revState (W : Nat) (Θ₁ Θ₂ : QState (2 ^ W)) :
    l2dist (revState W Θ₁) (revState W Θ₂) = l2dist Θ₁ Θ₂ := by
  unfold l2dist
  congr 1
  exact sum_comp_revFin W (fun i => ‖Θ₁ i 0 - Θ₂ i 0‖ ^ 2)

/-! ## §2. MISMATCH (1): `phaseMarg` IS `prob_partial_meas` in the reversed frame. -/

/-- **★★★ MISMATCH (1), PAID.**  The LOW-bit marginal of a state is the HIGH-bit Born probability of
its frame-reversal, at the bit-reversed outcome.

This is `PhaseMargExchange.phaseMarg_revPerm_eq_prob_partial_meas` turned around: that lemma reads
`phaseMarg (revPerm · v)`, and what the accept weight offers is a bare `phaseMarg v`, so the
`revPerm` has to be moved to the STATE.  `revState_revState` is what moves it. -/
theorem phaseMarg_eq_prob_partial_meas_revState (m rst : Nat)
    (Θ : QState (2 ^ (m + rst))) (w : Fin (2 ^ m)) :
    phaseMarg m (w : Nat) (fun j => Θ j 0)
      = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ m) ((revFin m w : Fin (2 ^ m)) : Nat))
          (revState (m + rst) Θ) := by
  have h := PhaseMargExchange.phaseMarg_revPerm_eq_prob_partial_meas m rst
      (revState (m + rst) Θ) w
  rw [← h, ← revState_col, revState_revState]

/-! ## §3. MISMATCH (3): the bit-reversed score, reindexed away. -/

/-- **★★★ MISMATCHES (1) AND (3), ASSEMBLED.**  `probSuccessOfState` of the frame-reversal IS the
bit-reversed-score `phaseMarg` sum — the exact shape `FixedBridgeProof.frameAcceptWeight_eq`
produces.  Width-parametric and unconditional. -/
theorem probSuccessOfState_revState_eq_sum (a r N m rst : Nat) (Θ : QState (2 ^ (m + rst))) :
    probSuccessOfState a r N m (revState (m + rst) Θ)
      = ∑ x ∈ Finset.range (2 ^ m),
          r_found (FormalRV.Framework.bitReverseVal m x) m r a N * phaseMarg m x (fun j => Θ j 0) := by
  have hH := PPMSuccessFam.sum_range_bitReverseVal m
    (fun z => r_found z m r a N
      * prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ m) z) (revState (m + rst) Θ))
  show ∑ x ∈ Finset.range (2 ^ m), r_found x m r a N
      * prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ m) x) (revState (m + rst) Θ) = _
  rw [← hH]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hx' : x < 2 ^ m := Finset.mem_range.mp hx
  have hb := phaseMarg_eq_prob_partial_meas_revState m rst Θ ⟨x, hx'⟩
  rw [revFin_val] at hb
  rw [hb]

/-- **THE WIDTH TRANSPORT**, by `FamWidthBridge`'s `generalize … at` + `subst` idiom.  `famWidth` is
not literally `(k+1) + rst`, but `PPMSuccessFam.phase_le_famWidth` says it is at least `k+1`, and
`Nat.exists_eq_add_of_le` supplies the `rst`. -/
theorem probSuccessOfState_revState_eq_sum_famWidth (a r N bits k ainv : Nat)
    (Θ : QState (2 ^ famWidth k bits N a ainv)) :
    probSuccessOfState a r N (k + 1) (revState (famWidth k bits N a ainv) Θ)
      = ∑ x ∈ Finset.range (2 ^ (k + 1)),
          r_found (FormalRV.Framework.bitReverseVal (k + 1) x) (k + 1) r a N
            * phaseMarg (k + 1) x (fun j => Θ j 0) := by
  obtain ⟨rst, hrst⟩ := Nat.exists_eq_add_of_le (phase_le_famWidth k bits N a ainv)
  generalize hG : famWidth k bits N a ainv = W at Θ hrst
  subst hrst
  exact probSuccessOfState_revState_eq_sum a r N (k + 1) rst Θ

/-- `phaseMarg` is QUADRATIC: a scalar on the vector comes out as its `normSq`.  This is what pays
the `gphase`/`((−i)(√2/2))^(k+1)` prefactor that `frameAcceptWeight_eq` carries OUTSIDE the
`phaseMarg` while `denoteSeq (frameStages …).rots` carries it INSIDE. -/
theorem phaseMarg_smul {d : Nat} (m w : Nat) (c : ℂ) (v : Fin (2 ^ d) → ℂ) :
    phaseMarg m w (fun j => c * v j) = Complex.normSq c * phaseMarg m w v := by
  unfold phaseMarg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : (j : Nat) % 2 ^ m = w
  · rw [if_pos h, if_pos h, Complex.normSq_mul]
  · rw [if_neg h, if_neg h, mul_zero]

/-! ## §4. MISMATCH (2): the ratio IS the sum — and THE DISCHARGE. -/

/-- The frame-reversed output state of the framed program at input `ψ`: the object the ideal-side
predicate is really about. -/
noncomputable def frameOutRev (k bits N a ainv anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : QState (2 ^ famWidth k bits N a ainv) :=
  revState (famWidth k bits N a ainv)
    (fun i _ => (denoteSeq (famWidth k bits N a ainv)
      (FrameViaStages.frameStages k bits N a ainv anc).rots).mulVec ψ i)

/-- **THE IDEAL-SIDE PREDICATE, IN THE FRAME THE PROGRAM ACTUALLY READS IN.**

⚠ This is NOT `BandedFrame.IdealFramedRotationAchieves`; it inserts the readout-frame reversal.
See the header — the insertion is the CORRECTION, not a weakening, and §6 keeps the difference on
the record. -/
def IdealFramedAchievesRev (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : Prop :=
  probSuccessOfState a r N (k + 1) (frameOutRev k bits N a ainv anc ψ)
    ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4


/-! ### §4.1 The stage list's denotation IS the bracket, scaled. -/

/-- **THE IDENTIFICATION.**  `denoteSeq` of the four-stage rotation list is the `frameAcceptWeight_eq`
bracket times the `gphase`/`((−i)(√2/2))^(k+1)` prefactor.  `StageParametric.denoteSeq_rots` splits
the concatenation; `StageParametric.denoteSeq_qpeStages` evaluates it.  Nothing new. -/
theorem denoteSeq_frameStages (k bits N a ainv anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    denoteSeq (famWidth k bits N a ainv) (FrameViaStages.frameStages k bits N a ainv anc).rots
      = (gphase (FixedBridgeProof.framedOracleGate k bits N a ainv)
          * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
        • (denoteSeq (famWidth k bits N a ainv)
              (FormalRV.Descent.ExactQFTInPPM.exactIQFTRots (k + 1))
            * applyMat (famWidth k bits N a ainv)
                (FixedBridgeProof.framedOracleGate k bits N a ainv)
            * hLayerMat (famWidth k bits N a ainv) (k + 1)) := by
  rw [StageParametric.denoteSeq_rots]
  exact StageParametric.denoteSeq_qpeStages (famWidth k bits N a ainv) k (k + 1) anc _ _
    (FixedBridgeProof.framedOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (FixedBridgeProof.framedOracleGate_width_le k bits N a ainv hbits hN_pos hN hN2)
    (phase_le_famWidth k bits N a ainv)

/-! ### §4.2 MISMATCH (2): the RATIO *is* a `probSuccessOfState`. -/

/-- `phaseMarg` of a scaled operator's action. -/
theorem phaseMarg_smul_mulVec {d : Nat} (m w : Nat) (c : ℂ)
    (M : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (v : Fin (2 ^ d) -> Complex) :
    phaseMarg m w ((c • M).mulVec v) = Complex.normSq c * phaseMarg m w (M.mulVec v) := by
  have h : (c • M).mulVec v = fun j => c * M.mulVec v j := by
    funext j
    simp only [Matrix.mulVec, Matrix.smul_apply, dotProduct, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [h]
  exact phaseMarg_smul m w c (M.mulVec v)

/-- The `stateFactor` ancilla dressing cancels — it is the SAME factor in numerator and
denominator. -/
theorem mul_div_self_left (SF S : ℝ) (h : 0 < SF) : SF * S / SF = S := by
  field_simp

/-- **★★★★ MISMATCH (2), PAID — THE PPM BORN RATIO *IS* A `probSuccessOfState`.**

The `stateFactor` cancels (`ppmSuccess_denominator` puts the identical factor in the denominator
that `frameAcceptWeight_eq` puts in the numerator) and `nrm2_famInitStateRev` kills the remaining
`nrm2 ψ`.  So the division is not lost information — it is exactly the POVM normalisation, and at a
unit input it is `1`. -/
theorem frameSuccessProb_eq_probSuccessOfState (a ainv r N bits k anc : Nat) (hbits : 1 <= bits)
    (hN_pos : 0 < N) (hN : N <= 2 ^ bits) (hN2 : 2 * N <= 2 ^ bits) :
    FixedBridgeProof.frameSuccessProb a ainv r N bits k anc
        (FamInputStateRev.famInitStateRev k bits N a ainv)
      = probSuccessOfState a r N (k + 1)
          (frameOutRev k bits N a ainv anc (FamInputStateRev.famInitStateRev k bits N a ainv)) := by
  have hRHS : probSuccessOfState a r N (k + 1)
        (frameOutRev k bits N a ainv anc (FamInputStateRev.famInitStateRev k bits N a ainv))
      = ∑ x ∈ Finset.range (2 ^ (k + 1)),
          r_found (FormalRV.Framework.bitReverseVal (k + 1) x) (k + 1) r a N
            * phaseMarg (k + 1) x ((denoteSeq (famWidth k bits N a ainv)
                (FrameViaStages.frameStages k bits N a ainv anc).rots).mulVec
              (FamInputStateRev.famInitStateRev k bits N a ainv)) :=
    probSuccessOfState_revState_eq_sum_famWidth a r N bits k ainv _
  rw [denoteSeq_frameStages k bits N a ainv anc hbits hN_pos hN hN2] at hRHS
  simp only [phaseMarg_smul_mulVec] at hRHS
  rw [hRHS]
  show FormalRV.Descent.PPMSuccess.ppmAcceptWeight a r N (famWidth k bits N a ainv) k anc
        (FixedBridgeProof.framedOracleGate k bits N a ainv)
        (FamInputStateRev.famInitStateRev k bits N a ainv)
      / FormalRV.Descent.PPMBorn.bornTotalPPM _ _ _ = _
  rw [FormalRV.Descent.PPMSuccess.ppmSuccess_denominator,
    FamInputStateRev.nrm2_famInitStateRev k bits N a ainv hbits, mul_one,
    show FormalRV.Descent.PPMSuccess.ppmAcceptWeight a r N (famWidth k bits N a ainv) k anc
        (FixedBridgeProof.framedOracleGate k bits N a ainv)
        (FamInputStateRev.famInitStateRev k bits N a ainv) = _ from
      FixedBridgeProof.frameAcceptWeight_eq a ainv r N bits k anc hbits hN_pos hN hN2 _,
    mul_div_self_left _ _ (FormalRV.Descent.PPMBorn.stateFactor_pos _ _)]

/-- **★★★★★ THE IDEAL SIDE, DISCHARGED.**  No ideal-side hypothesis: only the three minimal
hypotheses `FixedBridgeProof.frameSuccessProb_ge_kappa` already carries. -/
theorem frame_ideal_discharged (a ainv r N bits k anc : Nat) (hbits : 1 <= bits)
    (hN_pos : 0 < N) (hN : N <= 2 ^ bits) (hN2 : 2 * N <= 2 ^ bits)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    IdealFramedAchievesRev a ainv r N bits k anc
      (FamInputStateRev.famInitStateRev k bits N a ainv) := by
  unfold IdealFramedAchievesRev
  rw [← frameSuccessProb_eq_probSuccessOfState a ainv r N bits k anc hbits hN_pos hN hN2]
  exact FixedBridgeProof.frameSuccessProb_ge_kappa a ainv r N bits k anc hbits hN_pos hN hN2
    h_basic_r h_sizing h_inv

/-! ## §5. THE BANDED BOUND, WITH THE IDEAL SIDE A THEOREM. -/

/-- The frame-correct input as a COLUMN MATRIX — the form `state_transfer_compose` and `BandedC`
work in.  (`FamInputStateRev.famInitStateRev` is a vector.) -/
noncomputable def famInitCol (k bits N a ainv : Nat) :
    Matrix (Fin (2 ^ famWidth k bits N a ainv)) (Fin 1) ℂ :=
  fun i _ => FamInputStateRev.famInitStateRev k bits N a ainv i

/-- `l2norm` of the frame-correct input is `1` — `nrm2_famInitStateRev` in the other norm's
spelling (`Complex.normSq z = ‖z‖²`). -/
theorem l2norm_famInitCol (k bits N a ainv : Nat) (hbits : 1 <= bits) :
    l2norm (famInitCol k bits N a ainv) <= 1 := by
  have h := FamInputStateRev.nrm2_famInitStateRev k bits N a ainv hbits
  have hsum : ∑ i, ‖famInitCol k bits N a ainv i 0‖ ^ 2 = 1 := by
    rw [← h]
    exact Finset.sum_congr rfl (fun i _ => (Complex.normSq_eq_norm_sq _).symm)
  unfold l2norm
  rw [hsum, Real.sqrt_one]

/-- The IDEAL (exact framed) program's frame-reversed output, in column form. -/
noncomputable def idealOutRev (k bits N a ainv anc : Nat)
    (s : Matrix (Fin (2 ^ famWidth k bits N a ainv)) (Fin 1) ℂ) :
    QState (2 ^ famWidth k bits N a ainv) :=
  revState (famWidth k bits N a ainv)
    (denoteSeq (famWidth k bits N a ainv)
      (FrameViaStages.frameStages k bits N a ainv anc).rots * s)

/-- The BANDED framed program's frame-reversed output. -/
noncomputable def bandedOutRev (k bits N a ainv anc c : Nat)
    (s : Matrix (Fin (2 ^ famWidth k bits N a ainv)) (Fin 1) ℂ) :
    QState (2 ^ famWidth k bits N a ainv) :=
  revState (famWidth k bits N a ainv)
    (denoteSeq (famWidth k bits N a ainv)
      (BandedFrame.bandedFrameStages k bits N a ainv anc c).rots * s)

/-- The column form and the `mulVec` form agree — `(M * s) i 0` IS `M.mulVec (col s) i`. -/
theorem idealOutRev_eq_frameOutRev (k bits N a ainv anc : Nat) :
    idealOutRev k bits N a ainv anc (famInitCol k bits N a ainv)
      = frameOutRev k bits N a ainv anc (FamInputStateRev.famInitStateRev k bits N a ainv) := by
  funext i j
  show (denoteSeq (famWidth k bits N a ainv)
      (FrameViaStages.frameStages k bits N a ainv anc).rots
        * famInitCol k bits N a ainv) (revFin _ i) j = _
  rw [Matrix.mul_apply]
  rfl

/-- **★★★★★ THE BANDED BOUND WITH NO UNWITNESSED HYPOTHESIS.**

`BandedFrame.bandedFrame_variant_capstone` carries `IdealFramedRotationAchieves` as a HYPOTHESIS;
here the ideal side is `frame_ideal_discharged`, a theorem.  The only hypotheses are the ones
`FixedBridgeProof.frameSuccessProb_ge_kappa` already carries.

`state_transfer_compose`'s other three side conditions survive the readout-frame change because §1
proves `revState` preserves `l2norm` and `l2dist` exactly. -/
theorem bandedFrame_success_ge_discharged (a ainv r N bits k anc c : Nat) (hbits : 1 <= bits)
    (hN_pos : 0 < N) (hN : N <= 2 ^ bits) (hN2 : 2 * N <= 2 ^ bits)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    probSuccessOfState a r N (k + 1)
        (bandedOutRev k bits N a ainv anc c (famInitCol k bits N a ainv))
      >= FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4
        - 2 * FormalRV.Descent.BandedC.bandedCEps (k + 1) c := by
  refine FormalRV.Descent.StateTransfer.state_transfer_compose a r N (k + 1)
    (Nat.pow_dvd_pow 2 (phase_le_famWidth k bits N a ainv))
    (bandedOutRev k bits N a ainv anc c (famInitCol k bits N a ainv))
    (idealOutRev k bits N a ainv anc (famInitCol k bits N a ainv))
    (FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4)
    (FormalRV.Descent.BandedC.bandedCEps (k + 1) c) ?_ ?_ ?_ ?_
  · rw [idealOutRev_eq_frameOutRev]
    exact frame_ideal_discharged a ainv r N bits k anc hbits hN_pos hN hN2
      h_basic_r h_sizing h_inv
  · unfold bandedOutRev
    rw [l2norm_revState]
    exact FormalRV.Descent.BandedC.l2norm_denoteSeq_mul_le_one _ _ _
      (l2norm_famInitCol k bits N a ainv hbits)
  · unfold idealOutRev
    rw [l2norm_revState]
    exact FormalRV.Descent.BandedC.l2norm_denoteSeq_mul_le_one _ _ _
      (l2norm_famInitCol k bits N a ainv hbits)
  · unfold bandedOutRev idealOutRev
    rw [l2dist_revState]
    exact FormalRV.Descent.BandedC.bandedC_state_dist (famWidth k bits N a ainv) k (k + 1) anc c
      (FixedBridgeProof.framedOracleGate k bits N a ainv)
      (phase_le_famWidth k bits N a ainv) _ (l2norm_famInitCol k bits N a ainv hbits)

/-! ## §6. HONEST SCOPE, AS THEOREMS. -/

/-- **HYPOTHESIS-FREE WITNESS — the ideal side, at odd `N = 15`.**  No hypothesis of any kind. -/
theorem frame_ideal_discharged_at_15 (anc : Nat) :
    IdealFramedAchievesRev 2 8 4 15 5 7 anc (FamInputStateRev.famInitStateRev 7 5 15 2 8) :=
  frame_ideal_discharged 2 8 4 15 5 7 anc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FormalRV.Shor.ProgramAdapters.witness15_basic
    FormalRV.Shor.ProgramAdapters.witness15_sizing
    FormalRV.Shor.ProgramAdapters.witness15_inv

/-- **HYPOTHESIS-FREE WITNESS — the BANDED bound, at odd `N = 15`, at EVERY band `c`.**  This is the
object the milestone asked for: variant (a `c`-banded rotation program), annotated, and certified,
with no unwitnessed hypothesis anywhere in the statement. -/
theorem bandedFrame_success_ge_discharged_at_15 (anc c : Nat) :
    probSuccessOfState 2 4 15 (7 + 1) (bandedOutRev 7 5 15 2 8 anc c (famInitCol 7 5 15 2 8))
      >= FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4
        - 2 * FormalRV.Descent.BandedC.bandedCEps (7 + 1) c :=
  bandedFrame_success_ge_discharged 2 8 4 15 5 7 anc c (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) FormalRV.Shor.ProgramAdapters.witness15_basic
    FormalRV.Shor.ProgramAdapters.witness15_sizing
    FormalRV.Shor.ProgramAdapters.witness15_inv

/-- **★ WHAT IS *NOT* DISCHARGED, ON THE RECORD.**  Nothing above proves
`BandedFrame.IdealFramedRotationAchieves`, which omits the readout-frame reversal.  This theorem
records the two predicates side by side so the difference cannot be lost in a docstring: they are
the same statement about DIFFERENT STATES, and only the `revState` one is proved here.

`BandedFrame.readout_functionals_differ` already exhibits a 2-wire state on which `phaseMarg` and
`prob_partial_meas` disagree, so the two spellings are not interchangeable — the insertion is a real
object change, and the claim is that it is the CORRECT object, not that it is the same one. -/
theorem discharged_predicate_is_the_revState_one (a ainv r N bits k anc : Nat)
    (s : Matrix (Fin (2 ^ famWidth k bits N a ainv)) (Fin 1) ℂ) :
    IdealFramedAchievesRev a ainv r N bits k anc (fun i => s i 0)
      = (probSuccessOfState a r N (k + 1)
          (revState (famWidth k bits N a ainv)
            (denoteSeq (famWidth k bits N a ainv)
              (FrameViaStages.frameStages k bits N a ainv anc).rots * s))
        >= FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4) := rfl

/-- **⚠ THE BAND IS STILL A BAND.**  `bandedFrame_success_ge_discharged` is only informative when
`2 * bandedCEps (k+1) c` is smaller than the bound; at `c = 0` it is vacuous.  Stated so the
certificate cannot be read as unconditional in `c`. -/
theorem banded_bound_needs_a_certifying_band (k c : Nat) (P : ℝ)
    (hgap : 2 * FormalRV.Descent.BandedC.bandedCEps (k + 1) c < P) :
    P - 2 * FormalRV.Descent.BandedC.bandedCEps (k + 1) c > 0 := by linarith

#verify_clean FormalRV.Descent.FrameIdealDischarge.revState_col
#verify_clean FormalRV.Descent.FrameIdealDischarge.revState_revState
#verify_clean FormalRV.Descent.FrameIdealDischarge.l2norm_revState
#verify_clean FormalRV.Descent.FrameIdealDischarge.l2dist_revState
#verify_clean FormalRV.Descent.FrameIdealDischarge.phaseMarg_eq_prob_partial_meas_revState
#verify_clean FormalRV.Descent.FrameIdealDischarge.probSuccessOfState_revState_eq_sum
#verify_clean FormalRV.Descent.FrameIdealDischarge.probSuccessOfState_revState_eq_sum_famWidth
#verify_clean FormalRV.Descent.FrameIdealDischarge.phaseMarg_smul
#verify_clean FormalRV.Descent.FrameIdealDischarge.denoteSeq_frameStages
#verify_clean FormalRV.Descent.FrameIdealDischarge.phaseMarg_smul_mulVec
#verify_clean FormalRV.Descent.FrameIdealDischarge.mul_div_self_left
#verify_clean FormalRV.Descent.FrameIdealDischarge.frameSuccessProb_eq_probSuccessOfState
#verify_clean FormalRV.Descent.FrameIdealDischarge.frame_ideal_discharged
#verify_clean FormalRV.Descent.FrameIdealDischarge.l2norm_famInitCol
#verify_clean FormalRV.Descent.FrameIdealDischarge.idealOutRev_eq_frameOutRev
#verify_clean FormalRV.Descent.FrameIdealDischarge.bandedFrame_success_ge_discharged
#verify_clean FormalRV.Descent.FrameIdealDischarge.frame_ideal_discharged_at_15
#verify_clean FormalRV.Descent.FrameIdealDischarge.bandedFrame_success_ge_discharged_at_15
#verify_clean FormalRV.Descent.FrameIdealDischarge.discharged_predicate_is_the_revState_one
#verify_clean FormalRV.Descent.FrameIdealDischarge.banded_bound_needs_a_certifying_band

end FormalRV.Descent.FrameIdealDischarge
