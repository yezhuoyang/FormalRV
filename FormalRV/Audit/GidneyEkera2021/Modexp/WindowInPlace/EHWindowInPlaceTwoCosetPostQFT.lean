/-
  FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT — Round 38: the POST-QFT wrapper for the
  Round-37 two-coset one-pass PRE-QFT summed good-outcome transfer.

  Round 37 closed the LITERAL pre-QFT two-coset summed transfer
  (`EHFoldComposition.ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_summed_good_transfer_R`).  This file
  feeds the generic post-QFT engine `EHSelectedRepOffBad.control_qft_summed_good_transfer` on the SAME
  physical/ideal states, without inventing a new circuit.

  The ONLY obstruction is a REGISTER-ORDER (`add_comm`) dimension cast.  The native footprint dimension is
  DATA-first, `expTopIdx = eBaseDefault + numExpWin*wE` (`rfl`), while `control_qft_summed_good_transfer`
  wants the CONTROL-first layout `2 ^ ((a + b) + dimT)` with `a + b = numExpWin*wE` (the exponent/control
  register, QFT-ed) and `dimT = eBaseDefault` (the data register, untouched).  Deliverable A below supplies
  the three `Fin.cast` bridges (`postqft_dim_eq`, `postqft_quot_eq/_bridge`, `jointIdx_postqft_cast`) that
  transport a `QState (2^expTopIdx)` fact to the control-first layout.  `QState.cast` moves the state,
  `jointIdx_postqft_cast` moves the joint index.

  Kernel-clean: no `sorry`, no `native_decide`, no new axioms.  Resource counting remains forbidden.
-/
import FormalRV.Audit.GidneyEkera2021.Deviation.Fold.EHFoldComposition
import FormalRV.Audit.GidneyEkera2021.Modexp.Coset.CosetFactoringCircuitPrepared
namespace FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT

open FormalRV.Framework (uc_eval basis_vector)
open FormalRV.SQIRPort (QState prob_partial_meas)
open FormalRV.SQIRPort.ApproxTransfer (jointIdx)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Shor.GidneyInPlace.PhaseMarginalLift (DataRelabelAgreeOff)
open FormalRV.Shor.WindowedCircuit (expTopIdx eBaseDefault)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (cosetBandSwap cosetBand_quot_eq)
open FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad (control_qft_summed_good_transfer)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced (ehWindowInPlaceReduced)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset
  (cosetBandStateTwoExpSuperR cosetBandStateTwoIdealSuperR twoCosetDataBadY
   ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R
   ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_phys_badMass_R
   ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_ideal_badMass_R)
open FormalRV.BQAlgo

/-! ### Deliverable A — the register-order (`add_comm`) dimension-cast bridges. -/

/-- The control-first layout dimension equals the native footprint dimension.  Since
    `expTopIdx = eBaseDefault + numExpWin*wE` (`rfl`) and `a + b = numExpWin*wE`, the control-first
    `(a+b) + eBaseDefault` is the `add_comm` image of the data-first `expTopIdx`. -/
theorem postqft_dim_eq (wE wM bits numWin numExpWin a b : Nat) (hctrl : a + b = numExpWin * wE) :
    (a + b) + eBaseDefault wE wM bits numWin = expTopIdx wE wM bits numWin numExpWin := by
  rw [hctrl]; exact Nat.add_comm _ _

/-- The control-first data quotient reduces to the data-band dimension `2^eBaseDefault`. -/
theorem postqft_quot_eq (wE wM bits numWin a b : Nat) :
    2 ^ ((a + b) + eBaseDefault wE wM bits numWin) / 2 ^ (a + b) = 2 ^ eBaseDefault wE wM bits numWin := by
  rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)

/-- The control-first data quotient equals the native (`cosetBand_quot_eq`) data quotient — both are
    `2^eBaseDefault`. -/
theorem postqft_quot_bridge (wE wM bits numWin numExpWin a b : Nat) :
    2 ^ ((a + b) + eBaseDefault wE wM bits numWin) / 2 ^ (a + b)
      = 2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE) :=
  (postqft_quot_eq wE wM bits numWin a b).trans
    (cosetBand_quot_eq wE wM bits numWin numExpWin).symm

/-- **★★ The joint-index register-order cast.**  Under the `add_comm` dimension cast, the control-first
    joint index `jointIdx (Nat.le_add_right …) x y` maps to the native data-first joint index
    `jointIdx hle (cast x) (cast y)` — both are `x.val · (data quotient) + y.val`, and the two data
    quotients agree (`postqft_quot_bridge`). -/
theorem jointIdx_postqft_cast (wE wM bits numWin numExpWin a b : Nat) (hctrl : a + b = numExpWin * wE)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (x : Fin (2 ^ (a + b))) (y : Fin (2 ^ ((a + b) + eBaseDefault wE wM bits numWin) / 2 ^ (a + b))) :
    Fin.cast (congrArg (2 ^ ·) (postqft_dim_eq wE wM bits numWin numExpWin a b hctrl))
        (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) (eBaseDefault wE wM bits numWin))) x y)
      = jointIdx (pow_dvd_pow 2 hle) (Fin.cast (congrArg (2 ^ ·) hctrl) x)
          (Fin.cast (postqft_quot_bridge wE wM bits numWin numExpWin a b) y) := by
  apply Fin.ext
  show (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) (eBaseDefault wE wM bits numWin))) x y).val
      = (jointIdx (pow_dvd_pow 2 hle) (Fin.cast (congrArg (2 ^ ·) hctrl) x)
          (Fin.cast (postqft_quot_bridge wE wM bits numWin numExpWin a b) y)).val
  simp only [jointIdx, Fin.val_cast]
  congr 1
  exact congrArg (fun q => (x : ℕ) * q) (postqft_quot_bridge wE wM bits numWin numExpWin a b)

/-- **★★ The control-first total bad mass over `badY_cast` IS the native Round-37 total bad mass.**  For any
    footprint state `ψ`, the control-first Born mass of its `add_comm`-cast on `badY_cast` (the native data bad
    set reindexed to the control-first quotient) equals the native Round-37 total bad mass of `ψ` — via the
    `Fin.cast` reindex of the outer `x`-sum (`finCongr`), the `y`-sum (`Finset.sum_image`), and the joint index
    (`jointIdx_postqft_cast`). -/
theorem postqft_mass_transport (wE wM bits numWin numExpWin a b : Nat) (hctrl : a + b = numExpWin * wE)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin) (N cm : Nat)
    (ψ : QState (2 ^ expTopIdx wE wM bits numWin numExpWin)) :
    (∑ x : Fin (2 ^ (a + b)),
        ∑ y ∈ (((twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm)).image
            (Fin.cast (postqft_quot_bridge wE wM bits numWin numExpWin a b).symm)),
          Complex.normSq
            ((colReindex (postqft_dim_eq wE wM bits numWin numExpWin a b hctrl).symm ψ)
              (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) (eBaseDefault wE wM bits numWin))) x y) 0))
      = ∑ x : Fin (2 ^ (numExpWin * wE)),
          ∑ y' ∈ (twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
            Complex.normSq (ψ (jointIdx (pow_dvd_pow 2 hle) x y') 0) := by
  classical
  refine Fintype.sum_equiv (finCongr (congrArg (2 ^ ·) hctrl)) _ _ (fun x => ?_)
  rw [Finset.sum_image (fun p _ q _ hpq => Fin.cast_injective _ hpq)]
  refine Finset.sum_congr rfl (fun y' _ => ?_)
  congr 1
  show ψ (Fin.cast (congrArg (2 ^ ·) (postqft_dim_eq wE wM bits numWin numExpWin a b hctrl))
        (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) (eBaseDefault wE wM bits numWin))) x
          (Fin.cast (postqft_quot_bridge wE wM bits numWin numExpWin a b).symm y'))) 0
      = ψ (jointIdx (pow_dvd_pow 2 hle) (finCongr (congrArg (2 ^ ·) hctrl) x) y') 0
  congr 1
  rw [jointIdx_postqft_cast wE wM bits numWin numExpWin a b hctrl hle x
    (Fin.cast (postqft_quot_bridge wE wM bits numWin numExpWin a b).symm y')]
  congr 1

/-- **★★ The pre-QFT off-bad agreement transports to the control-first layout** (identity relabel `σ=1`).
    `QState.cast` moves each state and `jointIdx_postqft_cast` moves the joint index; the `badY_cast`
    membership is the `Fin.cast`-image of the native `dataBadY`, so `y ∉ badY_cast ⟺ cast y ∉ dataBadY`. -/
theorem postqft_agree_transport (wE wM bits numWin numExpWin a b : Nat) (hctrl : a + b = numExpWin * wE)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin) (N cm : Nat)
    (φ_phys φ_ideal : QState (2 ^ expTopIdx wE wM bits numWin numExpWin))
    (hagree : DataRelabelAgreeOff (pow_dvd_pow 2 hle) φ_phys φ_ideal 1
      ((twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
        (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm))) :
    DataRelabelAgreeOff (pow_dvd_pow 2 (Nat.le_add_right (a + b) (eBaseDefault wE wM bits numWin)))
      (colReindex (postqft_dim_eq wE wM bits numWin numExpWin a b hctrl).symm φ_phys)
      (colReindex (postqft_dim_eq wE wM bits numWin numExpWin a b hctrl).symm φ_ideal)
      1
      (((twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
          (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm)).image
        (Fin.cast (postqft_quot_bridge wE wM bits numWin numExpWin a b).symm)) := by
  classical
  intro x y hy
  have hy' : (Fin.cast (postqft_quot_bridge wE wM bits numWin numExpWin a b) y)
      ∉ (twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
          (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm) := by
    intro hmem
    exact hy (Finset.mem_image.mpr
      ⟨Fin.cast (postqft_quot_bridge wE wM bits numWin numExpWin a b) y, hmem, by
        apply Fin.ext; simp only [Fin.val_cast]⟩)
  show φ_phys (Fin.cast (congrArg (2 ^ ·) (postqft_dim_eq wE wM bits numWin numExpWin a b hctrl))
        (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) (eBaseDefault wE wM bits numWin))) x y)) 0
      = φ_ideal (Fin.cast (congrArg (2 ^ ·) (postqft_dim_eq wE wM bits numWin numExpWin a b hctrl))
          (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) (eBaseDefault wE wM bits numWin))) x y)) 0
  rw [jointIdx_postqft_cast wE wM bits numWin numExpWin a b hctrl hle x y]
  exact hagree (Fin.cast (congrArg (2 ^ ·) hctrl) x)
    (Fin.cast (postqft_quot_bridge wE wM bits numWin numExpWin a b) y) hy'

/-! ### Deliverables B + C — the two-coset POST-QFT summed good-outcome transfer on the real gate. -/

/-- **★★★ Deliverables B + C (Round 38) — the genuinely TWO-COSET POST-QFT summed good-outcome transfer.**
    The Round-37 pre-QFT two-coset agreement (`σ=1`) + the two total bad-mass bounds feed the generic
    post-QFT engine `control_qft_summed_good_transfer` VERBATIM through the register-order (`add_comm`)
    dimension cast (`a + b = numExpWin*wE` the exponent/control register, `dimT = eBaseDefault` the data
    register).  Over any good-outcome set `Good`, the summed POST-QFT (control-inverse-QFT'd) physical
    probability dominates the ideal up to `ε₁ + ε₂` with `ε₁ = ε₂ = (∑ₑ‖c e‖²)·(2·numWin/2^cm)` — i.e. the
    one-pass penalty is `2·(∑ₑ‖c e‖²)·(2·numWin/2^cm)`.  The statement literally contains the ACTUAL reduced
    in-place gate `uc_eval (Gate.toUCom … (ehWindowInPlaceReduced …))` and `cosetBandStateTwoExpSuperR` (both
    inside the `QState.cast`), under `uc_eval (liftedTwoRegQFT …)`. -/
theorem ehWindowInPlaceReduced_onePass_twoCoset_post_qft_summed_good_transfer_R
    (wE wM bits g_k g_kinv N numWin numExpWin cm k a b : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (ha : 0 < a) (hb : 0 < b) (hctrl : a + b = numExpWin * wE)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hR : ∀ e, R e < N)
    (hgg : g_k * g_kinv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (Good : Finset (Fin (2 ^ (a + b)))) :
    (∑ x ∈ Good, prob_partial_meas (basis_vector (2 ^ (a + b)) x.val)
        (uc_eval (liftedTwoRegQFT a b (eBaseDefault wE wM bits numWin))
          * colReindex (postqft_dim_eq wE wM bits numWin numExpWin a b hctrl).symm
              (permState (cosetBandSwap wE wM bits numWin numExpWin)
                (cosetBandStateTwoIdealSuperR wE wM bits numWin numExpWin N cm g_k k R c))))
      - (((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (2 * (numWin : ℝ) / 2 ^ cm))
         + ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (2 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ Good, prob_partial_meas (basis_vector (2 ^ (a + b)) x.val)
          (uc_eval (liftedTwoRegQFT a b (eBaseDefault wE wM bits numWin))
            * colReindex (postqft_dim_eq wE wM bits numWin numExpWin a b hctrl).symm
                (permState (cosetBandSwap wE wM bits numWin numExpWin)
                  (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
                      (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
                    * cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c))) := by
  refine control_qft_summed_good_transfer a b (eBaseDefault wE wM bits numWin) ha hb _ _ 1 _
    (postqft_agree_transport wE wM bits numWin numExpWin a b hctrl hle N cm _ _
      (ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R wE wM bits g_k g_kinv N numWin
        numExpWin cm k R c hwM hk hwEM hb1 hbits hN hnw hR (by omega) hgg hle))
    Good _ _ ?_ ?_
  · rw [postqft_mass_transport wE wM bits numWin numExpWin a b hctrl hle N cm _]
    exact ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_phys_badMass_R wE wM bits g_k g_kinv N numWin
      numExpWin cm k R c hwM hk hwEM hb1 hbits hN hnw hR hgg hbudget hle
  · simp only [Equiv.Perm.coe_one, id_eq]
    rw [postqft_mass_transport wE wM bits numWin numExpWin a b hctrl hle N cm _]
    exact ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_ideal_badMass_R wE wM bits g_k N numWin
      numExpWin cm k R c hbits hN hnw hbudget hle

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT.postqft_dim_eq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT.jointIdx_postqft_cast
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT.postqft_mass_transport
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT.postqft_agree_transport
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT.ehWindowInPlaceReduced_onePass_twoCoset_post_qft_summed_good_transfer_R

end FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT
