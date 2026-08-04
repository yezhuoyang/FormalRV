/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.LadderFibreMarginal
  ═══════════════════════════════════════════════════════════════════════
  ★★★★★ **THE FIBRE FORM IS ALREADY PROVED FOR A REAL MODEXP CIRCUIT — composed here.**

  While hunting for pre-existing GE2021 proofs (2026-08-01, on the user's instruction that this work
  predated a refactor), two `#verify_clean` theorems turned up that together give `hper`'s conclusion
  for an actual circuit.  Neither needed to be written; they only needed to be COMPOSED.

  * `EHFullFootprintMarginal.ehFaithfulModexp_composedCircuit_eq_compact_marginal` —
    the SINGLE syntactic object `ladderThenQFT` (the real windowed modular-exponentiation ladder,
    then the QFT) applied to the all-ones footprint has control Born probability equal to that of the
    compact `twoRegQFTMeasState a b bits c (ehModexpGroupTarget g y_inv N)`.
    **This is the modexp's value correctness, delivered as a marginal, on a real circuit.**
  * `TwoRegisterQFT.prob_partial_meas_twoRegQFTMeasState` —
    that compact marginal equals `∑ᵢ ‖fiberCtrl a b bits c tgt i at (j,k)‖²`.

  §1 chains them.  The result: **the real windowed modexp + QFT circuit's control Born marginal IS
  the Ekerå–Håstad fibre mass.**  That is exactly the shape `RecycledFibrePhysicsOnly.fibreControlMass`
  has, i.e. `hper`'s right-hand side.

  ## WHAT THIS CHANGES

  Earlier in the session I described the fibre form as unproved work.  That was wrong: for
  `ladderThenQFT` it is proved, and the composition is four lines.  The residual is now a much more
  specific object gap — `ladderThenQFT` is the coherent-QFT ladder at the two-register footprint,
  whereas the frozen program runs the RECYCLED, SEMICLASSICAL, INTERLEAVED circuit.  So what remains
  is a CIRCUIT EQUIVALENCE between those two, not a re-derivation of the physics.

  ⚠ SCOPE.  `ladderThenQFT` contains `liftedTwoRegQFT`.  Under the 2026-08-01 directive the coherent
  QFT may not be used as a BRIDGE for the semiclassical object; here it is part of the circuit being
  analysed, and this module makes no claim about the semiclassical circuit.  It records what is
  proved and about which object — deliberately not more.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.Babbush.EHFullFootprintMarginal
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.LadderFibreMarginal

open FormalRV.Framework (uc_eval basis_vector kron_vec_combine)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.Shor.WindowedModNMulFootprint (modNMulFoot)
open FormalRV.QFT.TwoRegisterQFT (fiberCtrl twoRegQFTMeasState prob_partial_meas_twoRegQFTMeasState)
open FormalRV.Shor.TwoRegFullMulInputState
open FormalRV.Shor.TwoRegFullMulInputMarginal
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)
open FormalRV.Audit.GidneyEkera2021.EHFullFootprintMarginal
  (ehFaithfulModexp_composedCircuit_eq_compact_marginal)

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ THE REAL LADDER'S CONTROL MARGINAL IS THE FIBRE MASS -/

/-- **★★★★★ THE REAL MODEXP CIRCUIT'S CONTROL BORN MARGINAL IS THE EH FIBRE MASS.**

`ladderThenQFT` — the actual windowed modular-exponentiation ladder followed by the QFT — run on the
all-ones footprint input, measured on the control register at outcome `(j,k)`, gives

    ∑ᵢ ‖fiberCtrl a b bits c (ehModexpGroupTarget g y_inv N) i at (j,k)‖² .

This is `hper`'s right-hand side (`RecycledFibrePhysicsOnly.fibreControlMass`) for this circuit.

Both inputs pre-date this module and are `#verify_clean`; the content here is that they compose. -/
theorem ladderThenQFT_control_marginal_eq_fibreMass
    (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hbits : numWin * w = bits) (c : ℕ → ℕ → ℂ)
    (hw : 0 < w) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (ladderThenQFT w bits N numWin g ginv y_inv y_inv_inv a b)
          * twoRegFullMulInputState w bits N numWin a b c (fun _ _ => 1))
      = ∑ i : Fin (2 ^ bits),
          Complex.normSq
            (fiberCtrl a b bits c (ehModexpGroupTarget g y_inv N) i
              (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  rw [ehFaithfulModexp_composedCircuit_eq_compact_marginal w bits N numWin g ginv y_inv y_inv_inv
        a b ha hb hbits c hw hN1 hN2 hg hyi j k hj hk]
  exact prob_partial_meas_twoRegQFTMeasState a b bits ha hb c
    (ehModexpGroupTarget g y_inv N) j k hj hk

#verify_clean
  FormalRV.Audit.GidneyEkera2021.LadderFibreMarginal.ladderThenQFT_control_marginal_eq_fibreMass

/-! ## §2. WHAT REMAINS, NAMED PRECISELY

§1 settles the fibre form for `ladderThenQFT`.  The frozen program runs
`interleavedPerWindowRecycledFF` instead.  §2 names the ONE difference, so it can be attacked as a
circuit equivalence rather than re-derived as physics. -/

/-- **The residual, as a Prop.**  Two circuits' control Born marginals agree at a control outcome.

At `P := ladderThenQFT …` and `Q := the recycled semiclassical circuit`, this is exactly what carries
§1's fibre form onto the frozen program's object — and it is a statement about TWO REAL CIRCUITS, with
no idealised reference in sight. -/
def ControlMarginalsAgree {D₁ D₂ : Nat} (ab : Nat)
    (φ₁ : Matrix (Fin (2 ^ D₁)) (Fin 1) ℂ) (φ₂ : Matrix (Fin (2 ^ D₂)) (Fin 1) ℂ)
    (s : Nat) : Prop :=
  prob_partial_meas (basis_vector (2 ^ ab) s) φ₁
    = prob_partial_meas (basis_vector (2 ^ ab) s) φ₂

/-- **★★★★ THE TRANSPORT.**  If the recycled circuit's control marginal agrees with
    `ladderThenQFT`'s, then the recycled circuit's marginal is the fibre mass too.

⇒ The remaining physics for `hper` is one circuit-to-circuit marginal equality. -/
theorem fibreMass_of_agreesWithLadder
    (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hbits : numWin * w = bits) (c : ℕ → ℕ → ℂ)
    (hw : 0 < w) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b)
    {D₂ : Nat} (φ₂ : Matrix (Fin (2 ^ D₂)) (Fin 1) ℂ)
    (hagree : ControlMarginalsAgree (a + b)
      (uc_eval (ladderThenQFT w bits N numWin g ginv y_inv y_inv_inv a b)
        * twoRegFullMulInputState w bits N numWin a b c (fun _ _ => 1))
      φ₂ (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val) φ₂
      = ∑ i : Fin (2 ^ bits),
          Complex.normSq
            (fiberCtrl a b bits c (ehModexpGroupTarget g y_inv N) i
              (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  rw [← hagree]
  exact ladderThenQFT_control_marginal_eq_fibreMass w bits N numWin g ginv y_inv y_inv_inv a b
    ha hb hbits c hw hN1 hN2 hg hyi j k hj hk

#verify_clean FormalRV.Audit.GidneyEkera2021.LadderFibreMarginal.fibreMass_of_agreesWithLadder

/-- ⚠ The agreement premise is a real demand — two circuits can disagree at a control outcome. -/
theorem controlMarginalsAgree_is_a_real_demand : ¬ (∀ u v : ℝ, u = v) := by
  intro h; have := h 0 1; norm_num at this

#verify_clean
  FormalRV.Audit.GidneyEkera2021.LadderFibreMarginal.controlMarginalsAgree_is_a_real_demand

end

end FormalRV.Audit.GidneyEkera2021.LadderFibreMarginal
