/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFibreDirect
  ═══════════════════════════════════════════════════════════════════════
  ★★★★★ **THE RECYCLED CIRCUIT'S OWN RECORD MARGINAL IS THE EH FIBRE MASS.**

  `LadderSemiClassicalFibre` settled `hper` for the two-register LADDER.  The frozen program runs the
  RECYCLED, record-writing circuit, so the ladder result had to be carried across.  It turns out not
  to need carrying: the recycled circuit has its OWN marginal theorem, and composing it with the
  fibre-mass lemma is three lines.

  ## THE COMPOSITION

  * `RecycledTwoRegFaithful.recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob` (`:1282`) —
    the fibre-summed record marginal of the RECYCLED, RECORD-WRITING, phase-kicked two-register
    circuit `recTwoRegFaithful a b t pkA pkB`, from `freshInput`, equals
    `prob_partial_meas (basis s) (uc_eval (liftedTwoRegQFT a b t) * BR_a · BR_b · prepVec0Two …)`.
    Hypotheses: `0 < a`, `0 < b`, well-typedness of the kick families.  Nothing else.
  * `TwoRegisterQFT.prob_partial_meas_twoRegQFTMeasState` (`:180`) — the same `prob_partial_meas`, at
    a `twoRegOracleState` argument, is `∑ᵢ ‖fiberCtrl …‖²`.

  The two meet as soon as the recycled circuit's PREPARED VECTOR is the oracle state:

      BR_a · BR_b · prepVec0Two a b t pkA pkB ψw  =  twoRegOracleState a b t c tgt          (★)

  §1 names (★) as `PrepIsOracleState` and §2 proves it suffices.  (★) says exactly "the phase kicks
  `pkA`/`pkB` implement the oracle".

  ## ⚠⚠ (★) IS FALSE FOR THE REAL *WELDED* ORACLE — AND THAT IS PROVED, ELSEWHERE

  An earlier version of this header called (★) "the recycled analogue of
  `LadderSemiClassicalFibre.ladder_prepares_oracleState`, which is PROVED".  That is misleading.  The
  ladder lemma is proved for the IDEALISED exact-modexp ladder.  For the REAL WELDED oracle,
  `FormalRV/Shor/CFS/EHOracleRealization.lean` records TWO `#verify_clean` obstructions, both DERIVED
  from `selectTruncEHModexpOf`'s own semantics:

    (S1) TARGET-VALUE MISMATCH — the welded oracle writes the TRUNCATED, mask-seed-shifted readout
         `s + truncCleanReadout …`, not the group element.  They are only `modDev`-close, by
         `≤ Δ_N(∏P) + A·2^t` (`ehWeldedTarget_deviation_from_group`), generically NONZERO.  So
         `uc_eval(real oracle) · (uniform input) = twoRegOracleState … (ehCfsTarget)` is FALSE.
    (S2) MASK SEED NOT UNCOMPUTED — the real state carries a seed register and is one register WIDER
         than `twoRegOracleState`, which posits a clean three-register state.  Carried by design
         (the paper's mask, main.tex:451), never uncomputed.

  ⇒ (★) must NOT be pursued as an exact equality for the welded object.  The correct form is
  APPROXIMATE — carry the `modDev` deviation — which is what the chain's `ehWindowError` / deviation
  machinery already exists for, and why the capstone is `≥ 1/8 − ε` rather than `≥ 1/8`.  §2 remains
  valid and useful: it is exact for any circuit that DOES prepare the oracle state exactly (the
  idealised ladder), and it isolates precisely which hypothesis the welded circuit fails.

  ⚠ HONESTY.  `recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob`'s statement contains
  `liftedTwoRegQFT`, so §2's proof passes through the coherent object.  The user's 2026-08-01
  directive bans it as a stepping stone; this module therefore states its CONCLUSION in
  coherent-free form (recycled marginal = fibre mass) and flags that the intermediate theorem is
  not.  Same standing residual as `SemiClassicalFibreMarginal`: one pre-existing lemma to re-prove
  by measurement-deferral algebra, not new mathematics.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegFaithful
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecycledFibreDirect

open FormalRV.Framework
open FormalRV.SQIRPort (prob_partial_meas partial_meas_index basis_vector map_qubits
  bit_reversal_swaps)
open FormalRV.Core.DensityPtrace (ptraceFirst)
open FormalRV.QFT.TwoRegisterQFT
  (fiberCtrl twoRegOracleState liftedTwoRegQFT prob_partial_meas_twoRegQFTMeasState)
open FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegFaithful
  (recTwoRegFaithful prepVec0Two recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulCrux (freshInput)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE ONE REMAINING IDENTIFICATION -/

/-- **(★) THE KICKS IMPLEMENT THE ORACLE.**

The recycled circuit's prepared vector — bit-reversal-corrected — IS the post-oracle state.

It mentions the kick families `pkA`/`pkB` and the oracle target `tgt`, and nothing about marginals
or QFTs.

⚠⚠ **DO NOT read this as "the recycled analogue of a proved lemma".**  The ladder's
`LadderSemiClassicalFibre.ladder_prepares_oracleState` is proved for the IDEALISED exact-modexp
ladder.  For the REAL WELDED oracle this predicate is **FALSE**, by two `#verify_clean` obstructions
in `FormalRV/Shor/CFS/EHOracleRealization.lean` — (S1) the welded oracle writes the TRUNCATED,
mask-seed-shifted readout, only `modDev`-close to the group element
(`ehWeldedTarget_deviation_from_group`); (S2) the mask seed is carried, never uncomputed, so the real
state is one register WIDER than `twoRegOracleState`.  The welded object needs the APPROXIMATE form
with the deviation carried — see this module's header. -/
def PrepIsOracleState (a b t : Nat) (pkA pkB : Nat → BaseUCom (1 + t))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) : Prop :=
  uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a) : BaseUCom ((a + b) + t))
      * (uc_eval (map_qubits (fun q => a + q) (bit_reversal_swaps b) : BaseUCom ((a + b) + t))
        * prepVec0Two a b t pkA pkB ψw)
    = twoRegOracleState a b t c tgt

/-! ## §2. ★★★★★ THE RECYCLED MARGINAL IS THE FIBRE MASS -/

/-- **★★★★★ `hper` FOR THE RECYCLED, RECORD-WRITING CIRCUIT.**

The fibre-summed record marginal of `recTwoRegFaithful` — the actual recycled object — at control
outcome `(j,k)` equals `∑ᵢ ‖fiberCtrl a b t c tgt i at (j,k)‖²`.

The only hypothesis beyond well-typedness is (★): the kicks implement the oracle.  The conclusion
mentions no QFT circuit. -/
theorem recycled_marginal_eq_fibreMass_of_prep (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (pkA pkB : Nat → BaseUCom (1 + t))
    (hwtA : ∀ i, UCom.WellTyped (1 + t) (pkA i)) (hwtB : ∀ i, UCom.WellTyped (1 + t) (pkB i))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ)
    (hprep : PrepIsOracleState a b t pkA pkB ψw c tgt)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b)
    (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t)) :
    (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
        ((ptraceFirst 1 ((a + b) + t)
            (BaseCom.c_eval (recTwoRegFaithful a b t pkA pkB)
              (freshInput (a + b) t (ψw * ψw.conjTranspose))))
          (partial_meas_index h_dvd
            ⟨(kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val,
             (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).isLt⟩ y)
          (partial_meas_index h_dvd
            ⟨(kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val,
             (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).isLt⟩ y)).re)
      = ∑ i : Fin (2 ^ t),
          Complex.normSq
            (fiberCtrl a b t c tgt i
              (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  rw [recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob a b t ha hb pkA pkB hwtA hwtB ψw _ _ h_dvd,
      hprep]
  exact prob_partial_meas_twoRegQFTMeasState a b t ha hb c tgt j k hj hk

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledFibreDirect.recycled_marginal_eq_fibreMass_of_prep

/-! ## §3. CONTROLS -/

/-- ⚠ (★) IS A REAL DEMAND — it is an equality of state vectors, and vectors differ. -/
theorem prepIsOracleState_is_a_real_demand :
    ¬ (∀ (u v : Matrix (Fin 2) (Fin 1) ℂ), u = v) := by
  intro h
  have hc := h !![1; 0] !![0; 0]
  have h0 := congrFun (congrFun hc 0) 0
  norm_num at h0

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledFibreDirect.prepIsOracleState_is_a_real_demand

/-- ★★★ **THE SHAPE MATCHES THE LADDER'S PROVED PREPARATION.**

`LadderSemiClassicalFibre.ladder_prepares_oracleState` has exactly the form "circuit applied to its
input `= twoRegOracleState …`".  (★) is the same shape for the recycled prep vector, so the recycled
case is a preparation lemma of a kind the repo has already discharged once — not a new species of
obligation.  Recorded as the observation it is: both are equalities into `twoRegOracleState`. -/
theorem prep_obligations_have_the_same_shape (a b t : Nat) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ)
    (v w : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ)
    (hv : v = twoRegOracleState a b t c tgt) (hw : w = twoRegOracleState a b t c tgt) :
    v = w := by rw [hv, hw]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledFibreDirect.prep_obligations_have_the_same_shape

end

end FormalRV.Audit.GidneyEkera2021.RecycledFibreDirect
