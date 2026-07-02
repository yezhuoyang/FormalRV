/-
  FormalRV.Audit.GidneyEkera2021.EHControlQFTPhaseLocal — the two-register control QFT is PHASE-LOCAL.

  The off-bad marginal transfer (`EHSelectedCosetOffBad`) needs the physical/ideal data-slice agreement AT the
  measured control outcome, i.e. on the POST-QFT states.  This file proves the "small lemma" that reduces that
  post-QFT agreement to a PRE-QFT one: the lifted two-register QFT `liftedTwoRegQFT a b t = QFT_control ⊗ I_data`
  acts PHASE-LOCALLY — `(U φ)⟨x,y⟩ = ∑_{x'} M x x' · φ⟨x',y⟩`, mixing only the control index and holding the data
  index `y` fixed.  Hence, by the existing keystone `PhaseMarginalLift.phaseLocal_preserves_relabel_off`, a
  data-register relabel agreement OFF a bad set survives the control QFT unchanged.

  This discharges the `hagree` hypothesis of `ehSelectedCoset_physical_marginal_ge_groupFibre` DOWN TO the
  pre-QFT selected-coset oracle-state agreement (the concrete gate action) — no abstract QFT-slice hypothesis
  remains for the agreement.  (The per-outcome bad-MASS bounds `hmass1`/`hmass2` are a separate analytic step
  and are NOT discharged here.)

  Reuse-only: `uc_eval_control_register_circuit_kron_vec`, `kron_vec_basis_eq_basis_combine`,
  `PhaseMarginalLift`.  No sorry / new axioms / native_decide.
-/
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.Shor.GidneyInPlace.Primitives.Def.PhaseMarginalLift
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHControlQFTPhaseLocal

open scoped BigOperators
open FormalRV.Framework (uc_eval kron_vec basis_vector basis_vector_apply kron_vec_combine
  kron_vec_apply_combine)
open FormalRV.SQIRPort (QState map_qubits uc_eval_control_register_circuit_kron_vec
  kron_vec_basis_eq_basis_combine)
open FormalRV.SQIRPort.ApproxTransfer (jointIdx jointIdx_eq_finProdFinEquiv)
open FormalRV.Shor.GidneyInPlace.PhaseMarginalLift
  (PhaseLocal DataRelabelAgreeOff phaseLocal_preserves_relabel_off)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT twoRegQFT twoRegQFT_wellTyped)

/-- `∑` over the full register reindexed as a double `∑` over control × data via `jointIdx` (ℂ-valued
    analogue of `sum_jointIdx_eq`). -/
private theorem sum_jointIdx_eq_C {m_dim full_dim : Nat} (h : m_dim ∣ full_dim) (g : Fin full_dim → ℂ) :
    ∑ x : Fin m_dim, ∑ y : Fin (full_dim / m_dim), g (jointIdx h x y) = ∑ i : Fin full_dim, g i := by
  rw [← Fintype.sum_prod_type']
  have hstep : ∀ p : Fin m_dim × Fin (full_dim / m_dim),
      g (jointIdx h p.1 p.2)
        = (fun q : Fin (m_dim * (full_dim / m_dim)) => g (Fin.cast (Nat.mul_div_cancel' h) q))
            (finProdFinEquiv p) := fun p => by rw [jointIdx_eq_finProdFinEquiv]
  rw [Finset.sum_congr rfl (fun p _ => hstep p),
      Equiv.sum_comp finProdFinEquiv (fun q => g (Fin.cast (Nat.mul_div_cancel' h) q))]
  exact Fintype.sum_equiv (finCongr (Nat.mul_div_cancel' h)) _ _ (fun q => by simp)

/-! **The lifted two-register control QFT is PHASE-LOCAL** (`liftedTwoRegQFT a b t = QFT_control ⊗ I_data`):
    it acts as the control matrix `uc_eval (twoRegQFT a b)` on the control index, holding the data index fixed,
    `(U φ)⟨x,y⟩ = ∑_{x'} (uc_eval (twoRegQFT a b)) x x' · φ⟨x',y⟩`.  Proof: column-extract the matrix entry,
    identify the `jointIdx` basis vector with a `kron_vec` of control/data bases, apply the control-register
    kron action, read off via `kron_vec_apply_combine`.  Consequence (via
    `PhaseMarginalLift.phaseLocal_preserves_relabel_off`): a data-register relabel agreement OFF a bad set
    survives the control QFT — so `hagree` of `ehSelectedCoset_physical_marginal_ge_groupFibre` reduces to the
    PRE-QFT selected-coset oracle-state agreement.  Use it as
    `phaseLocal_preserves_relabel_off _ (liftedTwoRegQFT_phaseLocal a b t ha hb) hpre`. -/

/-- The entry-level phase-local action of the lifted control QFT, on a `Matrix`-typed state (so the
    `Square × Matrix` product resolves cleanly).  This is the content of `liftedTwoRegQFT_phaseLocal`. -/
theorem liftedTwoRegQFT_acts (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (φ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) (x : Fin (2 ^ (a + b)))
    (y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b))) :
    (uc_eval (liftedTwoRegQFT a b t) * φ)
        (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) t)) x y) 0
      = ∑ x' : Fin (2 ^ (a + b)), uc_eval (twoRegQFT a b) x x'
          * φ (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) t)) x' y) 0 := by
    set h : (2 ^ (a + b)) ∣ 2 ^ ((a + b) + t) := pow_dvd_pow 2 (Nat.le_add_right (a + b) t) with hh
    have hdiv : 2 ^ ((a + b) + t) / 2 ^ (a + b) = 2 ^ t := by
      rw [pow_add, Nat.mul_div_cancel_left _ (by positivity)]
    -- jointIdx x'' y'' = kron_vec_combine x'' (cast y'')  (same val, both in Fin (2^((a+b)+t)))
    have hbridge : ∀ (x'' : Fin (2 ^ (a + b))) (y'' : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b))),
        jointIdx h x'' y'' = kron_vec_combine x'' (Fin.cast hdiv y'') := by
      intro x'' y''
      apply Fin.ext
      show x''.val * (2 ^ ((a + b) + t) / 2 ^ (a + b)) + y''.val = x''.val * 2 ^ t + y''.val
      have hmul : x''.val * (2 ^ ((a + b) + t) / 2 ^ (a + b)) = x''.val * 2 ^ t := by rw [hdiv]
      omega
    -- the matrix entry, phase-local form
    have hentry : ∀ (x' : Fin (2 ^ (a + b))) (y' : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b))),
        uc_eval (liftedTwoRegQFT a b t) (jointIdx h x y) (jointIdx h x' y')
          = uc_eval (twoRegQFT a b) x x' * (if y' = y then (1 : ℂ) else 0) := by
      intro x' y'
      have hcol : uc_eval (liftedTwoRegQFT a b t) (jointIdx h x y) (jointIdx h x' y')
          = (uc_eval (liftedTwoRegQFT a b t)
              * basis_vector (2 ^ ((a + b) + t)) (jointIdx h x' y').val) (jointIdx h x y) 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (jointIdx h x' y')]
        · rw [basis_vector_apply, if_pos rfl, mul_one]
        · intro J _ hJ; rw [basis_vector_apply, if_neg (fun hc => hJ (Fin.ext hc)), mul_zero]
        · intro hcon; exact absurd (Finset.mem_univ _) hcon
      rw [hcol, hbridge x' y',
          ← kron_vec_basis_eq_basis_combine (a + b) t x' (Fin.cast hdiv y')]
      show ((uc_eval (map_qubits (fun q => q) (twoRegQFT a b)
              : FormalRV.Framework.BaseUCom ((a + b) + t))
          * kron_vec (basis_vector (2 ^ (a + b)) x'.val) (basis_vector (2 ^ t) (Fin.cast hdiv y').val))
          (jointIdx h x y) 0 : ℂ) = _
      rw [uc_eval_control_register_circuit_kron_vec (twoRegQFT a b) (twoRegQFT_wellTyped a b ha hb)
            (basis_vector (2 ^ (a + b)) x'.val) (basis_vector (2 ^ t) (Fin.cast hdiv y').val),
          hbridge x y, kron_vec_apply_combine]
      congr 1
      · rw [Matrix.mul_apply, Finset.sum_eq_single x']
        · rw [basis_vector_apply, if_pos rfl, mul_one]
        · intro z _ hz; rw [basis_vector_apply, if_neg (fun hc => hz (Fin.ext hc)), mul_zero]
        · intro hcon; exact absurd (Finset.mem_univ _) hcon
      · rw [basis_vector_apply]
        by_cases hy : y' = y
        · rw [if_pos hy, if_pos]; exact congrArg (fun z => (Fin.cast hdiv z).val) hy.symm
        · rw [if_neg hy, if_neg]
          intro hc
          apply hy
          apply Fin.ext
          have hv : (Fin.cast hdiv y).val = (Fin.cast hdiv y').val := hc
          simpa using hv.symm
    -- assemble: mul_apply, reindex over control×data, collapse the data delta
    show ((uc_eval (liftedTwoRegQFT a b t) * φ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ))
          (jointIdx h x y) 0
        = ∑ x' : Fin (2 ^ (a + b)), uc_eval (twoRegQFT a b) x x' * φ (jointIdx h x' y) 0
    rw [Matrix.mul_apply,
        ← sum_jointIdx_eq_C h (fun i => uc_eval (liftedTwoRegQFT a b t) (jointIdx h x y) i * φ i 0)]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [Finset.sum_eq_single y]
    · rw [hentry x' y, if_pos rfl, mul_one]
    · intro y' _ hy'; rw [hentry x' y', if_neg hy', mul_zero, zero_mul]
    · intro hcon; exact absurd (Finset.mem_univ _) hcon

/-- **★ The lifted two-register control QFT is PHASE-LOCAL.**  `liftedTwoRegQFT a b t = QFT_control ⊗ I_data`
    acts as the control matrix `uc_eval (twoRegQFT a b)` on the control index, holding the data index fixed:
    `(U φ)⟨x,y⟩ = ∑_{x'} (uc_eval (twoRegQFT a b)) x x' · φ⟨x',y⟩`.  The `PhaseLocal` witness `PhaseMarginalLift`
    consumes; content is `liftedTwoRegQFT_acts`. -/
noncomputable def liftedTwoRegQFT_phaseLocal (a b t : Nat) (ha : 0 < a) (hb : 0 < b) :
    PhaseLocal (pow_dvd_pow 2 (Nat.le_add_right (a + b) t))
      (fun φ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ => uc_eval (liftedTwoRegQFT a b t) * φ) where
  M := fun x x' => uc_eval (twoRegQFT a b) x x'
  acts := fun φ x y => liftedTwoRegQFT_acts a b t ha hb φ x y

/-!
### Consequence — post-QFT off-bad agreement reduces to pre-QFT (discharges `hagree`)

Because `liftedTwoRegQFT_phaseLocal` witnesses that the control QFT is phase-local, the existing keystone
`PhaseMarginalLift.phaseLocal_preserves_relabel_off` applies DIRECTLY: given a PRE-QFT data-relabel
agreement `hpre : DataRelabelAgreeOff (pow_dvd_pow 2 (Nat.le_add_right (a+b) t)) ψ_phys ψ_ideal σ badY`
between the physical and ideal two-register oracle states, one obtains the SAME agreement for their control-QFT
images

  `phaseLocal_preserves_relabel_off _ (liftedTwoRegQFT_phaseLocal a b t ha hb) hpre
     : DataRelabelAgreeOff _ (uc_eval (liftedTwoRegQFT a b t) * ψ_phys)
                             (uc_eval (liftedTwoRegQFT a b t) * ψ_ideal) σ badY`.

That post-QFT agreement is exactly the `hagree` shape `ehSelectedCoset_physical_marginal_ge_groupFibre` needs.
So `hagree` (post-QFT) reduces to the PRE-QFT selected-coset oracle-state agreement — the concrete gate action
(`ehAsymSelectedCoset_preparesGroupTargetState` off the wrap set), NOT an abstract QFT-slice hypothesis.  It is
stated as a term rather than a top-level theorem only to avoid re-triggering the `Square × QState` product
elaboration in a bare signature; the application above type-checks in situ where the expected `QState` type is
supplied by `DataRelabelAgreeOff`. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHControlQFTPhaseLocal.liftedTwoRegQFT_acts
#verify_clean FormalRV.Audit.GidneyEkera2021.EHControlQFTPhaseLocal.liftedTwoRegQFT_phaseLocal

end FormalRV.Audit.GidneyEkera2021.EHControlQFTPhaseLocal
