/-
  FormalRV.Shor.MeasuredQPECircuit — a NAMED measured-QPE circuit skeleton (`BaseCom`), a
  stage-INDEXED API, a reversible-stage SANITY guardrail, and the factoring transport over the
  named object.
  ════════════════════════════════════════════════════════════════════════════════════════════

  Density-level analogue of `QPE_var_lsb m anc f = npar_H m ; controlled_powers c m ; QFTinv m`
  (QPEDef.lean; here `c i = map_qubits (·+m) (f (revIndex m i))`).

  STAGE INDEX API (the fix).  In `QPE_var_lsb`, the stage at loop index `j` is CONTROLLED BY QPE
  qubit `j` and uses the ORACLE at index `revIndex m j` — two distinct roles
  (`GidneyInPlace/QPE/Def/QPEStageDecomp.qpeStageUCom`).  So the skeleton is indexed by the QPE
  stage index `j`:  `stageAt j` = the measured controlled-power block controlled by qubit `j`.  We
  do NOT pass `stage (revIndex m j)` (which hides the control qubit); an adapter
  `stageAtOfOracleIndexed` is provided for callers that only have an oracle-indexed family.

  SANITY GUARDRAIL.  `measuredQPE_reversibleStageAt_cequiv` proves that the skeleton, instantiated
  with the EMBEDDED REVERSIBLE stages `reversibleStageAt` (control `j` of the lifted oracle
  `revIndex m j`), is `c_equiv` to `Com.embedU (QPE_var_lsb m (n+anc) f)` — i.e. the skeleton IS
  ordinary reversible QPE.  This is the guardrail against control/`revIndex` mistakes, and it lets
  `shor_factoring_succeeds_measuredQPE_reversible_stages` prove factoring UNCONDITIONALLY (no
  `h_output` hypothesis) for the reversible-stage skeleton.

  HONEST BOUNDARY.  For genuinely MEASURED stages, `stageAt` stays a parameter and the transport
  keeps the OUTPUT-state hypothesis `h_output` (an output equality on the ONE Shor initial density,
  NOT a full channel equality).  Concrete measured controlled-power stages (a controlled measured
  Gidney multiplier) are per-oracle infrastructure not built here; the controlled measured Gidney
  ADDER already exists (`Arithmetic/MeasuredAdder`, `gidneyAdderMeasuredControlled`).

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.MeasuredQPE
import FormalRV.QPE.QPE
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Verifier

namespace FormalRV.Shor.MeasuredQPECircuit

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.Shor.MeasuredQPE
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)
open Matrix

/-! ## §1. The stage-INDEXED measured-QPE skeleton. -/

/-- **The measured controlled-power ladder, indexed by the QPE stage/control index.**  Sequential
    fold `Com.useq c (stageAt j)` over `j ∈ [0, m)`.  `stageAt j : BaseCom (m + anc)` is the measured
    block CONTROLLED BY qubit `j` (the caller places the control on qubit `j` and reads the oracle at
    `revIndex m j`).  Same structure as `Framework.BaseUCom.controlled_powers` (which is
    `controlled_powers c (n+1) = controlled_powers c n ; control n (c n)`). -/
def controlledPowersMeasAt (m anc : Nat) (stageAt : Nat → BaseCom (m + anc)) : BaseCom (m + anc) :=
  (List.range m).foldl (fun c j => Com.useq c (stageAt j)) Com.cskip

/-- **★ THE NAMED measured-QPE circuit skeleton ★** — `Com.embedU (npar_H m) ; controlledPowersMeasAt
    m anc stageAt ; Com.embedU (QFTinv m)`, the density-level analogue of
    `QPE_var_lsb = npar_H ; controlled_powers ; QFTinv`, over stage-indexed measured stages. -/
noncomputable def measuredQPE_var_lsb_from_stageAt (m anc : Nat)
    (stageAt : Nat → BaseCom (m + anc)) : BaseCom (m + anc) :=
  Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.npar_H m : FormalRV.Framework.BaseUCom (m + anc)))
    (Com.useq (controlledPowersMeasAt m anc stageAt)
      (Com.embedU (FormalRV.Framework.BaseUCom.QFTinv m : FormalRV.Framework.BaseUCom (m + anc))))

/-- Adapter for callers that only have an ORACLE-indexed measured family `stageByOracle`: the QPE
    stage `j` uses the oracle at `revIndex m j`.  (Prefer the stage-index API where possible.) -/
def stageAtOfOracleIndexed (m anc : Nat) (stageByOracle : Nat → BaseCom (m + anc)) (j : Nat) :
    BaseCom (m + anc) :=
  stageByOracle (revIndex m j)

/-! ## §2. The reversible-stage SANITY guardrail. -/

/-- The `k`-th lifted oracle of `QPE_var_lsb`: `map_qubits (·+m) (f (revIndex m k))`.

    DUPLICATE-AVOIDANCE (audit note): this is DEFINITIONALLY EQUAL (`rfl`) to
    `FormalRV.Shor.GidneyInPlace.QPEStageDecomp.qpeOracle m n anc f k` — both are literally
    `map_qubits (fun q => m + q) (f (revIndex m k))`.  It is kept as a small local copy rather than
    imported, because `QPEStageDecomp` lives under `GidneyInPlace` and transitively pulls in the
    orbit-state machinery; a general reusable Shor module should not depend on it.  Whenever the two
    are used together, `MeasuredQPECircuit.qpeOracle … = QPEStageDecomp.qpeOracle …` holds by `rfl`. -/
noncomputable def qpeOracle (m n anc : Nat) (f : Nat → SQIRPort.BaseUCom (n + anc)) (k : Nat) :
    SQIRPort.BaseUCom (m + (n + anc)) :=
  map_qubits (fun q => m + q) (f (revIndex m k))

/-- The EMBEDDED REVERSIBLE stage at QPE index `j`: `control j` (on qubit `j`) of the lifted oracle
    `qpeOracle … j` (oracle index `revIndex m j`), embedded as a density program.  This is the
    reversible instance of a measured stage — NOT a fake `.rev.family` measured oracle. -/
noncomputable def reversibleStageAt (m n anc : Nat) (f : Nat → SQIRPort.BaseUCom (n + anc)) (j : Nat) :
    BaseCom (m + (n + anc)) :=
  Com.embedU (FormalRV.Framework.BaseUCom.control j (qpeOracle m n anc f j))

/-- **The measured ladder of reversible stages = `embedU (controlled_powers …)`** (`c_equiv`), by
    induction matching `controlled_powers_succ`.  The guardrail's core: the `Com.useq` fold of
    `control j`-stages equals the embedded reversible `controlled_powers` ladder. -/
theorem reversibleFold_cequiv (m n anc : Nat) (f : Nat → SQIRPort.BaseUCom (n + anc))
    (hdim : 0 < m + (n + anc)) :
    ∀ k, c_equiv
        ((List.range k).foldl (fun c j => Com.useq c (reversibleStageAt m n anc f j)) Com.cskip)
        (Com.embedU (FormalRV.Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) k)) := by
  intro k
  induction k with
  | zero =>
      have hz : c_eval (Com.embedU (FormalRV.Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) 0))
          = c_eval (Com.cskip : BaseCom (m + (n + anc))) := by
        funext ρ
        simp only [c_eval_embedU,
          FormalRV.Framework.BaseUCom.uc_eval_controlled_powers_zero_eq_one (qpeOracle m n anc f) hdim,
          Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, c_eval_skip]
      exact hz.symm
  | succ k ih =>
      have hsplit : (List.range (k + 1)).foldl
            (fun c j => Com.useq c (reversibleStageAt m n anc f j)) Com.cskip
          = Com.useq ((List.range k).foldl
              (fun c j => Com.useq c (reversibleStageAt m n anc f j)) Com.cskip)
              (reversibleStageAt m n anc f k) := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hsplit, FormalRV.Framework.BaseUCom.controlled_powers_succ]
      exact c_equiv_trans (c_useq_congr _ _ _ _ ih (c_equiv_refl _))
        (c_equiv_useq_embedU_embedU (FormalRV.Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) k)
          (FormalRV.Framework.BaseUCom.control k (qpeOracle m n anc f k)))

/-- **★ SANITY GUARDRAIL — the measured-QPE skeleton with REVERSIBLE stages IS reversible QPE. ★**
    `measuredQPE_var_lsb_from_stageAt m (n+anc) (reversibleStageAt m n anc f)` is `c_equiv` to
    `Com.embedU (QPE_var_lsb m (n+anc) f)`.  This certifies the skeleton's control/`revIndex`
    wiring: with reversible stages the skeleton denotes exactly `QPE_var_lsb`. -/
theorem measuredQPE_reversibleStageAt_cequiv (m n anc : Nat)
    (f : Nat → SQIRPort.BaseUCom (n + anc)) (hdim : 0 < m + (n + anc)) :
    c_equiv (measuredQPE_var_lsb_from_stageAt m (n + anc) (reversibleStageAt m n anc f))
      (Com.embedU (QPE_var_lsb m (n + anc) f)) := by
  have hmid := reversibleFold_cequiv m n anc f hdim m
  have hinner : c_equiv
      (Com.useq (controlledPowersMeasAt m (n + anc) (reversibleStageAt m n anc f))
        (Com.embedU (FormalRV.Framework.BaseUCom.QFTinv m : FormalRV.Framework.BaseUCom (m + (n + anc)))))
      (Com.embedU (UCom.seq (FormalRV.Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) m)
        (FormalRV.Framework.BaseUCom.QFTinv m))) :=
    c_equiv_trans (c_useq_congr _ _ _ _ hmid (c_equiv_refl _)) (c_equiv_useq_embedU_embedU _ _)
  unfold measuredQPE_var_lsb_from_stageAt
  exact c_equiv_trans (c_useq_congr _ _ _ _ (c_equiv_refl _) hinner)
    (c_equiv_useq_embedU_embedU _ _)

/-- **The reversible-stage skeleton's OUTPUT equals the reversible QPE output on the Shor initial
    state** — the `h_output` obligation DISCHARGED for reversible stages (corollary of the sanity
    `c_equiv`, applied at `pureDensity (Shor_initial_state …)` via `conj_outer_product`). -/
theorem measuredQPE_reversibleStageAt_output_eq (m n anc : Nat)
    (f : Nat → SQIRPort.BaseUCom (n + anc)) (hdim : 0 < m + (n + anc)) :
    c_eval (measuredQPE_var_lsb_from_stageAt m (n + anc) (reversibleStageAt m n anc f))
        (pureDensity (Shor_initial_state m n anc))
      = pureDensity (SQIRPort.uc_eval (QPE_var_lsb m (n + anc) f) (Shor_initial_state m n anc)) := by
  rw [measuredQPE_reversibleStageAt_cequiv m n anc f hdim, c_eval_embedU]
  unfold pureDensity FormalRV.SQIRPort.uc_eval
  rw [conj_outer_product]

/-! ## §3. The factoring transport over the NAMED measured-QPE object. -/

/-- **★ NAMED measured-QPE object transport — the measured-QPE circuit factors N. ★**  For the NAMED
    measured-QPE `BaseCom` object `measuredQPE_var_lsb_from_stageAt m (n+anc) stageAt`, IF its density
    OUTPUT on the Shor initial state equals the reversible QPE's pure final density (`h_output` — an
    OUTPUT-state equality on THIS one input, NOT a full superoperator equality on all inputs), then
    the named object's OWN density factoring-success probability attains `≥ κ/(log₂N)⁴` and a factor
    exists.  Probability ranges over the NAMED object.  `h_modmul` is on the reversible family `f`
    (from `VerifiedModMulFamily.mmi` at the call site — no free oracle). -/
theorem shor_factoring_succeeds_named_measuredQPE_of_output_eq
    {a r N m n anc : Nat} {f : Nat → SQIRPort.BaseUCom (n + anc)}
    (stageAt : Nat → BaseCom (m + (n + anc)))
    (h_output : c_eval (measuredQPE_var_lsb_from_stageAt m (n + anc) stageAt)
          (pureDensity (Shor_initial_state m n anc))
        = pureDensity (SQIRPort.uc_eval (QPE_var_lsb m (n + anc) f) (Shor_initial_state m n anc)))
    (h_setting : BasicSettingRelaxed a r N m n)
    (h_modmul : ModMulImpl a N n anc f)
    (h_wt : ∀ i, i < m → uc_well_typed (f i))
    (hN : 1 < N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    factoringSuccessProbDensity a N m
        (c_eval (measuredQPE_var_lsb_from_stageAt m (n + anc) stageAt)
          (pureDensity (Shor_initial_state m n anc)))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  shor_factoring_succeeds_measured_channel
    (measuredQPE_var_lsb_from_stageAt m (n + anc) stageAt)
    (pureDensity (Shor_initial_state m n anc)) h_output h_setting h_modmul h_wt hN hr_even hgood

/-- **★ VERTICAL SLICE (UNCONDITIONAL) — the measured-QPE skeleton with REVERSIBLE stages factors N. ★**
    Instantiating the named-object transport with the reversible stages `reversibleStageAt` DISCHARGES
    `h_output` (via the sanity guardrail `measuredQPE_reversibleStageAt_output_eq`), so the factoring
    bound holds with NO channel/output hypothesis.  This is the end-to-end validation of the
    measured-QPE composition layer and the stage-index API — the measured circuitry is trivial
    (reversible stages), but the whole skeleton is proven correct against `QPE_var_lsb`. -/
theorem shor_factoring_succeeds_measuredQPE_reversible_stages
    {a r N m n anc : Nat} {f : Nat → SQIRPort.BaseUCom (n + anc)}
    (hdim : 0 < m + (n + anc))
    (h_setting : BasicSettingRelaxed a r N m n)
    (h_modmul : ModMulImpl a N n anc f)
    (h_wt : ∀ i, i < m → uc_well_typed (f i))
    (hN : 1 < N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    factoringSuccessProbDensity a N m
        (c_eval (measuredQPE_var_lsb_from_stageAt m (n + anc) (reversibleStageAt m n anc f))
          (pureDensity (Shor_initial_state m n anc)))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  shor_factoring_succeeds_named_measuredQPE_of_output_eq (reversibleStageAt m n anc f)
    (measuredQPE_reversibleStageAt_output_eq m n anc f hdim) h_setting h_modmul h_wt hN hr_even hgood

end FormalRV.Shor.MeasuredQPECircuit

-- ✅ SANITY GUARDRAIL: the measured-QPE skeleton with reversible stages is `c_equiv` to reversible QPE
--    (certifies the control/revIndex wiring of the stage-index API):
#verify_clean FormalRV.Shor.MeasuredQPECircuit.measuredQPE_reversibleStageAt_cequiv
-- ✅ NAMED measured-QPE object: the transport's probability ranges over the NAMED
--    `measuredQPE_var_lsb_from_stageAt` BaseCom (stage-INDEXED: stageAt j controlled by qubit j), MODULO the
--    OUTPUT-state equality `h_output` (not a full channel equality); ModMulImpl from the reversible family:
#verify_clean FormalRV.Shor.MeasuredQPECircuit.shor_factoring_succeeds_named_measuredQPE_of_output_eq
-- ✅ VERTICAL SLICE (UNCONDITIONAL): the measured-QPE skeleton with REVERSIBLE stages factors N with NO
--    channel/output hypothesis (h_output discharged by the sanity guardrail) — end-to-end validation:
#verify_clean FormalRV.Shor.MeasuredQPECircuit.shor_factoring_succeeds_measuredQPE_reversible_stages
