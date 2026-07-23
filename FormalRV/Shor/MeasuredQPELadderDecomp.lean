/-
  FormalRV.Shor.MeasuredQPELadderDecomp — reduce the measured controlled-power LADDER equality to
  PER-STAGE, PREFIX-STATE obligations.
  ════════════════════════════════════════════════════════════════════════════════════════════

  `MeasuredQPEOutputDecomp` reduced the whole measured-QPE `h_output` to a single monolithic ladder
  equality on the post-Hadamard density.  That ladder equality is still one big black box.  Here we
  decompose it stage-by-stage:  the measured controlled-power ladder equals the reversible ladder
  `controlled_powers (qpeOracle …)` on the post-Hadamard density as soon as EACH concrete measured
  stage `stageAt j` agrees with the corresponding reversible stage `reversibleStageAt m n anc f j` on
  the reversible PREFIX density (the state after the first `j` reversible stages).

    `controlledPowersMeas_eq_of_stage_prefix` — the fold induction: per-stage prefix-state equality
      (`∀ j < m, …`) ⟹ whole measured ladder = reversible ladder on `ρH`.

  This turns "one big remaining wall" into a LOCAL per-stage coherence obligation, the right shape for
  attacking the coherent measured-Gidney-stage theorem one stage at a time.  It is a real density
  (`BaseCom`) theorem (fold induction over `List.range`, matching `controlled_powers_succ` and the
  guardrail `reversibleStageAt`), NOT a placeholder.  The hypothesis is PER-STAGE and PREFIX-STATE — not
  a full superoperator equality.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.MeasuredQPECircuit
import FormalRV.Verifier

namespace FormalRV.Shor.MeasuredQPELadderDecomp

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.SQIRPort
open FormalRV.Shor.MeasuredQPECircuit
open Matrix

/-- The `k`-stage PREFIX of the measured controlled-power ladder (same fold as `controlledPowersMeasAt`
    but over `List.range k`, at the full `m + anc` dimension). -/
def controlledPowersMeasAtPrefix (m anc : Nat) (stageAt : Nat → BaseCom (m + anc)) (k : Nat) :
    BaseCom (m + anc) :=
  (List.range k).foldl (fun c j => Com.useq c (stageAt j)) Com.cskip

/-- The prefix ladder appends one stage: `prefix (k+1) = prefix k ; stageAt k`. -/
theorem controlledPowersMeasAtPrefix_succ (m anc : Nat) (stageAt : Nat → BaseCom (m + anc)) (k : Nat) :
    controlledPowersMeasAtPrefix m anc stageAt (k + 1)
      = Com.useq (controlledPowersMeasAtPrefix m anc stageAt k) (stageAt k) := by
  unfold controlledPowersMeasAtPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `controlledPowersMeasAt` is its own full-length prefix. -/
theorem controlledPowersMeasAt_eq_prefix (m anc : Nat) (stageAt : Nat → BaseCom (m + anc)) :
    controlledPowersMeasAt m anc stageAt = controlledPowersMeasAtPrefix m anc stageAt m := rfl

/-- **★ THE LADDER DECOMPOSITION ★** — the measured controlled-power ladder equals the reversible
    ladder `controlled_powers (qpeOracle …)` on the post-Hadamard density `ρH`, provided EACH concrete
    measured stage `stageAt j` agrees with the reversible stage `reversibleStageAt m n anc f j` on the
    reversible PREFIX density `c_eval (embedU (controlled_powers (qpeOracle …) j)) ρH`.  Proven by fold
    induction (`controlled_powers_succ` / `controlledPowersMeasAtPrefix_succ`), peeling one stage at a
    time.  The hypothesis is PER-STAGE and PREFIX-STATE — a local obligation, not a whole-ladder box. -/
theorem controlledPowersMeas_eq_of_stage_prefix (m n anc : Nat)
    (stageAt : Nat → BaseCom (m + (n + anc))) (f : Nat → SQIRPort.BaseUCom (n + anc))
    (ρH : DensityMat (m + (n + anc))) (hdim : 0 < m + (n + anc))
    (h_stage : ∀ j, j < m →
      c_eval (stageAt j)
          (c_eval (Com.embedU (Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) j)) ρH)
        = c_eval (reversibleStageAt m n anc f j)
          (c_eval (Com.embedU (Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) j)) ρH)) :
    c_eval (controlledPowersMeasAt m (n + anc) stageAt) ρH
      = c_eval (Com.embedU (Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) m)) ρH := by
  rw [controlledPowersMeasAt_eq_prefix]
  have key : ∀ k, k ≤ m →
      c_eval (controlledPowersMeasAtPrefix m (n + anc) stageAt k) ρH
        = c_eval (Com.embedU (Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) k)) ρH := by
    intro k
    induction k with
    | zero =>
        intro _
        show c_eval (controlledPowersMeasAtPrefix m (n + anc) stageAt 0) ρH
          = c_eval (Com.embedU (Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) 0)) ρH
        rw [show controlledPowersMeasAtPrefix m (n + anc) stageAt 0 = Com.cskip from rfl, c_eval_skip,
            c_eval_embedU,
            Framework.BaseUCom.uc_eval_controlled_powers_zero_eq_one (qpeOracle m n anc f) hdim]
        simp
    | succ k ih =>
        intro hk
        rw [controlledPowersMeasAtPrefix_succ, c_eval_useq, ih (Nat.le_of_succ_le hk),
            h_stage k (Nat.lt_of_succ_le hk)]
        show c_eval (Com.embedU (Framework.BaseUCom.control k (qpeOracle m n anc f k)))
            (c_eval (Com.embedU (Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) k)) ρH)
          = c_eval (Com.embedU (Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) (k + 1))) ρH
        rw [Framework.BaseUCom.controlled_powers_succ,
            ← c_equiv_useq_embedU_embedU (Framework.BaseUCom.controlled_powers (qpeOracle m n anc f) k)
              (Framework.BaseUCom.control k (qpeOracle m n anc f k)),
            c_eval_useq]
  exact key m (le_refl m)

end FormalRV.Shor.MeasuredQPELadderDecomp

-- ✅ the prefix-fold structural lemma (prefix (k+1) = prefix k ; stageAt k):
#verify_clean FormalRV.Shor.MeasuredQPELadderDecomp.controlledPowersMeasAtPrefix_succ
-- ✅ ★ the LADDER DECOMPOSITION: per-stage prefix-state equality ⟹ whole measured ladder = reversible
--    ladder on ρH (localizes the ladder obligation stage-by-stage):
#verify_clean FormalRV.Shor.MeasuredQPELadderDecomp.controlledPowersMeas_eq_of_stage_prefix
