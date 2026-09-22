/-
  FormalRV.QEC.Parametric.PhysProgCorrect
  ───────────────────────────────────────
  **THE PHYSICAL PROGRAM'S GATE COUNT, DERIVED FROM THE PROGRAM.**  Theorems only.

  The point of `PhysProg.lean` is that the numbers stop coming from a cost model.  Here they are
  proved to come from the emitted operations instead:

    §1  one check block emits exactly `1 prep + weight cx + 1 meas` — `CheckBlock.ops`'s shape;
    §2  one round emits `checks ×` that; `d` rounds emit `d ×` that — closed form, loops not
        expanded;
    §3  the CONTRACT-BASED count (`PhysSpec`/`surgeryPhys`) AGREES with the emitted count, which is
        what retires the cost model as an assumption at this layer;
    §4  loops are preserved and the tally is O(syntax);
    §5  negative controls: the count is program-dependent and a seam with no `extract` is free.
-/
import FormalRV.QEC.Parametric.PhysProg
import FormalRV.QEC.Parametric.PhysicalResource
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Parametric.PhysProgCorrect

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.ResourceLayers

/-! ## §1. One check block. -/

/-- **A CHECK BLOCK EMITS EXACTLY ONE PREP.** -/
theorem checkBlock_preps (env : String → Nat) (ancBase c weight : IdxExpr) :
    totalPreps env (checkBlock ancBase c weight) = 1 := by
  simp [totalPreps, checkBlock, physCount, stmtPreps]

/-- **AND EXACTLY ONE MEASUREMENT** — so prep/meas balance per check, per round. -/
theorem checkBlock_meas (env : String → Nat) (ancBase c weight : IdxExpr) :
    totalMeas env (checkBlock ancBase c weight) = 1 := by
  simp [totalMeas, checkBlock, physCount, stmtMeas]

/-- **AND `weight` CNOTs** — the fan onto the check's support, emitted as a loop. -/
theorem checkBlock_cxs (env : String → Nat) (ancBase c weight : IdxExpr) :
    totalCxs env (checkBlock ancBase c weight) = weight.eval env := by
  simp [totalCxs, checkBlock, physCount, stmtCxs, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

/-! ## §2. Rounds, in closed form. -/

/-- **ONE ROUND EMITS `checks` PREPS.** -/
theorem extractRound_preps (env : String → Nat) (ancBase checks weight : IdxExpr) :
    totalPreps env (extractRound ancBase checks weight) = checks.eval env := by
  simp [totalPreps, extractRound, physCount, checkBlock, stmtPreps, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

/-- **`d` ROUNDS EMIT `d × checks` PREPS** — the loop is never expanded. -/
theorem extractPhys_preps (env : String → Nat) (d : Nat) (ancBase checks weight : IdxExpr)
    (hc : checks.eval (fun t => if t = "r" then 0 else env t) = checks.eval env) :
    totalPreps env (extractPhys d ancBase checks weight) = d * checks.eval env := by
  simp only [totalPreps, extractPhys, physCount, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  rw [show (d - 0) = d from rfl]
  congr 1
  simpa [totalPreps, extractRound, physCount, checkBlock, stmtPreps, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] using hc

/-! ## §3. ★ THE CONTRACT AGREES WITH THE EMITTED PROGRAM.

`surgeryPhys` (the `PhysSpec` cost model) said `rounds × checks` preps.  The emitted program says
the same.  This is what lets the cost model stop being an assumption at this layer: it is now a
THEOREM about what the physical program contains. -/

/-- **THE COST MODEL IS DISCHARGED FOR PREPS.**  What `PhysSpec` charged is what the program emits. -/
theorem cost_model_matches_emitted_preps (P : PhysSpec) (env : String → Nat)
    (d k dist : Nat) (ancBase weight : IdxExpr)
    (hc : (IdxExpr.lit (P.checksPerRound k dist)).eval
            (fun t => if t = "r" then 0 else env t)
          = (IdxExpr.lit (P.checksPerRound k dist)).eval env) :
    totalPreps env (extractPhys d ancBase (.lit (P.checksPerRound k dist)) weight)
      = (surgeryPhys P k dist d).preps := by
  rw [extractPhys_preps env d ancBase _ weight hc]
  rfl

/-- **PREPS AND MEASUREMENTS BALANCE IN THE EMITTED PROGRAM** — one ancilla reset, one readout, per
check per round.  A lowering that dropped a readout would break this. -/
theorem emitted_prep_eq_meas (env : String → Nat) (ancBase c weight : IdxExpr) :
    totalPreps env (checkBlock ancBase c weight)
      = totalMeas env (checkBlock ancBase c weight) := by
  rw [checkBlock_preps, checkBlock_meas]

/-! ## §4. Loops are preserved all the way to the physical layer. -/

/-- **THE PHYSICAL COMPILER DOES NOT TOUCH LOOPS**: same variable, same symbolic bounds. -/
theorem toPhys_forRange (ancBase checks weight : IdxExpr) (v : String) (lo hi : IdxExpr)
    (b : LSProg) :
    toPhys ancBase checks weight (.forRange v lo hi b)
      = .forRange v lo hi (toPhys ancBase checks weight b) := rfl

/-- Sequential composition passes through. -/
theorem toPhys_seq (ancBase checks weight : IdxExpr) (a b : LSProg) :
    toPhys ancBase checks weight (.seq a b)
      = .seq (toPhys ancBase checks weight a) (toPhys ancBase checks weight b) := rfl

/-- The physical tally obeys the loop rule: `trips × body`, cost independent of the trip count. -/
theorem physCount_forRange (f : PhysStmtS → Nat) (env : String → Nat)
    (v : String) (lo hi : IdxExpr) (b : PhysProgS) :
    physCount f env (.forRange v lo hi b)
      = (hi.eval env - lo.eval env)
        * physCount f (fun t => if t = v then 0 else env t) b := rfl

/-! ## §5. ★ NEGATIVE CONTROLS. -/

/-- **SEAM BOOKKEEPING IS FREE.**  `merge`, `split`, `request`, `release` and the frame updates emit
NO physical operation — all the physical content is in `extract`.  A lowering that charged for
bookkeeping would inflate every number. -/
theorem bookkeeping_emits_nothing (env : String → Nat) (ancBase checks weight : IdxExpr)
    (axis : PKind) (ps : List IdxExpr) (h : HelperReq) (op : LogicalOp) :
    totalOps env (phaseToPhys ancBase checks weight (.merge axis ps)) = 0
      ∧ totalOps env (phaseToPhys ancBase checks weight .split) = 0
      ∧ totalOps env (phaseToPhys ancBase checks weight (.request h)) = 0
      ∧ totalOps env (phaseToPhys ancBase checks weight (.release h)) = 0
      ∧ totalOps env (phaseToPhys ancBase checks weight (.frame op)) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **AN `extract` IS NOT FREE.**  With at least one round and one check it emits operations — so
the physical program is not vacuously empty. -/
theorem extract_emits_ops (env : String → Nat) (ancBase weight : IdxExpr) :
    0 < totalPreps env (extractPhys 1 ancBase (.lit 1) weight) := by
  rw [extractPhys_preps env 1 ancBase (.lit 1) weight rfl]
  simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

/-- **THE COUNT IS PROGRAM-DEPENDENT.**  Two rounds emit strictly more than one. -/
theorem count_depends_on_rounds (env : String → Nat) (ancBase weight : IdxExpr) :
    totalPreps env (extractPhys 1 ancBase (.lit 1) weight)
      < totalPreps env (extractPhys 2 ancBase (.lit 1) weight) := by
  rw [extractPhys_preps env 1 ancBase (.lit 1) weight rfl,
      extractPhys_preps env 2 ancBase (.lit 1) weight rfl]
  simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

/-- **AND ON THE CHECK COUNT.** -/
theorem count_depends_on_checks (env : String → Nat) (ancBase weight : IdxExpr) :
    totalPreps env (extractPhys 1 ancBase (.lit 1) weight)
      < totalPreps env (extractPhys 1 ancBase (.lit 2) weight) := by
  rw [extractPhys_preps env 1 ancBase (.lit 1) weight rfl,
      extractPhys_preps env 1 ancBase (.lit 2) weight rfl]
  simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

/-! ## §6. THE GATE. -/

#verify_clean checkBlock_preps
#verify_clean checkBlock_meas
#verify_clean checkBlock_cxs
#verify_clean extractRound_preps
#verify_clean extractPhys_preps
#verify_clean cost_model_matches_emitted_preps
#verify_clean emitted_prep_eq_meas
#verify_clean toPhys_forRange
#verify_clean toPhys_seq
#verify_clean physCount_forRange
#verify_clean bookkeeping_emits_nothing
#verify_clean extract_emits_ops
#verify_clean count_depends_on_rounds
#verify_clean count_depends_on_checks

end FormalRV.QEC.Parametric.PhysProgCorrect
