/-
  FormalRV.QEC.Kernel.Bridge
  ──────────────────────────
  **THE JOIN — the cost walk predicts exactly what the machine does.**

  `Kernel/Resource.lean` says what a program COSTS.  `Kernel/Exec.lean` says what it DOES.  Neither
  imports the other, and neither needs this module: both stand alone, which is the independence the
  owner requires.

  This module imports BOTH and proves they agree:

      exec M env p s = some s'  →  s'.cycle = s.cycle + Resource.progCycles env p

  for EVERY program `p`, every environment, every device and every starting state.  That is what
  turns `progCycles` from a spreadsheet into a prediction: the number is not merely computed from
  the syntax, it is the number of syndrome cycles the reference monitor actually runs.

  ## ⚠ WHY THIS IS A SEPARATE MODULE, NOT A CONJUNCT

  Folding this into either side would make resource verification depend on correctness verification
  or vice versa.  Then a change to the execution semantics could silently invalidate a cost theorem,
  and the two could no longer be audited independently.  Keeping the join here means:

  * deleting this file breaks NOTHING in `Resource.lean` or `Exec.lean`;
  * a disagreement between the two shows up HERE, as a failed proof, rather than being averaged away.

  This repository has shipped a resource "match" that was a hand-transcribed ledger.  The defence is
  exactly a theorem of this shape.
-/
import FormalRV.QEC.Kernel.Resource
import FormalRV.QEC.Kernel.Exec
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.Bridge

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Exec

/-! ## §1. Cycles at the ground level.

Only `extract` advances the clock; every other operation — including both system calls — is
instantaneous in this model.  That is a modelling choice and it is recorded here rather than
buried: syscall latency is not charged. -/

/-- Cycles one GROUND operation runs. -/
def opCycles : QECOp → Nat
  | .extract r => r
  | _ => 0

/-- ⚠ `decode` costs no CYCLE here: it is a classical service, and its latency is a timing-contract
quantity (`Timing`), not a syndrome round.  Recorded so the zero is a modelling decision rather than
an oversight. -/
theorem opCycles_decode (r : Nat) : opCycles (.decode r) = 0 := rfl

/-- Grounding a statement preserves its cycle cost — the compatibility of the two layers' cost
functions, which is what lets §2's induction go through. -/
theorem opCycles_evalStmt (env : String → Nat) (st : QECStmt) :
    opCycles (evalStmt env st) = Resource.stmtCycles env st := by
  cases st <;> rfl

/-- **THE MONITOR ADVANCES THE CLOCK BY EXACTLY THE OPERATION'S COST.**  Proved by cases on the
operation, using each guard. -/
theorem step_cycle (M : Device) (s s' : Kern) (op : QECOp) (h : step M s op = some s') :
    s'.cycle = s.cycle + opCycles op := by
  cases op with
  | magic k n =>
      simp only [step] at h; cases h; rfl
  | alloc r =>
      simp only [step] at h
      by_cases hg : canAlloc M s r = true
      · rw [if_pos hg] at h; cases h; rfl
      · rw [if_neg hg] at h; simp at h
  | free =>
      simp only [step] at h
      by_cases hg : canFree s = true
      · rw [if_pos hg] at h; cases h; rfl
      · rw [if_neg hg] at h; simp at h
  | request g =>
      simp only [step] at h
      by_cases hg : canRequest M s g = true
      · rw [if_pos hg] at h; cases h; rfl
      · rw [if_neg hg] at h; simp at h
  | merge ps =>
      simp only [step] at h
      by_cases hg : canMerge s ps = true
      · rw [if_pos hg] at h; cases h; rfl
      · rw [if_neg hg] at h; simp at h
  | extract r =>
      simp only [step] at h
      by_cases hg : canExtract s r = true
      · rw [if_pos hg] at h; cases h; rfl
      · rw [if_neg hg] at h; simp at h
  | split =>
      simp only [step] at h
      by_cases hg : s.merging = true
      · rw [if_pos hg] at h; cases h; rfl
      · rw [if_neg hg] at h; simp at h
  | decode r =>
      simp only [step] at h
      cases h
      rfl
  | release =>
      simp only [step] at h
      by_cases hg : canRelease s = true
      · rw [if_pos hg] at h; cases h; rfl
      · rw [if_neg hg] at h; simp at h

/-! ## §2. ★★ THE JOIN, AT EVERY PROGRAM. -/

/-- A loop advances the clock by the exact per-trip sum — the loop half of the join. -/
theorem iterate_cycle (f : Nat → Kern → Option Kern) (g : Nat → Nat)
    (hf : ∀ i s s', f i s = some s' → s'.cycle = s.cycle + g i) :
    ∀ (n start : Nat) (s s' : Kern),
      iterate f start n s = some s' → s'.cycle = s.cycle + Resource.sumOver start n g
  | 0, _, s, s', h => by rw [iterate] at h; cases h; simp [Resource.sumOver]
  | n + 1, start, s, s', h => by
      rw [iterate] at h
      cases hfs : f start s with
      | none => rw [hfs] at h; simp at h
      | some t =>
          rw [hfs] at h
          have ht := hf start s t hfs
          have hrest := iterate_cycle f g hf n (start + 1) t s' h
          rw [hrest, ht, Resource.sumOver_succ]
          omega

/-- **★★ THE COST WALK IS THE EXECUTED CYCLE COUNT.**  For every program — loops of any bounds,
nested to any depth — the number `Resource.progCycles` computes from the SYNTAX is exactly the
number of syndrome cycles the monitor runs.  Neither module knew about the other; this is where
they are checked against each other. -/
theorem exec_cycle (M : Device) : ∀ (p : QECProg) (env : String → Nat) (s s' : Kern),
    exec M env p s = some s' → s'.cycle = s.cycle + Resource.progCycles env p
  | .skip, _, s, s', h => by rw [exec] at h; cases h; simp [Resource.progCycles]
  | .stmt st, env, s, s', h => by
      rw [exec] at h
      rw [step_cycle M s s' _ h, opCycles_evalStmt]
      rfl
  | .seq a b, env, s, s', h => by
      rw [exec] at h
      cases ha : exec M env a s with
      | none => rw [ha] at h; simp at h
      | some t =>
          rw [ha] at h
          have h1 := exec_cycle M a env s t ha
          have h2 := exec_cycle M b env t s' h
          rw [h2, h1]
          show _ = s.cycle + (Resource.progCycles env a + Resource.progCycles env b)
          omega
  | .forRange v lo hi body, env, s, s', h => by
      rw [exec] at h
      exact iterate_cycle _ (fun i => Resource.progCycles (upd env v i) body)
        (fun i x y hxy => exec_cycle M body (upd env v i) x y hxy) _ _ s s' h

/-! ## §3. ★ THE JOIN IS NOT VACUOUS.

An `exec` that never succeeded, or a `progCycles` that always returned zero, would satisfy §2.
These pin that neither is the case, on the QPE ladder. -/

/-- The resource walk's prediction for the QPE ladder, from the syntax alone. -/
theorem qpe_predicted_cost (k d : Nat) :
    Resource.progCycles (qpeEnv k d) qpeProg = k * d := by
  have hkv : qpeEnv k d "k" = k := by simp [qpeEnv]
  have huni : ∀ i, Resource.progCycles (upd (qpeEnv k d) "j" i) Exec.qpeBody = d := by
    intro i
    simp [Resource.progCycles, Exec.qpeBody, Resource.stmtCycles, QECStmt.merge,
          IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, upd, qpeEnv]
  rw [qpeProg, Resource.progCycles_forRange_uniform _ _ _ _ _ d huni]
  simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, hkv]

/-- **★ PREDICTION AND EXECUTION AGREE ON THE QPE LADDER**, at every round count and distance —
both equal `k * d`, computed by two walks that never referred to one another. -/
theorem qpe_prediction_matches_execution (k d : Nat) (hd : 0 < d) :
    Resource.progCycles (qpeEnv k d) qpeProg = (bootState (k * d)).cycle
      ∧ exec tinyBoard (qpeEnv k d) qpeProg (bootState 0) = some (bootState (k * d)) := by
  refine ⟨?_, qpe_closed_form k d hd⟩
  rw [qpe_predicted_cost k d]
  rfl

/-- **★ AND THE PREDICTION IS PROGRAM-DEPENDENT.**  Two different ladders get different numbers, so
`progCycles` is not a constant that happens to match. -/
theorem prediction_reads_the_program :
    Resource.progCycles (qpeEnv 2 3) qpeProg ≠ Resource.progCycles (qpeEnv 3 3) qpeProg := by
  rw [qpe_predicted_cost 2 3, qpe_predicted_cost 3 3]
  decide

/-! ## §4. THE GATE. -/

#verify_clean opCycles_evalStmt
#verify_clean step_cycle
#verify_clean iterate_cycle
#verify_clean exec_cycle
#verify_clean qpe_predicted_cost
#verify_clean qpe_prediction_matches_execution
#verify_clean prediction_reads_the_program

end FormalRV.QEC.Kernel.Bridge
