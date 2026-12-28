import FormalRV.QEC.Kernel.Syntax
import FormalRV.Verifier.ProofGate

/-!
# Execution semantics of the system-level QECProg

This module gives `QECProg` its execution semantics `exec`, which grounds each statement and hands
it to the reference monitor `step`, runs loops over their trip values with `iterate`, and refuses
unresolved calls. `exec_preserves` proves that the kernel invariant survives execution of any
program, by structural induction with `iterate_preserves` for loops of any trip count, and gives
`exec_respects_device` and `exec_no_overlap`. The QPE ladder `qpeProg` is the non-vacuity control:
`qpe_closed_form` gives its final state at every round count and distance, and `qpe_runs` shows it
never gets stuck. The module does not import `Kernel/Resource` and mentions no cost function.
-/

namespace FormalRV.QEC.Kernel.Exec

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel

/-! ## §1. Executing the AST. -/

/-- Run `f` at `n` consecutive loop-variable values, threading the state and stopping at the first
refusal.  Standalone and structural on `n`, mirroring `Resource.sumOver`. -/
def iterate (f : Nat → Kern → Option Kern) (start : Nat) : Nat → Kern → Option Kern
  | 0, s => some s
  | n + 1, s => match f start s with
                | none => none
                | some t => iterate f (start + 1) n t

/-- **The interpreter.**  `stmt` grounds the symbolic statement and hands it to the reference
monitor; `forRange` binds the loop variable to each trip value in turn. -/
def exec (M : Device) (env : String → Nat) : QECProg → Kern → Option Kern
  -- A call is **refused**, not stepped over.  `QECProg.call` carries a name and no body, so
  --   there is nothing here to execute; returning `some s` would silently execute the callee as a
  --   No-op and every safety theorem below would then hold of a program that skipped it.  Resolve
  --   first (`QParamQEC.File.resolveProg`) — `QECProg.hasCall` is the discipline.  Same direction
  --   as `Decode.ffScan`: a semantics declines rather than certifies.
  | .call _ _, _ => none
  | .skip, s => some s
  | .stmt st, s => step M s (evalStmt env st)
  | .seq a b, s => match exec M env a s with
                   | none => none
                   | some t => exec M env b t
  | .forRange v lo hi body, s =>
      iterate (fun i t => exec M (Symbolic.Env.update env v i) body t)
        (lo.eval env) (hi.eval env - lo.eval env) s

/-! ## §2. The invariant survives any program. -/

/-- A loop preserves whatever its body preserves, at any trip count. -/
theorem iterate_preserves (M : Device) (f : Nat → Kern → Option Kern)
    (hf : ∀ i s s', KernOK M s → f i s = some s' → KernOK M s') :
    ∀ (n start : Nat) (s s' : Kern), KernOK M s → iterate f start n s = some s' → KernOK M s'
  | 0, _, s, s', hinv, h => by rw [iterate] at h; cases h; exact hinv
  | n + 1, start, s, s', hinv, h => by
      rw [iterate] at h
      cases hfs : f start s with
      | none => rw [hfs] at h; simp at h
      | some t =>
          rw [hfs] at h
          exact iterate_preserves M f hf n (start + 1) t s' (hf start s t hinv hfs) h

/-- **Safety for any parametric program.**  Structural induction on the AST; the loop case is an
induction on the trip count at arbitrary trip count.  Nested loops with dependent bounds are covered
by the same proof term as a straight line of statements. -/
theorem exec_preserves (M : Device) : ∀ (p : QECProg) (env : String → Nat) (s s' : Kern),
    KernOK M s → exec M env p s = some s' → KernOK M s'
  | .skip, _, s, s', hinv, h => by rw [exec] at h; cases h; exact hinv
  | .stmt st, env, s, s', hinv, h => by
      rw [exec] at h; exact step_preserves M s s' (evalStmt env st) hinv h
  | .seq a b, env, s, s', hinv, h => by
      rw [exec] at h
      cases ha : exec M env a s with
      | none => rw [ha] at h; simp at h
      | some t =>
          rw [ha] at h
          exact exec_preserves M b env t s' (exec_preserves M a env s t hinv ha) h
  | .forRange v lo hi body, env, s, s', hinv, h => by
      rw [exec] at h
      exact iterate_preserves M _
        (fun i x y hx hxy => exec_preserves M body (Symbolic.Env.update env v i) x y hx hxy) _ _ s
        s' hinv h

/-- **The device is never over-committed**, for any program. -/
theorem exec_respects_device (M : Device) (p : QECProg) (env : String → Nat) (s s' : Kern)
    (hinv : KernOK M s) (h : exec M env p s = some s') :
    s'.live.length ≤ M.maxPatches ∧ used s' ≤ M.maxCells :=
  let k := exec_preserves M p env s s' hinv h
  ⟨k.patches, k.area⟩

/-- **Patches never overlap**, for any program. -/
theorem exec_no_overlap (M : Device) (p : QECProg) (env : String → Nat) (s s' : Kern)
    (hinv : KernOK M s) (h : exec M env p s = some s') : pairwiseDisjoint s'.live = true :=
  (exec_preserves M p env s s' hinv h).disj

/-! ## §3. The QPE ladder as a parametric program.

The loop is now a node of the program, its bound is the symbolic parameter `k`, and the code
distance is the symbolic parameter `d`.  The whole program is six statements of source at every
modulus size. -/

/-- The board once the control and target patches are online, `c` cycles in.  Defined here rather
than imported, so this module depends on the AST and the monitor and on nothing else. -/
def bootState (c : Nat) : Kern := ⟨[pB, pA], none, false, c⟩

/-- The routing corridor, symbolically. -/
def corridorE : RegionE := (.cells [(.lit 0, .lit 1)])

/-- One QPE round: syscall, merge, `d` rounds of extraction, split, syscall. -/
def qpeBody : QECProg :=
  .seq (.stmt (.request corridorE))
    (.seq (.stmt (.merge PKind.z [.lit 0, .lit 1]))
      (.seq (.stmt (.extract (.var "d")))
        (.seq (.stmt .split) (.stmt .release))))

/-- **The QPE ladder**: `for j in 0 .. k: <one round>`.  Parametric in the round count `k` and the
code distance `d`; its printed size does not depend on either. -/
def qpeProg : QECProg := .forRange "j" (.lit 0) (.var "k") qpeBody

/-- The environment: `k` rounds at distance `d`. -/
def qpeEnv (k d : Nat) : String → Nat := fun t => if t = "k" then k else if t = "d" then d else 0

/-- One round returns the machine to its starting configuration, `d` cycles later. -/
theorem qpeBody_exec (k d c : Nat) (hd : 0 < d) (j : Nat) :
    exec tinyBoard (Symbolic.Env.update (qpeEnv k d) "j" j) qpeBody (bootState c) =
    some (bootState (c + d)) := by
  have henv : Symbolic.Env.update (qpeEnv k d) "j" j "d" = d := by
    simp [Symbolic.Env.update, qpeEnv]
  have hdec : decide (0 < d) = true := decide_eq_true hd
  simp [exec, qpeBody, evalStmt, QECStmt.merge, LTarget.patches, evalRegion, evalCell,
        corridorE, nexpr_eval, henv, hd,
        step, bootState, canRequest, canMerge, canExtract, canRelease,
        tinyBoard, pA, pB, touches, adjacent, disjointAll, disjointR,
        used, cellsOf, grantCells]

/-- The loop's closed form, given a body that advances the cycle count by a constant. -/
theorem iterate_const (f : Nat → Kern → Option Kern) (d : Nat)
    (hf : ∀ i c, f i (bootState c) = some (bootState (c + d))) :
    ∀ (n start c : Nat), iterate f start n (bootState c) = some (bootState (c + n * d))
  | 0, _, c => by rw [iterate]; simp
  | n + 1, start, c => by
      rw [iterate, hf start c]
      show iterate f (start + 1) n (bootState (c + d)) = _
      rw [iterate_const f d hf n (start + 1) (c + d)]
      have hr : c + d + n * d = c + (n + 1) * d := by ring
      rw [hr]

/-- **The closed form, on the AST.**  `k` QPE rounds at distance `d` leave the machine in its
starting configuration having run exactly `k * d` syndrome cycles — proved for every `k` and every
`d > 0`, by induction on the trip count, with the loop a node of the program. -/
theorem qpe_closed_form (k d : Nat) (hd : 0 < d) :
    exec tinyBoard (qpeEnv k d) qpeProg (bootState 0) = some (bootState (k * d)) := by
  have hkv : qpeEnv k d "k" = k := by simp [qpeEnv]
  rw [qpeProg, exec]
  simp only [nexpr_eval, hkv, Nat.sub_zero]
  rw [iterate_const (fun i t => exec tinyBoard (Symbolic.Env.update (qpeEnv k d) "j" i) qpeBody t) d
        (fun i c => qpeBody_exec k d c hd i) k 0 0]
  simp

/-- **Progress — the non-vacuity control.**  The ladder never gets stuck, at any round count.
Without this every safety theorem above would be satisfied by a monitor that refused everything. -/
theorem qpe_runs (k d : Nat) (hd : 0 < d) :
    (exec tinyBoard (qpeEnv k d) qpeProg (bootState 0)).isSome = true := by
  rw [qpe_closed_form k d hd]; rfl

/-- **And the invariant holds at the end**, at any round count. -/
theorem qpe_safe (k d : Nat) (hd : 0 < d) : KernOK tinyBoard (bootState (k * d)) := by
  refine exec_preserves tinyBoard qpeProg (qpeEnv k d) (bootState 0) _ ?_ (qpe_closed_form k d hd)
  exact ⟨by decide, by intro g hg; exact absurd hg (by simp [bootState]), by decide, by decide,
         by intro h; exact absurd h (by simp [bootState])⟩

/-! ## §4. Separating obligations. -/

/-- **The program is not the empty one.**  A zero-cycle ladder would satisfy §3 trivially; this
one runs `d` cycles per round. -/
theorem qpe_does_real_work (d : Nat) (hd : 0 < d) :
    exec tinyBoard (qpeEnv 1 d) qpeProg (bootState 0) = some (bootState d) := by
  rw [qpe_closed_form 1 d hd]; simp

/-- **The execution reads the parameters.**  Two round counts give different final states, so the
semantics is not ignoring its environment. -/
theorem qpe_reads_round_count :
    exec tinyBoard (qpeEnv 2 3) qpeProg (bootState 0)
      ≠ exec tinyBoard (qpeEnv 3 3) qpeProg (bootState 0) := by
  rw [qpe_closed_form 2 3 (by decide), qpe_closed_form 3 3 (by decide)]
  simp [bootState]

/-- ...and the distance likewise. -/
theorem qpe_reads_distance :
    exec tinyBoard (qpeEnv 2 3) qpeProg (bootState 0)
      ≠ exec tinyBoard (qpeEnv 2 5) qpeProg (bootState 0) := by
  rw [qpe_closed_form 2 3 (by decide), qpe_closed_form 2 5 (by decide)]
  simp [bootState]

/-- **A malformed program is refused.**  The same ladder with the merge dropped to one patch is
rejected — so `exec` is not accepting everything. -/
def qpeBodyBad : QECProg :=
  .seq (.stmt (.request corridorE))
    (.seq (.stmt (.merge PKind.z [.lit 0]))
      (.seq (.stmt (.extract (.lit 3)))
        (.seq (.stmt .split) (.stmt .release))))

theorem singleton_merge_refused :
    exec tinyBoard (qpeEnv 1 3) (.forRange "j" (.lit 0) (.var "k") qpeBodyBad)
      (bootState 0) = none := by decide

/-! ## §5. Printability — the test of parametricity (`#eval`, corroboration only). -/

#eval IO.println (qpeProg.pretty 0)

/-! ## §6. The gate. -/

#verify_clean iterate_preserves
#verify_clean exec_preserves
#verify_clean exec_respects_device
#verify_clean exec_no_overlap
#verify_clean qpeBody_exec
#verify_clean iterate_const
#verify_clean qpe_closed_form
#verify_clean qpe_runs
#verify_clean qpe_safe
#verify_clean qpe_does_real_work
#verify_clean qpe_reads_round_count
#verify_clean qpe_reads_distance
#verify_clean singleton_merge_refused

end FormalRV.QEC.Kernel.Exec
