/-
  FormalRV.QEC.Kernel.Syscall
  ───────────────────────────
  **ARE THE SYSTEM CALLS SOUND?  A STATIC DISCIPLINE, AND WHAT IT GUARANTEES AT RUNTIME.**

  ## ⚠ THE HOLE THIS FILE CLOSES

  `Refinement.kernel_refines_protocol` concludes that a kernel-accepted trace is protocol-conformant
  — but it takes `s'.grant = none` and `s'.merging = false` as HYPOTHESES.  Nothing anywhere proved
  that a `request` is ever matched by a `release`.  So the leak-freedom of the syscall discipline
  was ASSUMED, not established, and a program that requested a corridor and never returned it
  satisfied every theorem in the kernel.

  This module supplies the missing half: a decidable check on the AST whose success FORCES the
  runtime flags back to their starting values, discharging both hypotheses.

  ## ★ THE KEY POINT: A LOOP BODY MUST BE SYSCALL-BALANCED

  The scan's `forRange` arm demands that the body return the held/merging flags it was given.  That
  single condition is what makes the discipline checkable WITHOUT knowing any trip count, and it is
  not a technicality:

      for j in 0 .. k:  syscall request g          -- accepted by the kernel on trip 1
                                                    -- REFUSED on trip 2, because a grant is held

  An unbalanced body is fine once and deadlocks afterwards.  §5 exhibits exactly that: the static
  check rejects it, and the runtime confirms trip 1 succeeds while two trips fail.  A checker that
  looked only at one iteration would pass it.

  ## WHAT IS AND IS NOT CLAIMED

  * The scan predicts the FLAGS (`grant` held, seam open).  It says nothing about geometry or
    capacity — those are the kernel's guards and are strictly stronger, which is why §3's direction
    is dynamic ⟹ static.
  * Only ONE grant may be outstanding at a time; `request` while holding is rejected.  That is a
    real restriction on concurrency, recorded rather than hidden: two merges cannot be in flight.
  * `release` names no region, because there is only ever one grant to return.  If the model is
    ever extended to concurrent grants, `release` must take an argument and this scan must become a
    multiset discipline.
-/
import FormalRV.QEC.Kernel.Exec
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.Syscall

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Exec

/-! ## §1. The syscall state, and the static scan. -/

/-- What the discipline tracks: is a corridor held, is a seam open. -/
structure SysState where
  held    : Bool
  merging : Bool
  deriving DecidableEq, Repr

/-- The runtime's flags, forgetting geometry. -/
def flagsOf (s : Kern) : SysState := ⟨s.grant.isSome, s.merging⟩

/-- **THE PER-STATEMENT DISCIPLINE.**  `none` is a violation.  Every arm mirrors the kernel guard
that governs the same statement, with the geometry dropped. -/
def stmtScan : QECStmt → SysState → Option SysState
  | .alloc _, σ => some σ
  | .free, σ => if σ.merging then none else some σ
  | .request _, σ => if σ.held then none else some ⟨true, σ.merging⟩
  | .mergeOp _ _, σ => if σ.held && !σ.merging then some ⟨σ.held, true⟩ else none
  | .condMerge _ _ _, σ => if σ.held && !σ.merging then some ⟨σ.held, true⟩ else none
  | .mergeBatch _, σ => if σ.held && !σ.merging then some ⟨σ.held, true⟩ else none
  | .extract _ _, σ => if σ.merging then some σ else none
  | .split _, σ => if σ.merging then some ⟨σ.held, false⟩ else none
  | .release, σ => if σ.held && !σ.merging then some ⟨false, σ.merging⟩ else none
  | .decode _ _, σ => some σ
  | .magic _ _ _, σ => some σ
  -- ★ A FRAME IS ALWAYS PERMITTED AND CHANGES NEITHER FLAG: it takes no grant and opens no
  --   seam.  `none` here would mean "a Pauli-frame update is a discipline violation", which it
  --   is not — it is classical bookkeeping the kernel accepts unconditionally (`step`, .frame).
  | .frameUpd _, σ => some σ
  | .condFrame _ _, σ => some σ
  -- ★ A rotation takes no grant and opens no seam: it draws magic, exactly as `.magic` does.
  | .ppmRot .., σ => some σ

/-- **THE PROGRAM SCAN.**  ★ The `forRange` arm is the whole design: a loop is well-disciplined iff
its body returns the state it received.  No trip count appears, so the check is `O(syntax)`. -/
def syscallScan : QECProg → SysState → Option SysState
  | .skip, σ => some σ
  | .stmt s, σ => stmtScan s σ
  | .seq a b, σ => match syscallScan a σ with
                   | none => none
                   | some τ => syscallScan b τ
  | .forRange _ _ _ body, σ =>
      match syscallScan body σ with
      | none => none
      | some τ => if τ = σ then some σ else none
  -- ★★ A CALL IS REFUSED.  This is a DISCIPLINE check — "no merge without a grant" — so the
  --   conservative answer is the one that declines to certify: an unresolved callee could open a
  --   seam it never closes, and threading σ unchanged would pass a program nobody looked inside.
  --   Same direction as `Decode.ffScan` and `Exec.exec`; the opposite of a cost column's 0, and
  --   for the same reason.
  | .call _ _, _ => none

/-- **THE TOP-LEVEL CHECK.**  Start and end with nothing held and no seam open. -/
def syscallOK (p : QECProg) : Bool :=
  syscallScan p ⟨false, false⟩ = some ⟨false, false⟩

/-! ## §2. ★ THE KERNEL'S GUARDS IMPLY THE DISCIPLINE'S.

Per statement: if the reference monitor admitted the operation, the static scan admits it too and
predicts the resulting flags.  The kernel is strictly stronger — it also checks geometry — so this
direction, and only this direction, holds. -/

theorem stmtScan_of_step (M : Device) (env : String → Nat) (st : QECStmt) (s t : Kern)
    (h : step M s (evalStmt env st) = some t) :
    stmtScan st (flagsOf s) = some (flagsOf t) := by
  cases st with
  | alloc r =>
      simp only [evalStmt, step] at h
      by_cases hg : canAlloc M s (evalRegion env r) = true
      · rw [if_pos hg] at h; cases h; rfl
      · rw [if_neg hg] at h; simp at h
  | free =>
      simp only [evalStmt, step] at h
      by_cases hg : canFree s = true
      · rw [if_pos hg] at h
        cases h
        simp only [canFree, Bool.and_eq_true, Bool.not_eq_true'] at hg
        simp [stmtScan, flagsOf, hg.1]
      · rw [if_neg hg] at h; simp at h
  | request g =>
      simp only [evalStmt, step] at h
      by_cases hg : canRequest M s (evalRegion env g) = true
      · rw [if_pos hg] at h
        cases h
        simp only [canRequest, Bool.and_eq_true, Option.isNone_iff_eq_none] at hg
        simp [stmtScan, flagsOf, hg.1.1]
      · rw [if_neg hg] at h; simp at h
  | mergeOp tgt =>
      simp only [evalStmt, step] at h
      by_cases hg : canMerge s ((LTarget.patches tgt).map (fun e => e.eval env)) = true
      · rw [if_pos hg] at h
        cases h
        simp only [canMerge, Bool.and_eq_true, Bool.not_eq_true'] at hg
        simp [stmtScan, flagsOf, hg.1.1.1, hg.1.1.2]
      · rw [if_neg hg] at h; simp at h
  | condMerge sel tT tE =>
      simp only [evalStmt, step] at h
      by_cases hg : canMerge s ((LTarget.patches tT ++ LTarget.patches tE).map
                                  (fun e => e.eval env)) = true
      · rw [if_pos hg] at h
        cases h
        simp only [canMerge, Bool.and_eq_true, Bool.not_eq_true'] at hg
        simp [stmtScan, flagsOf, hg.1.1.1, hg.1.1.2]
      · rw [if_neg hg] at h; simp at h
  | mergeBatch ts =>
      simp only [evalStmt, step] at h
      by_cases hg : canMerge s ((ts.flatMap LTarget.patches).map (fun e => e.eval env)) = true
      · rw [if_pos hg] at h
        cases h
        simp only [canMerge, Bool.and_eq_true, Bool.not_eq_true'] at hg
        simp [stmtScan, flagsOf, hg.1.1.1, hg.1.1.2]
      · rw [if_neg hg] at h; simp at h
  | extract r =>
      simp only [evalStmt, step] at h
      by_cases hg : canExtract s (r.eval env) = true
      · rw [if_pos hg] at h
        cases h
        simp only [canExtract, Bool.and_eq_true] at hg
        simp [stmtScan, flagsOf, hg.1]
      · rw [if_neg hg] at h; simp at h
  | split =>
      simp only [evalStmt, step] at h
      by_cases hg : s.merging = true
      · rw [if_pos hg] at h; cases h; simp [stmtScan, flagsOf, hg]
      · rw [if_neg hg] at h; simp at h
  | release =>
      simp only [evalStmt, step] at h
      by_cases hg : canRelease s = true
      · rw [if_pos hg] at h
        cases h
        simp only [canRelease, Bool.and_eq_true, Bool.not_eq_true'] at hg
        simp [stmtScan, flagsOf, hg.1, hg.2]
      · rw [if_neg hg] at h; simp at h
  | decode r =>
      simp only [evalStmt, step] at h; cases h; rfl
  | magic k c =>
      simp only [evalStmt, step] at h; cases h; rfl
  -- ★ THE FRAME CASES ARE THE `magic` CASE: `step` returns the state unchanged, and `stmtScan`
  --   returns the flags unchanged, so the two agree by `rfl`.
  | frameUpd t =>
      simp only [evalStmt, step] at h; cases h; rfl
  | condFrame sel t =>
      simp only [evalStmt, step] at h; cases h; rfl
  -- ★ A rotation grounds to `.magic`, which `step` accepts unchanged — the same shape as the
  --   `magic` case above.
  | ppmRot neg ax e m a b r =>
      simp only [evalStmt, step] at h; cases h; rfl

/-! ## §3. ★★ THE STATIC SCAN PREDICTS THE RUNTIME FLAGS.

Structural induction on the AST.  The loop case is where the balance condition earns its keep: the
body returns the state it was given, so ANY number of trips returns it too. -/

/-- A balanced body leaves the flags where it found them, at every trip count. -/
theorem iterate_preserves_flags (M : Device) (env : String → Nat) (v : String) (body : QECProg)
    (σ : SysState)
    (hbody : ∀ (e : String → Nat) (s t : Kern),
      flagsOf s = σ → exec M e body s = some t → flagsOf t = σ) :
    ∀ (n start : Nat) (s t : Kern), flagsOf s = σ →
      iterate (fun i x => exec M (upd env v i) body x) start n s = some t → flagsOf t = σ
  | 0, _, s, t, hs, h => by rw [iterate] at h; cases h; exact hs
  | n + 1, start, s, t, hs, h => by
      rw [iterate] at h
      cases hb : exec M (upd env v start) body s with
      | none => rw [hb] at h; simp at h
      | some u =>
          rw [hb] at h
          exact iterate_preserves_flags M env v body σ hbody n (start + 1) u t
            (hbody (upd env v start) s u hs hb) h

/-- **★★ THE SCAN IS SOUND.**  If the static check accepts `p` from `σ` and predicts `τ`, then any
execution of `p` from a state with flags `σ` ends with flags `τ`.  Proved for every program — loops
of any bounds, nested to any depth. -/
theorem exec_follows_scan (M : Device) : ∀ (p : QECProg) (env : String → Nat) (σ τ : SysState)
    (s t : Kern), syscallScan p σ = some τ → flagsOf s = σ →
    exec M env p s = some t → flagsOf t = τ
  | .skip, _, σ, τ, s, t, hsc, hs, h => by
      rw [syscallScan] at hsc; rw [exec] at h
      cases hsc; cases h; exact hs
  | .stmt st, env, σ, τ, s, t, hsc, hs, h => by
      rw [exec] at h
      have := stmtScan_of_step M env st s t h
      rw [hs] at this
      rw [syscallScan] at hsc
      rw [this] at hsc
      cases hsc; rfl
  | .seq a b, env, σ, τ, s, t, hsc, hs, h => by
      rw [exec] at h
      rw [syscallScan] at hsc
      cases hsa : exec M env a s with
      | none => rw [hsa] at h; simp at h
      | some u =>
          rw [hsa] at h
          cases hsca : syscallScan a σ with
          | none => rw [hsca] at hsc; simp at hsc
          | some ρ =>
              rw [hsca] at hsc
              simp only [] at hsc
              exact exec_follows_scan M b env ρ τ u t hsc
                (exec_follows_scan M a env σ ρ s u hsca hs hsa) h
  | .forRange v lo hi body, env, σ, τ, s, t, hsc, hs, h => by
      rw [exec] at h
      rw [syscallScan] at hsc
      cases hscb : syscallScan body σ with
      | none => rw [hscb] at hsc; simp at hsc
      | some ρ =>
          rw [hscb] at hsc
          simp only [] at hsc
          by_cases hbal : ρ = σ
          · rw [if_pos hbal] at hsc
            have hστ : σ = τ := by injection hsc
            subst hστ
            rw [hbal] at hscb
            refine iterate_preserves_flags M env v body σ ?_ _ _ s t hs h
            intro e x y hx hxy
            exact exec_follows_scan M body e σ σ x y hscb hx hxy
          · rw [if_neg hbal] at hsc; simp at hsc

/-! ## §4. ★★ NO LEAKED GRANT, NO DANGLING SEAM.

The corollary the refinement theorem needed and did not have. -/

/-- **★★ A DISCIPLINED PROGRAM RETURNS EVERY CORRIDOR IT TAKES.**  This discharges
`Refinement.kernel_refines_protocol`'s two hypotheses instead of assuming them. -/
theorem no_leak (M : Device) (env : String → Nat) (p : QECProg) (s t : Kern)
    (hok : syscallOK p = true) (hs : flagsOf s = ⟨false, false⟩)
    (h : exec M env p s = some t) : t.grant = none ∧ t.merging = false := by
  have hsc : syscallScan p ⟨false, false⟩ = some ⟨false, false⟩ := by
    simpa [syscallOK] using hok
  have := exec_follows_scan M p env ⟨false, false⟩ ⟨false, false⟩ s t hsc hs h
  simp only [flagsOf, SysState.mk.injEq] at this
  constructor
  · cases hg : t.grant with
    | none => rfl
    | some g => rw [hg] at this; simp at this
  · exact this.2

/-- The empty board satisfies the starting condition. -/
theorem emptyKern_flags : flagsOf emptyKern = ⟨false, false⟩ := rfl

/-! ## §5. ★★ THE UNBALANCED LOOP — what the check is FOR.

A body that requests without releasing is accepted by the kernel on its first trip and refused on
its second.  The static check rejects it outright, without knowing the trip count. -/

def leakyBody : QECProg := .stmt (.request (.cells [(.lit 0, .lit 1)]))
def leakyLoop : QECProg := .forRange "j" (.lit 0) (.var "k") leakyBody

/-- **★★ THE STATIC CHECK REJECTS THE LEAKY LOOP.**  Its body maps `held := false` to
`held := true`, so it is not balanced. -/
theorem leaky_loop_is_rejected : syscallOK leakyLoop = false := by decide

/-- **★ AND THE RUNTIME CONFIRMS WHY**: one trip succeeds, two do not.  A checker that examined a
single iteration would have passed this program. -/
theorem leaky_loop_deadlocks_on_second_trip :
    (exec tinyBoard (fun t => if t = "k" then 1 else 0) leakyLoop emptyKern).isSome = true
      ∧ (exec tinyBoard (fun t => if t = "k" then 2 else 0) leakyLoop emptyKern).isSome = false := by
  refine ⟨by decide, by decide⟩

/-- **★ THE BALANCED VERSION IS ACCEPTED.**  Without this the check could be rejecting everything. -/
def goodBody : QECProg :=
  .seq (.stmt (.request (.cells [(.lit 0, .lit 1)])))
    (.seq (.stmt (QECStmt.merge PKind.z [.lit 0, .lit 1]))
      (.seq (.stmt (.extract (.lit 3)))
        (.seq (.stmt .split) (.stmt .release))))

theorem good_loop_is_accepted :
    syscallOK (.forRange "j" (.lit 0) (.var "k") goodBody) = true := by decide

/-- **★ AND THE ADAPTIVE BODY IS ACCEPTED TOO** — `condMerge` obeys the same discipline as
`mergeOp`, so selective destruction does not escape the syscall check. -/
def adaptiveBody : QECProg :=
  .seq (.stmt (.request (.cells [(.lit 0, .lit 1)])))
    (.seq (.stmt (.condMerge [.var "j"] [⟨.lit 0, .lit 0, PKind.z⟩] [⟨.lit 1, .lit 0, PKind.x⟩]))
      (.seq (.stmt (.extract (.lit 3)))
        (.seq (.stmt .split) (.stmt .release))))

theorem adaptive_loop_is_accepted :
    syscallOK (.forRange "j" (.lit 0) (.var "k") adaptiveBody) = true := by decide

/-! ### The other four violations the check catches. -/

/-- A merge with no outstanding request — the syscall was forgotten. -/
theorem rejects_merge_without_request :
    syscallOK (.stmt (QECStmt.merge PKind.z [.lit 0, .lit 1])) = false := by decide

/-- A seam opened and never closed. -/
theorem rejects_dangling_seam :
    syscallOK (.seq (.stmt (.request (.cells [(.lit 0, .lit 1)])))
                (.stmt (QECStmt.merge PKind.z [.lit 0, .lit 1]))) = false := by decide

/-- A corridor released while a seam is still open. -/
theorem rejects_release_while_merging :
    syscallOK (.seq (.stmt (.request (.cells [(.lit 0, .lit 1)])))
                (.seq (.stmt (QECStmt.merge PKind.z [.lit 0, .lit 1])) (.stmt .release)))
      = false := by decide

/-- Two corridors requested at once — the single-grant restriction, enforced. -/
theorem rejects_nested_request :
    syscallOK (.seq (.stmt (.request (.cells [(.lit 0, .lit 1)])))
                (.stmt (.request (.cells [(.lit 2, .lit 3)])))) = false := by decide

/-- Extraction outside any seam. -/
theorem rejects_extract_without_seam :
    syscallOK (.seq (.stmt (.request (.cells [(.lit 0, .lit 1)])))
                (.seq (.stmt (.extract (.lit 3))) (.stmt .release))) = false := by decide

/-! ## §6. ★ THE CHECK IS `O(syntax)` AND TRIP-COUNT BLIND.

The same program text is accepted whatever the bounds — the check never looks at them. -/

/-- **★ ACCEPTANCE DOES NOT DEPEND ON THE LOOP BOUNDS.**  A checker that had to know the trip count
could not be run on an RSA-scale program. -/
theorem check_is_bound_blind :
    syscallOK (.forRange "j" (.lit 0) (.lit 2) goodBody) = true
      ∧ syscallOK (.forRange "j" (.lit 0) (.lit 1000000000) goodBody) = true
      ∧ syscallOK (.forRange "j" (.lit 0) (.var "anything") goodBody) = true := by
  refine ⟨by decide, by decide, by decide⟩

/-- **★ AND NESTED LOOPS ARE HANDLED** — a balanced body nested inside another balanced loop stays
balanced, which is what a triangular Shor ladder needs. -/
theorem nested_loops_accepted :
    syscallOK (.forRange "i" (.lit 0) (.var "n")
                (.forRange "j" (.lit 0) (.var "i") goodBody)) = true := by decide

/-- ...and an unbalanced body is still caught when nested. -/
theorem nested_leak_still_caught :
    syscallOK (.forRange "i" (.lit 0) (.var "n")
                (.forRange "j" (.lit 0) (.var "i") leakyBody)) = false := by decide

/-! ## §7. THE GATE. -/

#verify_clean stmtScan_of_step
#verify_clean iterate_preserves_flags
#verify_clean exec_follows_scan
#verify_clean no_leak
#verify_clean emptyKern_flags
#verify_clean leaky_loop_is_rejected
#verify_clean leaky_loop_deadlocks_on_second_trip
#verify_clean good_loop_is_accepted
#verify_clean adaptive_loop_is_accepted
#verify_clean rejects_merge_without_request
#verify_clean rejects_dangling_seam
#verify_clean rejects_release_while_merging
#verify_clean rejects_nested_request
#verify_clean rejects_extract_without_seam
#verify_clean check_is_bound_blind
#verify_clean nested_loops_accepted
#verify_clean nested_leak_still_caught

end FormalRV.QEC.Kernel.Syscall
