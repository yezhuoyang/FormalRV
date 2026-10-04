import FormalRV.QParamSpecSys.Execution.Protocol

/-!
Reusable sequential composition rules for the existing lifetime and protocol interpreters.

Bodies are actual operation lists supplied by the caller. This module does not expand the system
AST, select representative iterations, or introduce another execution semantics. An iteration may
change addresses and timestamps; its checked boundary state is passed to the following iteration.
The invariant rules include zero iterations and bound every instruction prefix, not only iteration
boundaries. They make no claim about service-capacity peaks of overlapping schedules.
-/

namespace FormalRV.QParamSpecSys.Composition

open FormalRV.System.SysProg

private theorem runner_flatten {State : Type} (runner : List SysOp → State → Option State)
    (empty : ∀ state, runner [] state = some state)
    (append : ∀ a b state, runner (a ++ b) state = (runner a state).bind (runner b))
    (blocks : List (List SysOp)) (state : State) :
    runner blocks.flatten state =
      blocks.foldlM (fun state block ↦ runner block state) state := by
  induction blocks generalizing state with
  | nil => exact empty state
  | cons block blocks ih =>
      rw [List.flatten_cons, append, List.foldlM_cons]
      cases h : runner block state with
      | none => rfl
      | some next => exact ih next

/-- Chunking changes no lifetime behavior, including refusal and retained peak information. -/
theorem lifetime_run_flatten (P : SysParams) (env : String → Nat)
    (blocks : List (List SysOp)) (state : Lifetimes.Ledger) :
    Lifetimes.run P env blocks.flatten state =
      blocks.foldlM (fun state block ↦ Lifetimes.run P env block state) state :=
  runner_flatten (Lifetimes.run P env) (fun _ ↦ rfl) (Lifetimes.run_append P env) blocks state

/-- Chunking carries the actual produced records and route capabilities across every boundary. -/
theorem protocol_run_flatten (P : SysParams) (env : String → Nat)
    (blocks : List (List SysOp)) (state : Protocol.State) :
    Protocol.run P env blocks.flatten state =
      blocks.foldlM (fun state block ↦ Protocol.run P env block state) state :=
  runner_flatten (Protocol.run P env) (fun _ ↦ rfl) (Protocol.run_append P env) blocks state

private theorem runner_loop_of_steps {State : Type}
    (runner : List SysOp → State → Option State)
    (empty : ∀ state, runner [] state = some state)
    (append : ∀ a b state, runner (a ++ b) state = (runner a state).bind (runner b))
    (body : Nat → List SysOp) (states : Nat → State) :
    ∀ n, (∀ i, i < n → runner (body i) (states i) = some (states (i + 1))) →
      runner ((List.range n).flatMap body) (states 0) = some (states n) := by
  intro n
  induction n with
  | zero => intro _; exact empty (states 0)
  | succ n ih =>
      intro hstep
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, append]
      rw [ih (fun i hi ↦ hstep i (by omega))]
      exact hstep n (by omega)

/-- A supplied boundary-state sequence certifies all iterations without unrolling their bodies. -/
theorem lifetime_loop_of_steps (P : SysParams) (env : String → Nat)
    (body : Nat → List SysOp) (states : Nat → Lifetimes.Ledger) (n : Nat)
    (hstep : ∀ i, i < n → Lifetimes.run P env (body i) (states i) = some (states (i + 1))) :
    Lifetimes.run P env ((List.range n).flatMap body) (states 0) = some (states n) :=
  runner_loop_of_steps (Lifetimes.run P env) (fun _ ↦ rfl)
    (Lifetimes.run_append P env) body states n hstep

/-- Record readiness, pending syndromes and routes are threaded through all iterations. -/
theorem protocol_loop_of_steps (P : SysParams) (env : String → Nat)
    (body : Nat → List SysOp) (states : Nat → Protocol.State) (n : Nat)
    (hstep : ∀ i, i < n → Protocol.run P env (body i) (states i) = some (states (i + 1))) :
    Protocol.run P env ((List.range n).flatMap body) (states 0) = some (states n) :=
  runner_loop_of_steps (Protocol.run P env) (fun _ ↦ rfl)
    (Protocol.run_append P env) body states n hstep

private theorem runner_loop_invariant {State : Type}
    (runner : List SysOp → State → Option State)
    (empty : ∀ state, runner [] state = some state)
    (append : ∀ a b state, runner (a ++ b) state = (runner a state).bind (runner b))
    (body : Nat → List SysOp) (invariant : Nat → State → Prop)
    (state : State) (hstate : invariant 0 state) :
    ∀ n, (∀ i, i < n → ∀ current, invariant i current →
      ∃ next, runner (body i) current = some next ∧ invariant (i + 1) next) →
      ∃ final, runner ((List.range n).flatMap body) state = some final ∧
        invariant n final := by
  intro n
  induction n with
  | zero => intro _; exact ⟨state, empty state, hstate⟩
  | succ n ih =>
      intro hstep
      obtain ⟨mid, hmid, himid⟩ := ih (fun i hi ↦ hstep i (by omega))
      obtain ⟨final, hfinal, hifinal⟩ := hstep n (by omega) mid himid
      refine ⟨final, ?_, hifinal⟩
      simpa only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, append, hmid, Option.bind_some] using hfinal

/-- An indexed invariant may track the current iteration's exact addresses and clock boundary. -/
theorem lifetime_loop_invariant (P : SysParams) (env : String → Nat)
    (body : Nat → List SysOp) (invariant : Nat → Lifetimes.Ledger → Prop)
    (state : Lifetimes.Ledger) (hstate : invariant 0 state) (n : Nat)
    (hstep : ∀ i, i < n → ∀ current, invariant i current →
      ∃ next, Lifetimes.run P env (body i) current = some next ∧ invariant (i + 1) next) :
    ∃ final, Lifetimes.run P env ((List.range n).flatMap body) state = some final ∧
      invariant n final :=
  runner_loop_invariant (Lifetimes.run P env) (fun _ ↦ rfl) (Lifetimes.run_append P env)
    body invariant state hstate n hstep

/-- Pending records and routes may depend on the iteration in the same boundary invariant. -/
theorem protocol_loop_invariant (P : SysParams) (env : String → Nat)
    (body : Nat → List SysOp) (invariant : Nat → Protocol.State → Prop)
    (state : Protocol.State) (hstate : invariant 0 state) (n : Nat)
    (hstep : ∀ i, i < n → ∀ current, invariant i current →
      ∃ next, Protocol.run P env (body i) current = some next ∧ invariant (i + 1) next) :
    ∃ final, Protocol.run P env ((List.range n).flatMap body) state = some final ∧
      invariant n final :=
  runner_loop_invariant (Protocol.run P env) (fun _ ↦ rfl) (Protocol.run_append P env)
    body invariant state hstate n hstep

private theorem foldlM_preserves {Index State : Type}
    (transition : State → Index → Option State) (invariant : State → Prop)
    (indices : List Index)
    (hstep : ∀ i ∈ indices, ∀ state, invariant state →
      ∃ next, transition state i = some next ∧ invariant next)
    (state : State) (hstate : invariant state) :
    ∃ final, indices.foldlM transition state = some final ∧ invariant final := by
  induction indices generalizing state with
  | nil => exact ⟨state, rfl, hstate⟩
  | cons i indices ih =>
      obtain ⟨next, hn, hi⟩ := hstep i (by simp) state hstate
      obtain ⟨final, hf, hfinal⟩ :=
        ih (fun j hj ↦ hstep j (by simp [hj])) next hi
      refine ⟨final, ?_, hfinal⟩
      simpa only [List.foldlM_cons, hn, Option.bind_some] using hf

private theorem runner_flatMap_preserves {Index State : Type}
    (runner : List SysOp → State → Option State)
    (empty : ∀ state, runner [] state = some state)
    (append : ∀ a b state, runner (a ++ b) state = (runner a state).bind (runner b))
    (body : Index → List SysOp) (indices : List Index) (invariant : State → Prop)
    (hstep : ∀ i ∈ indices, ∀ state, invariant state →
      ∃ next, runner (body i) state = some next ∧ invariant next)
    (state : State) (hstate : invariant state) :
    ∃ final, runner (indices.flatMap body) state = some final ∧ invariant final := by
  rw [List.flatMap_def, runner_flatten runner empty append]
  apply foldlM_preserves (fun state block ↦ runner block state) invariant _ _ state hstate
  intro block hblock state hstate
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hblock
  exact hstep i hi state hstate

/-- An invariant on complete lifetime states is sufficient for arbitrary indexed chunks. -/
theorem lifetime_flatMap_preserves {Index : Type} (P : SysParams) (env : String → Nat)
    (body : Index → List SysOp) (indices : List Index) (invariant : Lifetimes.Ledger → Prop)
    (hstep : ∀ i ∈ indices, ∀ state, invariant state →
      ∃ next, Lifetimes.run P env (body i) state = some next ∧ invariant next)
    (state : Lifetimes.Ledger) (hstate : invariant state) :
    ∃ final, Lifetimes.run P env (indices.flatMap body) state = some final ∧ invariant final :=
  runner_flatMap_preserves (Lifetimes.run P env) (fun _ ↦ rfl) (Lifetimes.run_append P env)
    body indices invariant hstep state hstate

/-- The analogous rule retains the full protocol state rather than restarting it per chunk. -/
theorem protocol_flatMap_preserves {Index : Type} (P : SysParams) (env : String → Nat)
    (body : Index → List SysOp) (indices : List Index) (invariant : Protocol.State → Prop)
    (hstep : ∀ i ∈ indices, ∀ state, invariant state →
      ∃ next, Protocol.run P env (body i) state = some next ∧ invariant next)
    (state : Protocol.State) (hstate : invariant state) :
    ∃ final, Protocol.run P env (indices.flatMap body) state = some final ∧ invariant final :=
  runner_flatMap_preserves (Protocol.run P env) (fun _ ↦ rfl) (Protocol.run_append P env)
    body indices invariant hstep state hstate

/-- A per-iteration preservation proof handles every trip count, including zero. -/
theorem lifetime_loop_preserves (P : SysParams) (env : String → Nat)
    (body : Nat → List SysOp) (n : Nat) (invariant : Lifetimes.Ledger → Prop)
    (hstep : ∀ i, i < n → ∀ state, invariant state →
      ∃ next, Lifetimes.run P env (body i) state = some next ∧ invariant next)
    (state : Lifetimes.Ledger) (hstate : invariant state) :
    ∃ final, Lifetimes.run P env ((List.range n).flatMap body) state = some final ∧
      invariant final :=
  lifetime_flatMap_preserves P env body (List.range n) invariant
    (fun i hi ↦ hstep i (List.mem_range.mp hi)) state hstate

theorem protocol_loop_preserves (P : SysParams) (env : String → Nat)
    (body : Nat → List SysOp) (n : Nat) (invariant : Protocol.State → Prop)
    (hstep : ∀ i, i < n → ∀ state, invariant state →
      ∃ next, Protocol.run P env (body i) state = some next ∧ invariant next)
    (state : Protocol.State) (hstate : invariant state) :
    ∃ final, Protocol.run P env ((List.range n).flatMap body) state = some final ∧
      invariant final :=
  protocol_flatMap_preserves P env body (List.range n) invariant
    (fun i hi ↦ hstep i (List.mem_range.mp hi)) state hstate

/-- Bounding the retained peak in the invariant bounds every instruction inside every iteration. -/
theorem lifetime_loop_prefix_bound (P : SysParams) (env : String → Nat)
    (body : Nat → List SysOp) (n capacity : Nat) (invariant : Lifetimes.Ledger → Prop)
    (hstep : ∀ i, i < n → ∀ state, invariant state →
      ∃ next, Lifetimes.run P env (body i) state = some next ∧ invariant next)
    (hcapacity : ∀ state, invariant state → state.peak ≤ capacity)
    (state : Lifetimes.Ledger) (hstate : invariant state)
    (hinitial : state.live.length ≤ state.peak) :
    ∃ final, Lifetimes.run P env ((List.range n).flatMap body) state = some final ∧
      invariant final ∧ ∀ before after mid,
        (List.range n).flatMap body = before ++ after →
        Lifetimes.run P env before state = some mid → mid.live.length ≤ capacity := by
  obtain ⟨final, hrun, hfinal⟩ :=
    lifetime_loop_preserves P env body n invariant hstep state hstate
  refine ⟨final, hrun, hfinal, ?_⟩
  intro before after mid hsplit hprefix
  have hwhole := hrun
  rw [hsplit] at hwhole
  exact (Lifetimes.prefix_live_le_final_peak hinitial hprefix hwhole).trans
    (hcapacity final hfinal)

/-- A successful whole run supplies a successful state and bound for every syntactic prefix. -/
theorem lifetime_prefix_exists_bound {P : SysParams} {env : String → Nat}
    {ops : List SysOp} {state final : Lifetimes.Ledger} {capacity : Nat}
    (hrun : Lifetimes.run P env ops state = some final)
    (hinitial : state.live.length ≤ state.peak) (hcapacity : final.peak ≤ capacity)
    (before after : List SysOp) (hsplit : ops = before ++ after) :
    ∃ mid, Lifetimes.run P env before state = some mid ∧ mid.live.length ≤ capacity := by
  rw [hsplit] at hrun
  have hwhole := hrun
  rw [Lifetimes.run_append] at hrun
  obtain ⟨mid, hmid, _⟩ := Option.bind_eq_some_iff.mp hrun
  exact ⟨mid, hmid,
    (Lifetimes.prefix_live_le_final_peak hinitial hmid hwhole).trans hcapacity⟩

/-! A parametric resource witness: arbitrarily many fresh virtual ancillas use one physical slot. -/

private def reuseTiming : SysParams := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
private def reuseEnv : String → Nat := fun _ ↦ 0

def reuseBody (i : Nat) : List SysOp :=
  [ { kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit i)]
      startAt := ⟨.lit (2 * i), .ns⟩ },
    { kind := .releaseAncilla (.lit 1), qubits := [Site.ancAt (.lit i)]
      startAt := ⟨.lit (2 * i + 1), .ns⟩ } ]

def reuseBoundary (n : Nat) : Lifetimes.Ledger :=
  ⟨[], if n = 0 then 0 else 1, 2 * n - 1⟩

/-- One symbolic iteration is checked for any index; no concrete trip count is evaluated. -/
theorem reuse_body_checked (i : Nat) :
    Lifetimes.run reuseTiming reuseEnv (reuseBody i) (reuseBoundary i) =
      some (reuseBoundary (i + 1)) := by
  simp [Lifetimes.run, Lifetimes.step, Lifetimes.validStep, Lifetimes.shapeOK,
    Lifetimes.advance, Lifetimes.available, Lifetimes.allocationKeys, Lifetimes.workspaceKeys,
    Lifetimes.usedKeys, Lifetimes.releasedKeys, Lifetimes.keysOf, Lifetimes.siteKeys,
    Lifetimes.validSites, Lifetimes.unique, reuseBody, reuseBoundary, reuseTiming,
    Site.ancAt, Time.toNs, nexpr_eval, opHoldNsAt, opHoldNs,
    siteKeysAt]
  split <;> omega

/-- The same two-instruction proof certifies any number of sequential allocation/release pairs. -/
theorem reuse_loop_checked (n : Nat) :
    Lifetimes.run reuseTiming reuseEnv ((List.range n).flatMap reuseBody)
      (Lifetimes.initial []) = some (reuseBoundary n) :=
  lifetime_loop_of_steps reuseTiming reuseEnv reuseBody reuseBoundary n
    (fun i _ ↦ reuse_body_checked i)

/-- Its exact retained peak is one for every positive trip count, and zero for no iterations. -/
theorem reuse_loop_peak (n : Nat) :
    (Lifetimes.run reuseTiming reuseEnv ((List.range n).flatMap reuseBody)
      (Lifetimes.initial [])).map Lifetimes.Ledger.peak = some (if n = 0 then 0 else 1) := by
  rw [reuse_loop_checked]
  rfl

/-- Every intermediate allocation fits the single slot, even as virtual addresses keep increasing. -/
theorem reuse_loop_prefix_bound (n : Nat) (before after : List SysOp) (mid : Lifetimes.Ledger)
    (hsplit : (List.range n).flatMap reuseBody = before ++ after)
    (hprefix : Lifetimes.run reuseTiming reuseEnv before (Lifetimes.initial []) = some mid) :
    mid.live.length ≤ 1 := by
  have hwhole := reuse_loop_checked n
  rw [hsplit] at hwhole
  have bound := Lifetimes.prefix_live_le_final_peak
    (Lifetimes.initial_live_le_peak []) hprefix hwhole
  exact bound.trans (by dsimp [reuseBoundary]; split <;> omega)

#verify_clean lifetime_run_flatten
#verify_clean protocol_run_flatten
#verify_clean lifetime_loop_of_steps
#verify_clean protocol_loop_of_steps
#verify_clean lifetime_loop_invariant
#verify_clean protocol_loop_invariant
#verify_clean lifetime_flatMap_preserves
#verify_clean protocol_flatMap_preserves
#verify_clean lifetime_loop_preserves
#verify_clean protocol_loop_preserves
#verify_clean lifetime_loop_prefix_bound
#verify_clean lifetime_prefix_exists_bound
#verify_clean reuse_body_checked
#verify_clean reuse_loop_checked
#verify_clean reuse_loop_peak
#verify_clean reuse_loop_prefix_bound

end FormalRV.QParamSpecSys.Composition
