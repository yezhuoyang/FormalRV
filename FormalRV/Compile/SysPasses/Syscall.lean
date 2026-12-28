import Mathlib.Data.Finset.Basic

/-!
# The system-call judgement `⊢wc` of the staged `.qec → .sysprog` compiler

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.4.  OCaml: `compiler/lib/qec_to_sys/sysc_syscall.ml`
(the pass that inserts the calls) and `compiler/lib/qec_to_sys/sysc_check.ml` (`syscalls`, the
checker this module states and proves sound).

Obligation 4 of the compilation: *system calls are injected, and injected correctly*.

* every two-qubit gate is licensed by a `route` covering both operands that is still live: no
  later route, request or release touching that route's qubits intervened;
* every ancilla qubit is used only between the `request_ancilla` that brings its group online
  and the `release_ancilla` that retires it;
* a group is requested once and released once, and every group a unit requests is released
  before the unit ends (no leak).

The program is the pass's output over *named* virtual groups (VSC), before any index is chosen,
so the judgement needs no arithmetic.  Loop trip counts are parameters and guards are runtime
records, so a program denotes a *set* of traces (`Runs`).  The dynamic property is a fold of
`step` over a trace, the rules behind the resource VM's refusals `USE_BEFORE_ALLOCATION` and
`ANCILLA_LEAK`, and the rule that a gate needs a route.  A gate names the route that licenses it; the checker
knows it (the route most recently issued over both operands), and a gate licensed by *some*
live route is all the VM asks.  States are finite sets, so operations that do not interfere
commute exactly (`SysPasses.SyscallOrder`).

The static checker `check` walks the program once.  Loop and guard bodies are checked from an
empty route set, which is sound because more live routes never make a trace fail (`step_mono`).

Main result: `check_runs` — if `check` accepts a program, every run of it succeeds from any
state that dominates the checker's, and ends dominating the checker's final state (in particular
with the same live groups: a unit that starts and ends with none leaks none,
`check_unit_no_leak`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Syscall

/-- A qubit name.  `data k` is a qubit the unit does not own (the data register, or an encoded
block a caller owns): it is always usable.  `grp g k` is element `k` of the unit's group `g`. -/
inductive Qubit where
  | data (k : ℕ)
  | grp (g : ℕ) (k : ℕ)
  deriving DecidableEq, Repr

/-- The operations of VSC, as far as the judgement sees them. -/
inductive Op where
  | req (g : ℕ)
  | rel (g : ℕ)
  | route (qs : List Qubit)
  /-- a two-qubit gate on `a b`, licensed by the route `r` -/
  | gate2 (a b : Qubit) (r : List Qubit)
  /-- any other operation acting on qubits: a one-qubit gate, a measurement, a frame update -/
  | use (qs : List Qubit)
  /-- a factory request: its output qubits must be usable; it acquires workspace group `w` -/
  | magic (out : List Qubit) (w : ℕ)
  /-- an operation on records only: decode, parity -/
  | classical
  /-- a call: every group whose qubits the callee receives must be live; routes end -/
  | call (reads : List ℕ)
  deriving DecidableEq, Repr

inductive Prog where
  | skip
  | op (o : Op)
  | seq (a b : Prog)
  /-- a loop: its trip count is a parameter -/
  | loop (body : Prog)
  /-- a runtime guard: the body runs or it does not -/
  | guard (body : Prog)
  deriving Repr

/-- The traces of a program, over every trip count and every guard outcome. -/
inductive Runs : Prog → List Op → Prop where
  | skip : Runs .skip []
  | op (o : Op) : Runs (.op o) [o]
  | seq {a b : Prog} {ta tb : List Op} : Runs a ta → Runs b tb → Runs (.seq a b) (ta ++ tb)
  | loopNil {body : Prog} : Runs (.loop body) []
  | loopCons {body : Prog} {t ts : List Op} :
      Runs body t → Runs (.loop body) ts → Runs (.loop body) (t ++ ts)
  | guardSkip {body : Prog} : Runs (.guard body) []
  | guardRun {body : Prog} {t : List Op} : Runs body t → Runs (.guard body) t

/-- The state the judgement tracks: the live groups and the live routes. -/
structure St where
  live : Finset ℕ
  routes : Finset (List Qubit)
  deriving DecidableEq

/-- The group a qubit belongs to, if the unit owns it. -/
def owner : Qubit → Option ℕ
  | .data _ => none
  | .grp g _ => some g

/-- A qubit is usable when it is not the unit's, or its group is live. -/
def Usable (live : Finset ℕ) (q : Qubit) : Prop := ∀ g, owner q = some g → g ∈ live

theorem usable_data (live : Finset ℕ) (k : ℕ) : Usable live (.data k) := by
  intro g h; simp [owner] at h

theorem usable_grp (live : Finset ℕ) (g k : ℕ) : Usable live (.grp g k) ↔ g ∈ live := by
  constructor
  · intro h; exact h g rfl
  · intro h g' hg; simp only [owner, Option.some.injEq] at hg; subst hg; exact h

/-- Computable (kernel-reducible) decision: no rewriting inside the computation. -/
instance (live : Finset ℕ) : (q : Qubit) → Decidable (Usable live q)
  | .data k => isTrue (usable_data live k)
  | .grp g k => decidable_of_iff (g ∈ live) (usable_grp live g k).symm

/-- A route meets a set of qubits. -/
def Meets (r qs : List Qubit) : Prop := ∃ q ∈ r, q ∈ qs

instance (r qs : List Qubit) : Decidable (Meets r qs) := by unfold Meets; infer_instance

/-- A route touches group `g`. -/
def TouchesGroup (r : List Qubit) (g : ℕ) : Prop := ∃ q ∈ r, owner q = some g

instance (r : List Qubit) (g : ℕ) : Decidable (TouchesGroup r g) := by
  unfold TouchesGroup; infer_instance

/-- Routes survive only if they meet none of the given qubits. -/
def keepRoutes (rs : Finset (List Qubit)) (qs : List Qubit) : Finset (List Qubit) :=
  rs.filter (fun r => ¬ Meets r qs)

/-- Routes survive a request or release of `g` only if they touch no qubit of `g`. -/
def keepGroup (rs : Finset (List Qubit)) (g : ℕ) : Finset (List Qubit) :=
  rs.filter (fun r => ¬ TouchesGroup r g)

/-- One operation, as the machine checks it. -/
def step (s : St) : Op → Option St
  | .req g => if g ∈ s.live then none else some ⟨insert g s.live, keepGroup s.routes g⟩
  | .rel g => if g ∈ s.live then some ⟨s.live.erase g, keepGroup s.routes g⟩ else none
  | .route qs =>
      if ∀ q ∈ qs, Usable s.live q then some ⟨s.live, insert qs (keepRoutes s.routes qs)⟩ else none
  | .gate2 a b r =>
      if Usable s.live a ∧ Usable s.live b ∧ r ∈ s.routes ∧ a ∈ r ∧ b ∈ r then some s else none
  | .use qs => if ∀ q ∈ qs, Usable s.live q then some s else none
  | .magic out w =>
      if (∀ q ∈ out, Usable s.live q) ∧ w ∉ s.live
      then some ⟨insert w s.live, keepGroup s.routes w⟩ else none
  | .classical => some s
  | .call reads => if ∀ g ∈ reads, g ∈ s.live then some ⟨s.live, ∅⟩ else none

/-- The dynamic property: the trace runs to completion from `s`. -/
def run (s : St) : List Op → Option St
  | [] => some s
  | o :: os => (step s o).bind (fun s' => run s' os)

theorem run_append (s : St) (a b : List Op) :
    run s (a ++ b) = (run s a).bind (fun s' => run s' b) := by
  induction a generalizing s with
  | nil => simp [run]
  | cons o os ih =>
      simp only [List.cons_append, run]
      cases step s o <;> simp [ih]

/-- The static judgement: the checker `C4` (`Sysc_check.syscalls`). -/
def check (s : St) : Prog → Option St
  | .skip => some s
  | .op o => step s o
  | .seq a b => (check s a).bind (fun s' => check s' b)
  | .loop body =>
      match check ⟨s.live, ∅⟩ body with
      | some s' => if s'.live = s.live then some ⟨s.live, ∅⟩ else none
      | none => none
  | .guard body =>
      match check ⟨s.live, ∅⟩ body with
      | some s' => if s'.live = s.live then some ⟨s.live, ∅⟩ else none
      | none => none

/-- The loop rule reads only the live groups of its start state. -/
theorem check_loop_live (s : St) (body : Prog) :
    check s (.loop body) = check ⟨s.live, ∅⟩ (.loop body) := rfl

/-- `s ≤ t`: the same live groups, and every route of `s` is a route of `t`. -/
def Le (s t : St) : Prop := s.live = t.live ∧ s.routes ⊆ t.routes

theorem keepRoutes_mono {rs ts : Finset (List Qubit)} (qs : List Qubit) (h : rs ⊆ ts) :
    keepRoutes rs qs ⊆ keepRoutes ts qs := Finset.filter_subset_filter _ h

theorem keepGroup_mono {rs ts : Finset (List Qubit)} (g : ℕ) (h : rs ⊆ ts) :
    keepGroup rs g ⊆ keepGroup ts g := Finset.filter_subset_filter _ h

/-- More live routes never make an operation fail, and the order is kept. -/
theorem step_mono {s t : St} (hle : Le s t) (o : Op) {s' : St} (h : step s o = some s') :
    ∃ t', step t o = some t' ∧ Le s' t' := by
  obtain ⟨hl, hr⟩ := hle
  cases o with
  | req g =>
      simp only [step] at h ⊢
      rw [← hl]
      split at h
      · exact absurd h (by simp)
      · rename_i hc
        rw [ite_eq_right hc]
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨_, rfl, ⟨rfl, keepGroup_mono g hr⟩⟩
  | rel g =>
      simp only [step] at h ⊢
      rw [← hl]
      split at h
      · rename_i hc
        rw [ite_eq_left hc]
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨_, rfl, ⟨rfl, keepGroup_mono g hr⟩⟩
      · exact absurd h (by simp)
  | route qs =>
      simp only [step] at h ⊢
      rw [← hl]
      split at h
      · rename_i hc
        rw [ite_eq_left hc]
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨_, rfl, ⟨rfl, Finset.insert_subset_insert _ (keepRoutes_mono qs hr)⟩⟩
      · exact absurd h (by simp)
  | gate2 a b r =>
      simp only [step] at h ⊢
      rw [← hl]
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        subst h
        rw [ite_eq_left ⟨hc.1, hc.2.1, hr hc.2.2.1, hc.2.2.2⟩]
        exact ⟨t, rfl, ⟨hl, hr⟩⟩
      · exact absurd h (by simp)
  | use qs =>
      simp only [step] at h ⊢
      rw [← hl]
      split at h
      · rename_i hc
        rw [ite_eq_left hc]
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨t, rfl, ⟨hl, hr⟩⟩
      · exact absurd h (by simp)
  | magic out w =>
      simp only [step] at h ⊢
      rw [← hl]
      split at h
      · rename_i hc
        rw [ite_eq_left hc]
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨_, rfl, ⟨rfl, keepGroup_mono w hr⟩⟩
      · exact absurd h (by simp)
  | classical =>
      simp only [step, Option.some.injEq] at h ⊢
      subst h
      exact ⟨t, rfl, ⟨hl, hr⟩⟩
  | call reads =>
      simp only [step] at h ⊢
      rw [← hl]
      split at h
      · rename_i hc
        rw [ite_eq_left hc]
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨_, rfl, ⟨rfl, Finset.empty_subset _⟩⟩
      · exact absurd h (by simp)

theorem run_mono {s t : St} (hle : Le s t) (tr : List Op) {s' : St} (h : run s tr = some s') :
    ∃ t', run t tr = some t' ∧ Le s' t' := by
  induction tr generalizing s t with
  | nil => simp only [run, Option.some.injEq] at h ⊢; subst h; exact ⟨t, rfl, hle⟩
  | cons o os ih =>
      simp only [run] at h ⊢
      cases hs : step s o with
      | none => rw [hs] at h; simp at h
      | some s1 =>
          rw [hs] at h
          obtain ⟨t1, ht1, hle1⟩ := step_mono hle o hs
          rw [ht1]
          exact ih hle1 h

/-- Soundness of the checker: every run of an accepted program succeeds from any state that
dominates the checker's start state, and ends dominating the checker's end state. -/
theorem check_runs {p : Prog} {tr : List Op} (hrun : Runs p tr) :
    ∀ {s t s' : St}, Le s t → check s p = some s' → ∃ t', run t tr = some t' ∧ Le s' t' := by
  induction hrun with
  | skip =>
      intro s t s' hle h
      simp only [check, Option.some.injEq] at h; subst h
      exact ⟨t, rfl, hle⟩
  | op o =>
      intro s t s' hle h
      simp only [check] at h
      obtain ⟨t', ht, hl⟩ := step_mono hle o h
      exact ⟨t', by simp [run, ht], hl⟩
  | seq ha hb iha ihb =>
      intro s t s' hle h
      simp only [check] at h
      cases hs1 : check s _ with
      | none => rw [hs1] at h; simp at h
      | some s1 =>
          rw [hs1] at h
          simp only [Option.bind_some] at h
          obtain ⟨t1, ht1, hle1⟩ := iha hle hs1
          obtain ⟨t2, ht2, hle2⟩ := ihb hle1 h
          exact ⟨t2, by rw [run_append, ht1]; simpa using ht2, hle2⟩
  | loopNil =>
      intro s t s' hle h
      simp only [check] at h
      split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h
          exact ⟨t, rfl, ⟨hle.1, Finset.empty_subset _⟩⟩
        · simp at h
      · simp at h
  | @loopCons body t0 ts hb hl ihb ihl =>
      intro s t s' hle h
      have hcheck : check ⟨s.live, ∅⟩ (.loop body) = some s' := by
        rw [← check_loop_live]; exact h
      simp only [check] at h
      split at h
      · rename_i s1 hs1
        split at h
        · rename_i hlive
          simp only [Option.some.injEq] at h; subst h
          have hle0 : Le ⟨s.live, ∅⟩ t := ⟨hle.1, Finset.empty_subset _⟩
          obtain ⟨t1, ht1, hle1⟩ := ihb hle0 hs1
          have hle1' : Le ⟨s.live, ∅⟩ t1 := ⟨by rw [← hle1.1, hlive], Finset.empty_subset _⟩
          obtain ⟨t2, ht2, hle2⟩ := ihl hle1' hcheck
          exact ⟨t2, by rw [run_append, ht1]; simpa using ht2, hle2⟩
        · simp at h
      · simp at h
  | guardSkip =>
      intro s t s' hle h
      simp only [check] at h
      split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h
          exact ⟨t, rfl, ⟨hle.1, Finset.empty_subset _⟩⟩
        · simp at h
      · simp at h
  | guardRun hb ihb =>
      intro s t s' hle h
      simp only [check] at h
      split at h
      · rename_i s1 hs1
        split at h
        · rename_i hlive
          simp only [Option.some.injEq] at h; subst h
          have hle0 : Le ⟨s.live, ∅⟩ t := ⟨hle.1, Finset.empty_subset _⟩
          obtain ⟨t1, ht1, hle1⟩ := ihb hle0 hs1
          exact ⟨t1, ht1, ⟨by rw [← hle1.1, hlive], Finset.empty_subset _⟩⟩
        · simp at h
      · simp at h

/-- A unit accepted from the empty state leaks nothing: every run ends with no live group. -/
theorem check_unit_no_leak {p : Prog} {tr : List Op} (hrun : Runs p tr) {s' : St}
    (h : check ⟨∅, ∅⟩ p = some s') (hempty : s'.live = ∅) :
    ∃ t', run ⟨∅, ∅⟩ tr = some t' ∧ t'.live = ∅ := by
  obtain ⟨t', ht, hle⟩ := check_runs hrun ⟨rfl, Finset.Subset.refl _⟩ h
  exact ⟨t', ht, by rw [← hle.1, hempty]⟩

end FormalRV.Compile.SysPasses.Syscall
