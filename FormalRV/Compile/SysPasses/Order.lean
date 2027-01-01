import Mathlib.Data.List.Pairwise
import Mathlib.Order.Basic

/-!
# Dependences keep program order in time (checker C6, dependences)

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.8.  OCaml: `Scope_order.c6_order`.

The checker walks a scope's operations in program order with, per cell (a qubit, or a record
bit), the latest end of the earlier writes and the latest end of the earlier reads.  An
operation must start no earlier than the latest write end of every cell it touches, and, when it
writes the cell, no earlier than the latest read end too.  (The OCaml keeps every end that no
other end provably follows, since symbolic ends are not totally ordered; at one parameter point
their maximum is what is compared, which is this model.)

`check_sound`: a sequence the checker accepts has every dependent pair, earlier `a` and later
`b` (a common cell, one of them writing), ordered in time: `a` ends before `b` starts.
`start_le_of_check` is the hypothesis `Reorder.run_time_order` asks for.
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Order

variable {C : Type} [DecidableEq C]

/-- An operation: start, duration, and the cells it touches (`true`: writes). -/
structure Ev (C : Type) where
  start : ℕ
  dur : ℕ
  acc : List (C × Bool)

/-- When an operation ends. -/
def Ev.fin (a : Ev C) : ℕ := a.start + a.dur

/-- Two operations depend on each other: a common cell, one of them writing it. -/
def Dep (a b : Ev C) : Prop :=
  ∃ c wa wb, (c, wa) ∈ a.acc ∧ (c, wb) ∈ b.acc ∧ (wa = true ∨ wb = true)

/-- Per cell: the latest end of the earlier writes, and of the earlier reads. -/
abbrev St (C : Type) := C → ℕ × ℕ

/-- The checker's condition on the next operation. -/
def Ok (st : St C) (b : Ev C) : Prop :=
  ∀ c w, (c, w) ∈ b.acc → (st c).1 ≤ b.start ∧ (w = true → (st c).2 ≤ b.start)

/-- The state after an operation: its end raises the latest ends of the cells it touches. -/
def upd (st : St C) (b : Ev C) : St C := fun c =>
  ( if (c, true) ∈ b.acc then max (st c).1 b.fin else (st c).1
  , if (c, false) ∈ b.acc then max (st c).2 b.fin else (st c).2 )

/-- The checker over a sequence in program order. -/
def Check : St C → List (Ev C) → Prop
  | _, [] => True
  | st, b :: bs => Ok st b ∧ Check (upd st b) bs

/-- The state covers the earlier operations: each one's end is at most the latest end the
state records for each cell it touches, by kind of access. -/
def Covers (st : St C) (pre : List (Ev C)) : Prop :=
  ∀ a ∈ pre, ∀ c w, (c, w) ∈ a.acc → a.fin ≤ (if w then (st c).1 else (st c).2)

theorem covers_upd (st : St C) (pre : List (Ev C)) (b : Ev C) (h : Covers st pre) :
    Covers (upd st b) (pre ++ [b]) := by
  intro a ha c w hw
  simp only [List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · have := h a ha c w hw
    cases w <;> simp only [upd] <;> split_ifs <;> simp_all <;> omega
  · cases w <;> simp only [upd, hw, ite_true, Bool.false_eq_true, ite_false] <;>
      exact Nat.le_max_right _ _

/-- The checker's verdict, from a state that covers the operations before the sequence. -/
theorem check_sound_from (st : St C) (pre : List (Ev C)) (hcov : Covers st pre) :
    ∀ (l : List (Ev C)), Check st l →
      (∀ a ∈ pre, ∀ b ∈ l, Dep a b → a.fin ≤ b.start) ∧
      l.Pairwise (fun a b => Dep a b → a.fin ≤ b.start) := by
  intro l
  induction l generalizing st pre with
  | nil => intro _; simp
  | cons b bs ih =>
      rintro ⟨hok, hrest⟩
      -- every earlier operation that `b` depends on ends before `b` starts
      have hb : ∀ a ∈ pre, Dep a b → a.fin ≤ b.start := by
        rintro a ha ⟨c, wa, wb, hca, hcb, hw⟩
        have hcov' := hcov a ha c wa hca
        have hk := hok c wb hcb
        cases wa
        · have hwb : wb = true := by simpa using hw
          have := hk.2 hwb
          simp only [Bool.false_eq_true, ite_false] at hcov'
          omega
        · have := hk.1
          simp only [ite_true] at hcov'
          omega
      obtain ⟨h1, h2⟩ := ih (upd st b) (pre ++ [b]) (covers_upd st pre b hcov) hrest
      refine ⟨?_, ?_⟩
      · intro a ha b' hb'
        simp only [List.mem_cons] at hb'
        rcases hb' with rfl | hb'
        · exact hb a ha
        · exact h1 a (List.mem_append_left _ ha) b' hb'
      · exact List.Pairwise.cons (fun b' hb' => h1 b (by simp) b' hb') h2

/-- A sequence the checker accepts (from the empty state) has every dependent pair ordered in
time: the earlier ends before the later starts. -/
theorem check_sound (l : List (Ev C)) (h : Check (fun _ => (0, 0)) l) :
    l.Pairwise (fun a b => Dep a b → a.fin ≤ b.start) :=
  (check_sound_from (fun _ => (0, 0)) [] (by simp [Covers]) l h).2

/-- What `Reorder.run_time_order` asks of the schedule: dependent operations start in program
order. -/
theorem start_le_of_check (l : List (Ev C)) (h : Check (fun _ => (0, 0)) l) :
    l.Pairwise (fun a b => Dep a b → a.start ≤ b.start) :=
  (check_sound l h).imp (fun hab hd => by have := hab hd; simp only [Ev.fin] at this; omega)

end FormalRV.Compile.SysPasses.Order
