import Mathlib.Data.List.Perm.Basic

/-!
# A pass that keeps a unit's operations (checkers K4, K5, K6)

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.8.  OCaml:
`compiler/lib/qec_to_sys/keep/sysc_keep.ml`.

K6 compares a unit before P6 (the allocated program) with the unit P6 emits (the listing),
scope by scope: the operations of a scope as a multiset, and its loops and guards in order,
with equal trip counts and conditions.  This module states that judgement on a small model of
a unit at one parameter point (loops have a number of trips, guards a truth value) and proves
`keeps_ops`: two units related by it execute the same operation instances, up to order.
The order is the scheduler's business; C6 and `Reorder` take it from there.

K4 is the special case where one side has extra system calls, which the comparison erases
first; K5 is the case where the operations are compared through a renaming of addresses,
which the comparison applies first.
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Keep

/-- A unit at one parameter point: operations, sequences, loops with their trip counts, and
guards with their outcomes. -/
inductive Prog (α : Type) where
  | op (a : α)
  | seq (ps : List (Prog α))
  | loop (trips : ℕ) (body : Prog α)
  | guard (taken : Bool) (body : Prog α)

variable {α : Type}

mutual
/-- The operation instances an execution of the program runs, in program order. -/
def run : Prog α → List α
  | .op a => [a]
  | .seq ps => runs ps
  | .loop n b => (List.replicate n (run b)).flatten
  | .guard t b => if t then run b else []

def runs : List (Prog α) → List α
  | [] => []
  | p :: ps => run p ++ runs ps
end

/-- The operations of a sequence, and its control statements in order. -/
def opsOf : List (Prog α) → List α
  | [] => []
  | .op a :: ps => a :: opsOf ps
  | _ :: ps => opsOf ps

def ctrlsOf : List (Prog α) → List (Prog α)
  | [] => []
  | .op _ :: ps => ctrlsOf ps
  | p :: ps => p :: ctrlsOf ps

mutual
/-- The judgement K6 checks: in every scope the same operations (as a multiset) and the same
control statements in order, each pair related again. -/
inductive Keeps : Prog α → Prog α → Prop
  | op (a : α) : Keeps (.op a) (.op a)
  | seq {ps qs : List (Prog α)} (hops : (opsOf ps).Perm (opsOf qs))
      (hctrl : KeepsList (ctrlsOf ps) (ctrlsOf qs))
      (hnoseq : ∀ p ∈ ps, ∀ l, p ≠ .seq l) (hnoseq' : ∀ q ∈ qs, ∀ l, q ≠ .seq l) :
      Keeps (.seq ps) (.seq qs)
  | loop {p q : Prog α} (n : ℕ) (h : Keeps p q) : Keeps (.loop n p) (.loop n q)
  | guard {p q : Prog α} (t : Bool) (h : Keeps p q) : Keeps (.guard t p) (.guard t q)

/-- Control statements related pairwise, in order. -/
inductive KeepsList : List (Prog α) → List (Prog α) → Prop
  | nil : KeepsList [] []
  | cons {p q : Prog α} {ps qs : List (Prog α)} (h : Keeps p q) (t : KeepsList ps qs) :
      KeepsList (p :: ps) (q :: qs)
end

/-- A sequence runs its operations and its control statements, in some interleaving. -/
theorem runs_perm (ps : List (Prog α)) (hnoseq : ∀ p ∈ ps, ∀ l, p ≠ .seq l) :
    (runs ps).Perm (opsOf ps ++ runs (ctrlsOf ps)) := by
  induction ps with
  | nil => simp [runs, opsOf, ctrlsOf]
  | cons p ps ih =>
      have ih := ih (fun q hq => hnoseq q (List.mem_cons_of_mem _ hq))
      cases p with
      | op a =>
          simp only [runs, run, opsOf, ctrlsOf, List.cons_append]
          exact List.Perm.cons a ih
      | seq l => exact absurd rfl (hnoseq _ List.mem_cons_self l)
      | loop n b =>
          simp only [runs, opsOf, ctrlsOf]
          exact (List.Perm.append_left _ ih).trans (List.perm_append_comm_assoc _ _ _)
      | guard t b =>
          simp only [runs, opsOf, ctrlsOf]
          exact (List.Perm.append_left _ ih).trans (List.perm_append_comm_assoc _ _ _)

mutual
/-- Two units the judgement relates run the same operation instances, up to order. -/
theorem keeps_ops : {p q : Prog α} → Keeps p q → (run p).Perm (run q)
  | _, _, .op _ => List.Perm.refl _
  | _, _, .seq (ps := ps) (qs := qs) hops hctrl hnoseq hnoseq' => by
      simp only [run]
      exact (runs_perm ps hnoseq).trans
        ((List.Perm.append hops (keepsList_runs hctrl)).trans (runs_perm qs hnoseq').symm)
  | _, _, .loop n h => by
      simp only [run]
      have ih := keeps_ops h
      induction n with
      | zero => simp
      | succ n ihn =>
          simp only [List.replicate_succ, List.flatten_cons]
          exact List.Perm.append ih ihn
  | _, _, .guard t h => by
      have ih := keeps_ops h
      cases t <;> simp [run, ih]

theorem keepsList_runs : {ps qs : List (Prog α)} → KeepsList ps qs → (runs ps).Perm (runs qs)
  | _, _, .nil => List.Perm.refl _
  | _, _, .cons h t => List.Perm.append (keeps_ops h) (keepsList_runs t)
end

end FormalRV.Compile.SysPasses.Keep
