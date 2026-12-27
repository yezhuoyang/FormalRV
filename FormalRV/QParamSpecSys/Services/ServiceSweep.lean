import FormalRV.QParamSpecSys.Machine.MachineContract
import FormalRV.QParamSpecSys.Core.StableSort
import FormalRV.Core.FoldMax

/-!
# Service sweep against the all-times load

This module defines a service sweep, `run` and `check`, with proofs against the canonical all-times
`load` (`run_sound`, `run_complete`, `check_iff`, `check_windows`). It keeps only active reservations,
preserves repeated occurrences, and removes an interval at its exclusive end. The compact `Claim` inputs
carry the original quantity and duration weights; they do not redefine bandwidth. Empty or reversed
intervals have zero load, including zero-duration release instructions (`nonzero`, `nonzero_load`).
-/
namespace FormalRV.QParamSpecSys.ServiceSweep
open FormalRV.System.SysProg MachineContract
set_option autoImplicit false

structure Claim where
  start : Nat
  finish : Nat
  amount : Nat
  deriving DecidableEq, Repr

abbrev Holding := Nat × Nat

def load (claims : List Claim) (time : Nat) : Nat :=
  (claims.map (fun c ↦ if c.start ≤ time ∧ time < c.finish then c.amount else 0)).sum

def activeLoad (active : List Holding) (time : Nat) : Nat :=
  (active.map (fun h ↦ if time < h.1 then h.2 else 0)).sum

def total (active : List Holding) : Nat := (active.map Prod.snd).sum

def retain (time : Nat) (active : List Holding) : List Holding :=
  active.filter (fun h ↦ decide (time < h.1))

def advance (active : List Holding) (claim : Claim) : List Holding :=
  retain claim.start ((claim.finish, claim.amount) :: active)

def run (capacity : Nat) : List Claim → Nat → List Holding → Bool
  | [], _, active => decide (total active ≤ capacity)
  | claim :: rest, clock, active =>
      decide (total active ≤ capacity) && decide (clock ≤ claim.start) &&
        run capacity rest claim.start (advance active claim)

theorem activeLoad_le (active : List Holding) (time : Nat) :
    activeLoad active time ≤ total active := by
  apply List.sum_le_sum
  intro h _
  split <;> omega

theorem retain_load (active : List Holding) (clock time : Nat) (later : clock ≤ time) :
    activeLoad (retain clock active) time = activeLoad active time := by
  induction active with
  | nil => rfl
  | cons h rest ih =>
      by_cases alive : clock < h.1
      · simp [retain, activeLoad, alive, retain, activeLoad] at ih ⊢
        exact ih
      · have expired : ¬ time < h.1 := by omega
        simpa [retain, activeLoad, alive, expired] using! ih

theorem advance_load (active : List Holding) (claim : Claim) (rest : List Claim)
    (time : Nat) (later : claim.start ≤ time) :
    activeLoad (advance active claim) time + load rest time =
      activeLoad active time + load (claim :: rest) time := by
  rw [advance, retain_load _ _ _ later]
  simp [activeLoad, load, later, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem run_starts (capacity : Nat) (claims : List Claim) (clock : Nat) (active : List Holding)
    (accepted : run capacity claims clock active = true) :
    ∀ claim ∈ claims, clock ≤ claim.start := by
  induction claims generalizing clock active with
  | nil => simp
  | cons claim rest ih =>
      simp only [run, Bool.and_eq_true, decide_eq_true_eq] at accepted
      intro item member
      rcases List.mem_cons.mp member with rfl | member
      · exact accepted.1.2
      · exact accepted.1.2.trans (ih _ _ accepted.2 item member)

theorem run_sound (capacity : Nat) (claims : List Claim) (clock : Nat) (active : List Holding)
    (accepted : run capacity claims clock active = true) (time : Nat) (later : clock ≤ time) :
    activeLoad active time + load claims time ≤ capacity := by
  induction claims generalizing clock active with
  | nil =>
      simpa [load] using! (activeLoad_le active time).trans (of_decide_eq_true accepted)
  | cons claim rest ih =>
      simp only [run, Bool.and_eq_true, decide_eq_true_eq] at accepted
      by_cases started : claim.start ≤ time
      · rw [← advance_load active claim rest time started]
        exact ih _ _ accepted.2 started
      · have tailStarts := run_starts capacity rest claim.start _ accepted.2
        have zero : load (claim :: rest) time = 0 := by
          apply List.sum_eq_zero
          intro value member
          obtain ⟨item, itemIn, rfl⟩ := List.mem_map.mp member
          have afterTime : ¬ item.start ≤ time := by
            rcases List.mem_cons.mp itemIn with rfl | member
            · exact started
            · have bound := tailStarts item member
              omega
          simp [afterTime]
        rw [zero, Nat.add_zero]
        exact (activeLoad_le active time).trans accepted.1.1

theorem activeLoad_eq_total (active : List Holding) (clock : Nat)
    (alive : ∀ h ∈ active, clock < h.1) : activeLoad active clock = total active := by
  unfold activeLoad total
  congr 1
  apply List.map_congr_left
  intro h member
  simp [alive h member]

theorem run_complete (capacity : Nat) (claims : List Claim) (clock : Nat)
    (active : List Holding)
    (ordered : claims.Pairwise (fun a b ↦ a.start ≤ b.start))
    (starts : ∀ claim ∈ claims, clock ≤ claim.start)
    (alive : ∀ h ∈ active, clock < h.1)
    (bounded : ∀ time, clock ≤ time → activeLoad active time + load claims time ≤ capacity) :
    run capacity claims clock active = true := by
  induction claims generalizing clock active with
  | nil =>
      have atClock := bounded clock (Nat.le_refl clock)
      rw [activeLoad_eq_total active clock alive] at atClock
      simpa only [run, load, List.map_nil, List.sum_nil, Nat.add_zero, decide_eq_true_eq]
        using! atClock
  | cons claim rest ih =>
      have headroom : total active ≤ capacity := by
        have atClock := bounded clock (Nat.le_refl clock)
        rw [activeLoad_eq_total active clock alive] at atClock
        omega
      obtain ⟨tailStarts, tailOrder⟩ := List.pairwise_cons.mp ordered
      have nextAlive : ∀ h ∈ advance active claim, claim.start < h.1 := by
        intro h member
        have bound : decide (claim.start < h.1) = true :=
          List.of_mem_filter (p := fun h : Holding ↦ decide (claim.start < h.1))
            (show h ∈ retain claim.start
            ((claim.finish, claim.amount) :: active) from member)
        exact of_decide_eq_true bound
      simp only [run, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨headroom, starts claim (by simp)⟩, ?_⟩
      apply ih claim.start (advance active claim) tailOrder tailStarts nextAlive
      intro time later
      rw [advance_load active claim rest time later]
      exact bounded time ((starts claim (by simp)).trans later)

def sorted (claims : List Claim) : List Claim :=
  StableSort.sort (fun a b ↦ decide (a.start ≤ b.start)) claims

theorem sorted_order (claims : List Claim) :
    (sorted claims).Pairwise (fun a b ↦ a.start ≤ b.start) := by
  have h := List.pairwise_mergeSort
    (le := fun a b : Claim ↦ decide (a.start ≤ b.start))
    (by intros; simp_all only [decide_eq_true_eq]; omega)
    (by intros; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) claims
  simpa only [sorted, StableSort.sort_eq, decide_eq_true_eq] using! h

theorem sorted_load (claims : List Claim) (time : Nat) :
    load (sorted claims) time = load claims time := by
  rw [sorted, StableSort.sort_eq]
  exact ((List.mergeSort_perm claims _).map _).sum_eq

def nonzero (claims : List Claim) : List Claim :=
  claims.filter (fun claim ↦ decide (0 < claim.amount))

theorem nonzero_load (claims : List Claim) (time : Nat) :
    load (nonzero claims) time = load claims time := by
  induction claims with
  | nil => rfl
  | cons claim rest ih =>
      by_cases positive : 0 < claim.amount
      · simpa [nonzero, load, positive] using! congrArg
          ((if claim.start ≤ time ∧ time < claim.finish then claim.amount else 0) + ·) ih
      · have zero : claim.amount = 0 := by omega
        simpa [nonzero, load, positive, zero] using! ih

def check (capacity : Nat) (claims : List Claim) : Bool :=
  let relevant := nonzero claims
  run capacity relevant 0 [] || run capacity (sorted relevant) 0 []

/-- Acceptance is equivalent to the original all-times bound, in both directions. -/
theorem check_iff (capacity : Nat) (claims : List Claim) :
    check capacity claims = true ↔ ∀ time, load claims time ≤ capacity := by
  constructor
  · intro accepted time
    simp only [check, Bool.or_eq_true] at accepted
    rcases accepted with original | ordered
    · simpa only [activeLoad, List.map_nil, List.sum_nil, Nat.zero_add, nonzero_load] using!
        run_sound capacity (nonzero claims) 0 [] original time (Nat.zero_le time)
    · simpa only [activeLoad, List.map_nil, List.sum_nil, Nat.zero_add, sorted_load,
        nonzero_load] using!
        run_sound capacity (sorted (nonzero claims)) 0 [] ordered time (Nat.zero_le time)
  · intro bounded
    simp only [check, Bool.or_eq_true]
    right
    apply run_complete capacity (sorted (nonzero claims)) 0 [] (sorted_order (nonzero claims))
    · intros; exact Nat.zero_le _
    · simp
    · intro time _
      simpa only [activeLoad, List.map_nil, List.sum_nil, Nat.zero_add, sorted_load,
        nonzero_load] using! bounded time

def windows (weight : SysOp → Nat) (items : List Window) : List Claim :=
  items.map (fun item ↦ ⟨item.1, item.2.1, weight item.2.2⟩)

theorem windows_load (weight : SysOp → Nat) (items : List Window) (time : Nat) :
    load (windows weight items) time = Laws.loadAt weight items time := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      by_cases active : item.1 ≤ time ∧ time < item.2.1
      · simp [windows, load, Laws.loadAt, Laws.covers, active] at ih ⊢
        exact ih
      · have no : Laws.covers time item = false := by
          simp only [Laws.covers, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          omega
        simpa [windows, load, Laws.loadAt, active, no] using! ih

/-- The accelerated check computes exactly the established semantic peak comparison. -/
theorem check_windows (capacity : Nat) (weight : SysOp → Nat) (items : List Window) :
    check capacity (windows weight items) = decide (Laws.peakSpec weight items ≤ capacity) := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, decide_eq_true_eq]
  simp only [windows_load]
  constructor
  · intro bounded
    apply FormalRV.Core.foldl_max_le id _ 0 capacity (Nat.zero_le _)
    intro value member
    obtain ⟨item, _, rfl⟩ := List.mem_map.mp member
    exact bounded item.1
  · intro bounded time
    exact (Laws.loadAt_le_peakSpec weight items time).trans bounded

#verify_clean run_sound
#verify_clean run_complete
#verify_clean check_iff
#verify_clean check_windows
end FormalRV.QParamSpecSys.ServiceSweep
