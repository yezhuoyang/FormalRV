import FormalRV.QParamSpecSys.Certificate.ScheduledResources

/-!
# Whole-call service contracts

This module defines whole-call service contracts that refine the canonical primitive machine
checker. A callee proves its own `Profile` once (`check`, `check_load_bound`, `CertifiedGroup`).
Caller admission adds full-window `Reservation`s, including unused portions of a call, and must
account for every operation exactly once (`grouped_load_bound`, `admitted_load_bound`,
`machine_check_of_reservations`, `check_of_child_reservations`, `compose`). No instruction weights
are redefined. Quantum ownership, private storage and source-call binding are separate obligations.
-/
namespace FormalRV.QParamSpecSys.GadgetServices
open FormalRV.System.SysProg MachineContract

structure Profile where
  gates : Nat
  factories : Nat
  decoders : Nat
  classicalBitsPerUs : Nat
  routingQubitsPerUs : Nat
  ancillaQubitsPerUs : Nat
  deriving DecidableEq, Repr

def Profile.capacity (profile : Profile) : Axis → Nat
  | .gates => profile.gates
  | .factories => profile.factories
  | .decoders => profile.decoders
  | .classical => profile.classicalBitsPerUs
  | .routing => profile.routingQubitsPerUs
  | .ancilla => profile.ancillaQubitsPerUs

structure Reservation where
  startNs : Nat
  finishNs : Nat
  profile : Profile
  deriving DecidableEq, Repr

def Reservation.load (reservation : Reservation) (axis : Axis) (time : Nat) : Nat :=
  if reservation.startNs ≤ time ∧ time < reservation.finishNs then
    reservation.profile.capacity axis else 0

/-- Finite verification of a declared profile using the existing all-times peak specification. -/
def check (timing : SysParams) (env : String → Nat) (extra : Axis → SysOp → Nat)
    (reservation : Reservation) (ops : List SysOp) : Bool :=
  decide (reservation.startNs ≤ reservation.finishNs) &&
  (traceWindows timing env ops).all (fun window ↦ decide
    (reservation.startNs ≤ window.1 ∧ window.2.1 ≤ reservation.finishNs)) &&
  Axis.all.all (fun axis ↦ decide (Laws.peakSpec (weight timing env axis (extra := extra))
    (traceWindows timing env ops) ≤ reservation.profile.capacity axis))

theorem check_load_bound {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} {reservation : Reservation} {ops : List SysOp}
    (accepted : check timing env extra reservation ops = true) (axis : Axis) (time : Nat) :
    Laws.loadAt (weight timing env axis (extra := extra)) (traceWindows timing env ops) time ≤
      reservation.load axis time := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at accepted
  unfold Reservation.load
  split
  · exact (Laws.loadAt_le_peakSpec _ _ _).trans (accepted.2 axis axis.mem_all)
  · rename_i outside
    have empty : (traceWindows timing env ops).filter (Laws.covers time) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro window member
      have bounds := accepted.1.2 window member
      intro active
      simp only [Laws.covers, Bool.and_eq_true, decide_eq_true_eq] at active
      omega
    simp [Laws.loadAt, empty]

structure CertifiedGroup (timing : SysParams) (env : String → Nat)
    (extra : Axis → SysOp → Nat) where
  reservation : Reservation
  ops : List SysOp
  accepted : check timing env extra reservation ops = true

def load {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}
    (groups : List (CertifiedGroup timing env extra)) (axis : Axis) (time : Nat) : Nat :=
  (groups.map (fun group ↦ group.reservation.load axis time)).sum

theorem load_append (timing : SysParams) (env : String → Nat) (w : SysOp → Nat)
    (left right : List SysOp) (time : Nat) :
    Laws.loadAt w (traceWindows timing env (left ++ right)) time =
      Laws.loadAt w (traceWindows timing env left) time +
      Laws.loadAt w (traceWindows timing env right) time := by
  simp [traceWindows, Laws.loadAt, List.filter_append, List.sum_append]

/-- Disjoint time intervals are unnecessary: summed profiles determine allowed overlap. -/
theorem grouped_load_bound {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (groups : List (CertifiedGroup timing env extra))
    (axis : Axis) (time : Nat) :
    Laws.loadAt (weight timing env axis (extra := extra))
      (traceWindows timing env (groups.flatMap CertifiedGroup.ops)) time ≤
      load groups axis time := by
  induction groups with
  | nil => simp [load, traceWindows, Laws.loadAt]
  | cons group groups ih =>
    simp only [List.flatMap_cons, load_append, load, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (check_load_bound group.accepted axis time) ih

/-- An exact occurrence permutation connects modular service proofs to the real execution. -/
theorem admitted_load_bound {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (groups : List (CertifiedGroup timing env extra))
    {ops : List SysOp} (accounted : ops.Perm (groups.flatMap CertifiedGroup.ops))
    (supply : Supply) (reserved : ∀ axis time, load groups axis time ≤ capacity supply axis)
    (axis : Axis) (time : Nat) :
    Laws.loadAt (weight timing env axis (extra := extra)) (traceWindows timing env ops) time ≤
      capacity supply axis := by
  rw [ScheduledResources.loadAt_permutation timing env _ accounted time]
  exact (grouped_load_bound groups axis time).trans (reserved axis time)

private theorem fold_max_bound (xs : List Nat) (seed bound : Nat)
    (initial : seed ≤ bound) (members : ∀ x ∈ xs, x ≤ bound) : xs.foldl max seed ≤ bound := by
  induction xs generalizing seed with
  | nil => exact initial
  | cons x xs ih =>
    exact ih (max seed x) (max_le initial (members x (by simp)))
      (fun value member ↦ members value (by simp [member]))

/-- Full reservations establish the same canonical machine check used by primitive certificates.
The qubit peak and instruction timing validity remain explicit, independently proved premises. -/
theorem machine_check_of_reservations {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (groups : List (CertifiedGroup timing env extra))
    {ops : List SysOp} (accounted : ops.Perm (groups.flatMap CertifiedGroup.ops))
    (supply : Supply) (reserved : ∀ axis time, load groups axis time ≤ capacity supply axis)
    (qubitPeak : Nat) (qubits : qubitPeak ≤ supply.qubits)
    (durations : ops.all (timed timing env) = true) :
    MachineContract.check timing env supply qubitPeak ops extra = true := by
  simp only [MachineContract.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨List.all_eq_true.mp durations, qubits⟩, ?_⟩
  intro axis _
  apply fold_max_bound _ 0 _ (Nat.zero_le _)
  intro value member
  obtain ⟨window, _, rfl⟩ := List.mem_map.mp member
  exact admitted_load_bound groups accounted supply reserved axis window.1

/-- A parent proves its profile from child contracts, without unfolding child implementations. -/
theorem check_of_child_reservations {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (groups : List (CertifiedGroup timing env extra))
    (parent : Reservation) (ordered : parent.startNs ≤ parent.finishNs)
    (windows : ∀ window ∈ traceWindows timing env (groups.flatMap CertifiedGroup.ops),
      parent.startNs ≤ window.1 ∧ window.2.1 ≤ parent.finishNs)
    (reserved : ∀ axis time, load groups axis time ≤ parent.load axis time) :
    check timing env extra parent (groups.flatMap CertifiedGroup.ops) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨ordered, windows⟩, ?_⟩
  intro axis _
  apply fold_max_bound _ 0 _ (Nat.zero_le _)
  intro value member
  obtain ⟨window, _, rfl⟩ := List.mem_map.mp member
  have actual := (grouped_load_bound groups axis window.1).trans (reserved axis window.1)
  exact actual.trans (by unfold Reservation.load; split <;> omega)

def compose {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}
    (groups : List (CertifiedGroup timing env extra)) (parent : Reservation)
    (ordered : parent.startNs ≤ parent.finishNs)
    (windows : ∀ window ∈ traceWindows timing env (groups.flatMap CertifiedGroup.ops),
      parent.startNs ≤ window.1 ∧ window.2.1 ≤ parent.finishNs)
    (reserved : ∀ axis time, load groups axis time ≤ parent.load axis time) :
    CertifiedGroup timing env extra :=
  ⟨parent, groups.flatMap CertifiedGroup.ops,
    check_of_child_reservations groups parent ordered windows reserved⟩

#verify_clean check_load_bound
#verify_clean grouped_load_bound
#verify_clean admitted_load_bound
#verify_clean machine_check_of_reservations
#verify_clean check_of_child_reservations
end FormalRV.QParamSpecSys.GadgetServices
