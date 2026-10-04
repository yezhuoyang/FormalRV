import FormalRV.QParamSpecSys.LowerBounds.SourceScheduleBounds
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Capacity-derived separation of two service intervals. This applies to any axis,
including weighted bandwidth: two jobs whose combined demand exceeds capacity cannot
overlap. No ordering decision by the scheduler is assumed.
-/
namespace FormalRV.QParamSpecSys.ServiceSeparation
open FormalRV.System.SysProg SourceScheduleBounds
set_option autoImplicit false

theorem load_perm {left right : List Window} (same : left.Perm right)
    (weight : SysOp → Nat) (time : Nat) :
    Laws.loadAt weight left time = Laws.loadAt weight right time :=
  ((same.filter (Laws.covers time)).map (fun window : Window ↦ weight window.2.2)).sum_eq

theorem load_sublist {left right : List Window} (part : left.Sublist right)
    (weight : SysOp → Nat) (time : Nat) :
    Laws.loadAt weight left time ≤ Laws.loadAt weight right time :=
  ((part.filter (Laws.covers time)).map (fun window : Window ↦ weight window.2.2)).sum_le_sum
    (fun _ _ ↦ Nat.zero_le _)

theorem retiming_load {timing : SysParams} {env : String → Nat} {raw : List SysOp}
    (schedule : Retiming env raw) (weight : SysOp → Nat) (time : Nat) :
    Laws.loadAt weight (MachineContract.traceWindows timing env schedule.ops) time =
      Laws.loadAt weight (MachineContract.traceWindows timing env
        ((List.finRange raw.length).map schedule.operation)) time := by
  apply load_perm
  exact (schedule.complete.map schedule.operation).map _

theorem exclusive_pair {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {a b : SysOp} (pair : [a, b].Sublist ops) (weight : SysOp → Nat) (capacity : Nat)
    (fits : ∀ time, Laws.loadAt weight (MachineContract.traceWindows timing env ops) time ≤
      capacity) (tooMuch : capacity < weight a + weight b)
    (positiveA : 0 < opHoldNsAt timing env a.kind)
    (positiveB : 0 < opHoldNsAt timing env b.kind) :
    a.startAt.toNs env + opHoldNsAt timing env a.kind ≤ b.startAt.toNs env ∨
      b.startAt.toNs env + opHoldNsAt timing env b.kind ≤ a.startAt.toNs env := by
  by_contra overlapping
  push Not at overlapping
  let time := max (a.startAt.toNs env) (b.startAt.toNs env)
  have ca : Laws.covers time
      (a.startAt.toNs env, a.startAt.toNs env + opHoldNsAt timing env a.kind, a) = true := by
    simp only [Laws.covers, Bool.and_eq_true, decide_eq_true_eq]
    dsimp [time]
    omega
  have cb : Laws.covers time
      (b.startAt.toNs env, b.startAt.toNs env + opHoldNsAt timing env b.kind, b) = true := by
    simp only [Laws.covers, Bool.and_eq_true, decide_eq_true_eq]
    dsimp [time]
    omega
  have part : (MachineContract.traceWindows timing env [a, b]).Sublist
      (MachineContract.traceWindows timing env ops) := pair.map _
  have bounded := (load_sublist part weight time).trans (fits time)
  simp only [MachineContract.traceWindows, List.map_cons, List.map_nil, Laws.loadAt,
    List.filter_cons, ca, cb, ↓reduceIte, List.filter_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero] at bounded
  omega

#verify_clean load_perm
#verify_clean load_sublist
#verify_clean retiming_load
#verify_clean exclusive_pair
end FormalRV.QParamSpecSys.ServiceSeparation
