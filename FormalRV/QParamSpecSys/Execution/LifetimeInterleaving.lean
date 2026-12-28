import FormalRV.QParamSpecSys.Execution.LifetimeFraming

/-!
# Interleaving separately checked lifetime traces

This module composes separately checked lifetime traces in any chronological, order-preserving
interleaving (`Weave`, `chronological`, `run_weave`). The two complete footprints are disjoint,
including borrowed inputs and private allocations (`within`, `covers`, `step_in_partition`). The
combined trace runs in the canonical lifetime interpreter; no global run is a premise.
-/
namespace FormalRV.QParamSpecSys.LifetimeInterleaving
open FormalRV.System.SysProg Lifetimes LifetimeFrame LifetimeFraming

/-- Interleaving preserves every occurrence and each component's instruction order. -/
inductive Weave : List SysOp → List SysOp → List SysOp → Prop
  | nil : Weave [] [] []
  | left {a b out} (op : SysOp) : Weave a b out → Weave (op :: a) b (op :: out)
  | right {a b out} (op : SysOp) : Weave a b out → Weave a (op :: b) (op :: out)

theorem left_only (ops : List SysOp) : Weave ops [] ops := by
  induction ops with
  | nil => exact .nil
  | cons op ops ih => exact .left op ih

theorem right_only (ops : List SysOp) : Weave [] ops ops := by
  induction ops with
  | nil => exact .nil
  | cons op ops ih => exact .right op ih

def chronological (env : String → Nat) : List SysOp → Nat → Prop
  | [], _ => True
  | op :: ops, clock => clock ≤ op.startAt.toNs env ∧
      chronological env ops (op.startAt.toNs env)

instance chronologicalDecidable (env : String → Nat) (ops : List SysOp) (clock : Nat) :
    Decidable (chronological env ops clock) :=
  match ops with
  | [] => isTrue True.intro
  | op :: rest =>
      let _ := chronologicalDecidable env rest (op.startAt.toNs env)
      inferInstanceAs (Decidable (clock ≤ op.startAt.toNs env ∧
        chronological env rest (op.startAt.toNs env)))

def within (footprint : List Key) (state : Ledger) : Prop :=
  state.live.map Lease.key ⊆ footprint

def covers (env : String → Nat) (footprint : List Key) (ops : List SysOp) : Prop :=
  ∀ op ∈ ops, touched env op ⊆ footprint

theorem advance_within {timing : SysParams} {env : String → Nat}
    {before : Ledger} {op : SysOp} {footprint : List Key}
    (incoming : within footprint before) (covered : touched env op ⊆ footprint) :
    within footprint (advance timing env before op) := by
  intro key member
  rw [advance_live_keys] at member
  rcases List.mem_append.mp member with retained | opened
  · exact incoming (List.mem_filter.mp retained).1
  · exact covered (List.mem_append_left _ (List.mem_append_left _ opened))

theorem advance_live_perm (timing : SysParams) (env : String → Nat)
    {before other : Ledger} (op : SysOp) (same : before.live.Perm other.live) :
    (advance timing env before op).live.Perm (advance timing env other op).live := by
  apply List.Perm.append_right
  exact (same.filter _).map _

/-- A local step remains admissible with disjoint foreign leases in any list order. -/
theorem step_in_partition {timing : SysParams} {env : String → Nat}
    {before after global : Ledger} {foreign : List Lease} {op : SysOp}
    (accepted : step timing env before op = some after)
    (separate : ∀ key ∈ touched env op, key ∉ foreign.map Lease.key)
    (same : global.live.Perm (foreign ++ before.live))
    (clock : global.lastStart ≤ op.startAt.toNs env) :
    step timing env global op = some (advance timing env global op) ∧
      (advance timing env global op).live.Perm (foreign ++ after.live) := by
  have framedOK := validStep_framed (step_valid accepted) separate
  have valid : validStep timing env global op = true := by
    apply validStep_of_local_agreement framedOK clock
    · intro key member
      exact same.any_eq.symm
    · intro key member
      exact same.any_eq.symm
  refine ⟨ by simp [step, valid], ?_⟩
  have transformed := advance_live_perm timing env op
    (show global.live.Perm (framed foreign before).live from same)
  rw [advance_framed timing env foreign before op separate,
    ← step_eq_advance accepted] at transformed
  exact transformed

/-- Exact occurrence accounting is independent of resource admission. -/
theorem Weave.perm {a b out : List SysOp} (weave : Weave a b out) : (a ++ b).Perm out := by
  induction weave with
  | nil => exact .nil
  | left op weave ih => exact ih.cons op
  | @right a b out op weave ih =>
      exact (List.perm_middle).trans (ih.cons op)

/-- Local proofs imply admission of any chronological weave with disjoint whole footprints. -/
theorem run_weave {timing : SysParams} {env : String → Nat}
    {leftFoot rightFoot : List Key} (disjoint : List.Disjoint leftFoot rightFoot)
    {a b out : List SysOp} (weave : Weave a b out)
    {left right global leftEnd rightEnd : Ledger} {bound : Nat}
    (leftRun : run timing env a left = some leftEnd)
    (rightRun : run timing env b right = some rightEnd)
    (leftCover : covers env leftFoot a) (rightCover : covers env rightFoot b)
    (leftWithin : within leftFoot left) (rightWithin : within rightFoot right)
    (leftSane : left.live.length ≤ left.peak) (rightSane : right.live.length ≤ right.peak)
    (partition : global.live.Perm (left.live ++ right.live))
    (incomingPeak : global.peak ≤ bound) (budget : leftEnd.peak + rightEnd.peak ≤ bound)
    (ordered : chronological env out global.lastStart) :
    ∃ result, run timing env out global = some result ∧
      result.live.Perm (leftEnd.live ++ rightEnd.live) ∧ result.peak ≤ bound := by
  induction weave generalizing left right global with
  | nil =>
      cases Option.some.inj leftRun
      cases Option.some.inj rightRun
      exact ⟨ global, rfl, partition, incomingPeak⟩
  | @left a b out op weave ih =>
      obtain ⟨ next, stepped, remaining⟩ := Option.bind_eq_some_iff.mp leftRun
      have separate : ∀ key ∈ touched env op, key ∉ right.live.map Lease.key := by
        intro key touchedKey present
        exact List.disjoint_left.mp disjoint (leftCover op (by simp) touchedKey)
          (rightWithin present)
      have placed := step_in_partition stepped separate
        (partition.trans List.perm_append_comm) ordered.1
      have localSize : next.live.length ≤ leftEnd.peak :=
        (step_live_le_peak stepped).trans (run_peak_mono remaining)
      have otherSize : right.live.length ≤ rightEnd.peak :=
        rightSane.trans (run_peak_mono rightRun)
      have globalSize := placed.2.length_eq
      simp only [List.length_append] at globalSize
      have peak : (advance timing env global op).peak ≤ bound := by
        change max global.peak (advance timing env global op).live.length ≤ bound
        exact max_le incomingPeak (by omega)
      have nextWithin : within leftFoot next := by
        rw [step_eq_advance stepped]
        exact advance_within leftWithin (leftCover op (by simp))
      obtain ⟨ result, ran, finalPartition, finalPeak⟩ := ih remaining rightRun
        (fun child member ↦ leftCover child (by simp [member])) rightCover
        nextWithin rightWithin (step_live_le_peak stepped) rightSane
        (placed.2.trans List.perm_append_comm) peak ordered.2
      exact ⟨ result, by simp only [run, placed.1, Option.bind_some]; exact ran,
        finalPartition, finalPeak⟩
  | @right a b out op weave ih =>
      obtain ⟨ next, stepped, remaining⟩ := Option.bind_eq_some_iff.mp rightRun
      have separate : ∀ key ∈ touched env op, key ∉ left.live.map Lease.key := by
        intro key touchedKey present
        exact List.disjoint_left.mp disjoint (leftWithin present)
          (rightCover op (by simp) touchedKey)
      have placed := step_in_partition stepped separate partition ordered.1
      have localSize : next.live.length ≤ rightEnd.peak :=
        (step_live_le_peak stepped).trans (run_peak_mono remaining)
      have otherSize : left.live.length ≤ leftEnd.peak :=
        leftSane.trans (run_peak_mono leftRun)
      have globalSize := placed.2.length_eq
      simp only [List.length_append] at globalSize
      have peak : (advance timing env global op).peak ≤ bound := by
        change max global.peak (advance timing env global op).live.length ≤ bound
        exact max_le incomingPeak (by omega)
      have nextWithin : within rightFoot next := by
        rw [step_eq_advance stepped]
        exact advance_within rightWithin (rightCover op (by simp))
      obtain ⟨ result, ran, finalPartition, finalPeak⟩ := ih leftRun remaining
        leftCover (fun child member ↦ rightCover child (by simp [member]))
        leftWithin nextWithin leftSane (step_live_le_peak stepped)
        placed.2 peak ordered.2
      exact ⟨ result, by simp only [run, placed.1, Option.bind_some]; exact ran,
        finalPartition, finalPeak⟩

#verify_clean advance_within
#verify_clean advance_live_perm
#verify_clean step_in_partition
#verify_clean Weave.perm
#verify_clean run_weave
end FormalRV.QParamSpecSys.LifetimeInterleaving
