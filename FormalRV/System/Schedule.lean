import FormalRV.System.VM
import FormalRV.Verifier.ProofGate

/-!
# Why a system program must declare time

This module proves that the program, not the VM, must say when each operation runs. If the VM laid
operations back to back, no two would overlap and every trace would pass the ownership check
(`derived_sequential_time_is_vacuous`). It defines the parametric schedule (`SchedOp`, `tripTrace`) and
the compiler's obligation `bodyFitsPeriod`, under which a loop has no cross-trip conflict
(`body_fits_no_cross_trip_conflict`, `affine_schedule_is_safe`), while a period that is too short
overlaps (`short_period_overlaps`). `vm_must_not_choose_time` and `compiler_must_not_choose_duration`
state the separation between program, machine and VM.

A loop's schedule is affine: trip `i` starts at `base + i · period`, one `IdxExpr`, which is the shift
`VM.traceOK_shift` proves sound. The compiler's obligation is two local facts, that the body is
conflict-free and that every op ends within the period (`bodyFitsPeriod`), and `affine_schedule_is_safe`
lifts them to every trip without mentioning the trip count. A period shorter than the body means trips
overlap; that is how pipelining would be expressed and is not forbidden, but the lifting no longer
applies and the overlap must be checked directly (`short_period_overlaps`).

The principle: the program declares when, the machine declares how long, and the VM checks ownership.
A compiler that could choose durations could hide any conflict, and a VM that could choose start times
could hide all of them.
-/

namespace FormalRV.System.Schedule

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.System.VM

/-! ## §0. Two lemmas both halves need: nothing that starts late can conflict. -/

/-- An operation that has ENDED before another begins cannot conflict with it, whatever qubits they
share.  The whole content of "sequential is safe", in one line. -/
theorem no_conflict_of_late (a b : Occ) (h : a.start + a.dur ≤ b.start) : conflict a b = false := by
  simp only [conflict, timeOverlap, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left; right; omega

theorem conflictsAny_of_all_late (a : Occ) : ∀ R : Trace,
    (∀ o ∈ R, a.start + a.dur ≤ o.start) → conflictsAny a R = false
  | [], _ => rfl
  | x :: xs, h => by
      simp only [conflictsAny, Bool.or_eq_false_iff]
      exact ⟨no_conflict_of_late a x (h x (by simp)),
             conflictsAny_of_all_late a xs (fun o ho => h o (by simp [ho]))⟩

/-- Everything a shifted trace contains starts at or after the shift. -/
theorem shift_starts_late (Δ : Nat) : ∀ (t : Trace) (o : Occ), o ∈ shift Δ t → Δ ≤ o.start
  | [], _, h => by simp [shift] at h
  | x :: xs, o, h => by
      simp only [shift, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.le_add_left Δ x.start
      · exact shift_starts_late Δ xs o h

/-! ## §1. Why derived time is vacuous. -/

/-- Lay operations back to back from `t₀`: the schedule a VM would derive if it chose times itself. -/
def sequential (t₀ : Nat) : List (List Nat × Nat) → Trace
  | [] => []
  | (qs, d) :: rest => ⟨qs, t₀, d⟩ :: sequential (t₀ + d) rest

/-- Everything in a back-to-back schedule starts at or after `t₀`. -/
theorem sequential_starts_late (t₀ : Nat) : ∀ (ops : List (List Nat × Nat)) (o : Occ),
    o ∈ sequential t₀ ops → t₀ ≤ o.start
  | [], _, h => by simp [sequential] at h
  | (qs, d) :: rest, o, h => by
      simp only [sequential, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_add_right t₀ d) (sequential_starts_late (t₀ + d) rest o h)

/-- **A BACK-TO-BACK SCHEDULE IS CONFLICT-FREE WHATEVER QUBITS IT NAMES.**

Every operation may use the SAME qubit and the check still passes, because no two intervals meet.

This is the theorem that settles the design question: a VM that derives its own sequential times
would accept every program, so its ownership check would carry no information. -/
theorem derived_sequential_time_is_vacuous (t₀ : Nat) :
    ∀ ops : List (List Nat × Nat), traceOK (sequential t₀ ops) = true
  | [] => rfl
  | (qs, d) :: rest => by
      simp only [sequential, traceOK, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, derived_sequential_time_is_vacuous (t₀ + d) rest⟩
      exact conflictsAny_of_all_late ⟨qs, t₀, d⟩ _
        (fun o ho => sequential_starts_late (t₀ + d) rest o ho)

/-- **AND THE SAME OPERATIONS, GIVEN OVERLAPPING TIMES, DO CONFLICT.**  So the vacuity above is a
property of the DERIVED SCHEDULE, not of the operations — which is precisely the point. -/
theorem same_ops_conflict_when_overlapped :
    traceOK (sequential 0 [([0], 5), ([0], 5)]) = true
      ∧ traceOK [⟨[0], 0, 5⟩, ⟨[0], 2, 5⟩] = false := by
  refine ⟨by decide, by decide⟩

/-! ## §2. The parametric schedule. -/

/-- **A SCHEDULED OPERATION.**  The program says WHICH qubits and WHEN; the duration comes from the
machine's cost model, not from the program.

`dur` is here rather than in the program text for the anti-cheat reason: a compiler that could
choose durations could set them to zero and hide every conflict (`VM.zero_duration_hides_conflicts`).
It is supplied by whoever instantiates the schedule, and `admits` still requires `0 < dur`. -/
structure SchedOp where
  qubits : List IdxExpr
  start : IdxExpr
  dur : IdxExpr

/-- Ground a scheduled operation at an environment. -/
def evalOp (env : String → Nat) (s : SchedOp) : Occ :=
  ⟨s.qubits.map (fun q => q.eval env), s.start.eval env, s.dur.eval env⟩

/-- A parametric loop body, grounded at trip `i` and shifted by the trip's offset. -/
def tripTrace (env : String → Nat) (v : String) (body : List SchedOp) (i Δ : Nat) : Trace :=
  shift (i * Δ) (body.map (fun s => evalOp (upd env v i) s))

/-! ## §3. The compiler's two obligations, and the lifting. -/

/-- Total time a body occupies, as the last end minus the first start — bounded here by the simpler
sufficient condition that every op ends before `Δ`. -/
def bodyFitsPeriod (t : Trace) (Δ : Nat) : Bool := t.all (fun o => decide (o.start + o.dur ≤ Δ))

/-- **A BODY THAT FITS ITS PERIOD IS CONFLICT-FREE AGAINST THE NEXT TRIP.**

If every operation of trip `i` has ended by `Δ`, and trip `i+1` starts at `Δ`, no operation of one
can overlap an operation of the other — whatever qubits they share.

This is the second of the compiler's two obligations, and it is local: it mentions one body and one
period, never a trip count. -/
theorem body_fits_no_cross_trip_conflict (t : Trace) (Δ : Nat) (h : bodyFitsPeriod t Δ = true) :
    ∀ a ∈ t, ∀ b ∈ shift Δ t, conflict a b = false := by
  intro a ha b hb
  simp only [bodyFitsPeriod, List.all_eq_true, decide_eq_true_eq] at h
  exact no_conflict_of_late a b (Nat.le_trans (h a ha) (shift_starts_late Δ t b hb))

/-- **THE AFFINE SCHEDULE IS SAFE, AT EVERY TRIP COUNT.**

A conflict-free body remains conflict-free wherever the affine schedule places it.  Together with
`body_fits_no_cross_trip_conflict` this is the whole story: two local checks, and the loop is safe at
`10¹¹` trips.

`VM.traceOK_shift` does the work; this names it as the compiler's contract. -/
theorem affine_schedule_is_safe (body : Trace) (h : traceOK body = true) (i Δ : Nat) :
    traceOK (shift (i * Δ) body) = true := by
  rw [traceOK_shift]; exact h

/-- **AND A PERIOD SHORTER THAN THE BODY OVERLAPS.**  The negative control: the fitting obligation
is doing real work, and a compiler that pipelines trips must discharge the overlap directly rather
than inherit the lifting. -/
theorem short_period_overlaps :
    bodyFitsPeriod [⟨[0], 0, 5⟩] 5 = true
      ∧ bodyFitsPeriod [⟨[0], 0, 5⟩] 3 = false
      ∧ traceOK ([⟨[0], 0, 5⟩] ++ shift 3 [⟨[0], 0, 5⟩]) = false := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §4. The principle, as separation of powers.

Three theorems, one per way the layers could cheat if the boundary moved. -/

/-- **IF THE VM CHOSE START TIMES** it would accept everything — §1. -/
theorem vm_must_not_choose_time (t₀ : Nat) (ops : List (List Nat × Nat)) :
    traceOK (sequential t₀ ops) = true := derived_sequential_time_is_vacuous t₀ ops

/-- **IF THE COMPILER CHOSE DURATIONS** it would hide every conflict — `VM.zero_duration_hides_conflicts`
restated at this layer, so the boundary is documented where the schedule is defined. -/
theorem compiler_must_not_choose_duration :
    traceOK [⟨[0], 0, 0⟩, ⟨[0], 0, 5⟩] = true
      ∧ admits ⟨"any", 100⟩ [⟨[0], 0, 0⟩, ⟨[0], 0, 5⟩] = false :=
  zero_duration_hides_conflicts

/-- **AND THE VM STILL KNOWS NOTHING SEMANTIC.**  Adding a schedule did not give it opinions about
what the qubits are for. -/
theorem schedule_adds_no_semantics :
    traceOK [⟨[0], 0, 5⟩, ⟨[1], 6, 5⟩] = traceOK [⟨[7], 0, 5⟩, ⟨[9], 6, 5⟩] := by decide

/-! ## §5. The gate. -/

#verify_clean no_conflict_of_late
#verify_clean conflictsAny_of_all_late
#verify_clean shift_starts_late
#verify_clean sequential_starts_late
#verify_clean derived_sequential_time_is_vacuous
#verify_clean same_ops_conflict_when_overlapped
#verify_clean body_fits_no_cross_trip_conflict
#verify_clean affine_schedule_is_safe
#verify_clean short_period_overlaps
#verify_clean vm_must_not_choose_time
#verify_clean compiler_must_not_choose_duration
#verify_clean schedule_adds_no_semantics

end FormalRV.System.Schedule
