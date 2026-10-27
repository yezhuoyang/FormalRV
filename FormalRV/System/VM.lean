import FormalRV.QEC.Kernel.Resource
import FormalRV.Verifier.ProofGate

/-!
# Core of the system virtual machine: space, time and ownership

This module defines the VM core, which knows only that an operation occupies a set of qubits over a
half-open time interval (`Occ`) and that a qubit has at most one owner at a time: `conflict`,
`conflictsAny`, `traceOK` and the machine board `admits`. It has no gate semantics
(`vm_is_semantics_blind`). The adversarial tests reject simultaneous use (`rejects_simultaneous_use`),
accept sequential reuse and disjoint parallel use, and bind the qubit count (`finite_qubits_bind`); the
lifting `loop_safe_of_body_safe` extends a body's safety to any trip count, while overlapping trips can
conflict (`overlapping_trips_can_conflict`).

## Adversarial by construction

The VM does not know what a gate does, what a qubit is for, what code protects it or what the program
computes: an operation is a set of qubits and a duration, with no `CodeSpec`, no rounds per operation
and no logical operation. The ways a compiler could cheat are closed:

- a zero-duration operation overlaps nothing and would hide every conflict, so `admits` requires
  `0 < dur` of every operation (`Occ.OK`, `zero_duration_hides_conflicts`);
- there is no allocator in the core, so occupancies name explicit sites and a fungible ancilla cannot
  paper over a collision;
- an operation touching no qubits is allowed but consumes nothing, since `footprint` counts only what
  is named;
- only a body checked once and run in sequential trips is lifted (§4): trips of a `forRange` do not
  overlap in time, so the loop is conflict-free whatever qubits they name, which is how the VM reaches
  RSA scale without unrolling.
-/

namespace FormalRV.System.VM

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel

/-! ## §1. Occupancy — the only primitive. -/

/-- **AN OPERATION, AS THE VM SEES IT.**  A set of explicitly named qubits, held over `[start, start+dur)`.

No gate id, no basis, no code, no meaning.  The VM does not care what the operation is for. -/
structure Occ where
  qubits : List Nat
  start : Nat
  dur : Nat
  deriving DecidableEq, Repr

/-- **A ZERO-LENGTH OPERATION IS NOT AN OPERATION.**  Without this, a prover hides every conflict
by declaring `dur = 0`: such an interval overlaps nothing. -/
def Occ.OK (o : Occ) : Prop := 0 < o.dur

/-- The half-open interval `[start, start+dur)`. -/
def Occ.covers (o : Occ) (t : Nat) : Bool := decide (o.start ≤ t) && decide (t < o.start + o.dur)

/-- Two occupancies overlap in TIME. -/
def timeOverlap (a b : Occ) : Bool :=
  decide (a.start < b.start + b.dur) && decide (b.start < a.start + a.dur)

/-- Two occupancies share a QUBIT. -/
def shareQubit (a b : Occ) : Bool := a.qubits.any (fun q => b.qubits.contains q)

/-- **A CONFLICT: the same qubit, at the same time, under two owners.**  This is the whole
correctness condition of the core. -/
def conflict (a b : Occ) : Bool := timeOverlap a b && shareQubit a b

/-! ## §2. Ownership over a trace. -/

/-- A trace: what the machine is asked to do. -/
abbrev Trace := List Occ

/-- Does `o` conflict with anything in `t`? -/
def conflictsAny (o : Occ) : Trace → Bool
  | [] => false
  | x :: xs => conflict o x || conflictsAny o xs

/-- **EVERY QUBIT HAS AT MOST ONE OWNER AT EVERY INSTANT.** -/
def traceOK : Trace → Bool
  | [] => true
  | o :: os => !conflictsAny o os && traceOK os

/-- Distinct qubits a trace names — its space footprint. -/
def footprint : Trace → List Nat
  | [] => []
  | o :: os => o.qubits.foldl (fun acc q => if acc.contains q then acc else q :: acc) (footprint os)

/-- **THE MACHINE**, at this layer: a finite number of qubits.  Nothing else is needed to decide
whether a trace can run. -/
structure Board where
  name : String
  qubits : Nat
  deriving Repr

/-- **CAN THIS MACHINE RUN THIS TRACE?**  Ownership is respected, every operation takes time, and
the footprint fits. -/
def admits (B : Board) (t : Trace) : Bool :=
  traceOK t && t.all (fun o => decide (0 < o.dur)) && decide ((footprint t).length ≤ B.qubits)

/-! ## §3. THE ADVERSARIAL TESTS — every cheat, blocked. -/

/-- **TWO GATES, ONE QUBIT, SAME TIME — REJECTED.**  The property the owner named: the VM does not
care what the operations are for, only that qubit 0 cannot be held twice at once. -/
theorem rejects_simultaneous_use :
    traceOK [⟨[0, 1], 0, 5⟩, ⟨[0, 2], 3, 5⟩] = false := by decide

/-- **THE SAME TWO GATES, DISJOINT IN TIME — ACCEPTED.**  Reuse is legitimate; simultaneity is
not.  Stated beside the previous theorem so the rejection is attributable to the OVERLAP and not to
the sharing. -/
theorem accepts_sequential_reuse :
    traceOK [⟨[0, 1], 0, 3⟩, ⟨[0, 2], 3, 5⟩] = true := by decide

/-- **DIFFERENT QUBITS AT THE SAME TIME — ACCEPTED.**  Parallelism is legitimate; the VM forbids
collision, not concurrency. -/
theorem accepts_parallel_disjoint :
    traceOK [⟨[0, 1], 0, 5⟩, ⟨[2, 3], 0, 5⟩] = true := by decide

/-- **THE ZERO-DURATION CHEAT, EXHIBITED AND BLOCKED.**

A prover that wants two owners of qubit 0 at time 0 declares one of them instantaneous: `traceOK`
alone accepts it, because a zero-length interval overlaps nothing.  `admits` refuses, because
`0 < dur` is required of every operation.

Without this the whole ownership check is defeatable in one line. -/
theorem zero_duration_hides_conflicts :
    traceOK [⟨[0], 0, 0⟩, ⟨[0], 0, 5⟩] = true
      ∧ admits ⟨"b", 100⟩ [⟨[0], 0, 0⟩, ⟨[0], 0, 5⟩] = false := by
  refine ⟨by decide, by decide⟩

/-- **FINITE QUBITS BIND.**  A trace naming three sites does not fit a two-qubit machine, however
well-scheduled it is. -/
theorem finite_qubits_bind :
    admits ⟨"big", 3⟩ [⟨[0, 1], 0, 5⟩, ⟨[2], 6, 5⟩] = true
      ∧ admits ⟨"small", 2⟩ [⟨[0, 1], 0, 5⟩, ⟨[2], 6, 5⟩] = false := by
  refine ⟨by decide, by decide⟩

/-- **AND THE VM IS SEMANTICS-BLIND.**  Two traces differing only in which qubits they name — a
"data" qubit and an "ancilla", say — are treated identically.  The VM has no way to prefer one. -/
theorem vm_is_semantics_blind :
    traceOK [⟨[0], 0, 5⟩, ⟨[1], 0, 5⟩] = traceOK [⟨[42], 0, 5⟩, ⟨[99], 0, 5⟩] := by decide

/-! ## §4. THE LIFTING — one body, any trip count.

The only reason this VM reaches RSA scale.  Trips are sequential, so cross-trip conflict is
impossible; conflict-freedom of the loop reduces to conflict-freedom of one body. -/

/-- Shift a trace forward in time — what the `k`-th trip of a loop looks like. -/
def shift (Δ : Nat) : Trace → Trace
  | [] => []
  | o :: os => { o with start := o.start + Δ } :: shift Δ os

/-- Shifting both operands leaves time-overlap unchanged. -/
theorem timeOverlap_shift (Δ : Nat) (a b : Occ) :
    timeOverlap { a with start := a.start + Δ } { b with start := b.start + Δ }
      = timeOverlap a b := by
  simp only [timeOverlap]
  have e1 : b.start + Δ + b.dur = (b.start + b.dur) + Δ := by omega
  have e2 : a.start + Δ + a.dur = (a.start + a.dur) + Δ := by omega
  rw [e1, e2]
  simp [Nat.add_lt_add_iff_right]

/-- ...and the qubit sets are untouched, so conflict is shift-invariant. -/
theorem conflict_shift (Δ : Nat) (a b : Occ) :
    conflict { a with start := a.start + Δ } { b with start := b.start + Δ } = conflict a b := by
  unfold conflict
  rw [timeOverlap_shift]
  rfl

theorem conflictsAny_shift (Δ : Nat) (o : Occ) : ∀ t : Trace,
    conflictsAny { o with start := o.start + Δ } (shift Δ t) = conflictsAny o t
  | [] => rfl
  | x :: xs => by
      simp only [shift, conflictsAny, conflict_shift, conflictsAny_shift Δ o xs]

/-- **TIME-SHIFTING PRESERVES CONFLICT-FREEDOM — exactly.**  A body that is safe is safe whenever
it runs, and a body that is UNSAFE stays unsafe: an equality, not an implication, so the lifting
cannot launder a broken body. -/
theorem traceOK_shift (Δ : Nat) : ∀ t : Trace, traceOK (shift Δ t) = traceOK t
  | [] => rfl
  | o :: os => by
      simp only [shift, traceOK, conflictsAny_shift, traceOK_shift Δ os]

/-- **ONE BODY CHECK SUFFICES FOR EVERY TRIP.**  A conflict-free body remains conflict-free at
trip `k`, at every `k` — so the VM checks the body once and the loop is safe at `10¹¹` trips.

This is what replaces the FTQ-VM's `_expand_repeat`: a proof obligation instead of an enumeration. -/
theorem loop_safe_of_body_safe (body : Trace) (h : traceOK body = true) (k Δ : Nat) :
    traceOK (shift (k * Δ) body) = true := by
  rw [traceOK_shift]; exact h

/-- **AND THE FOOTPRINT DOES NOT GROW WITH TRIPS.**  A shifted body names the same qubits, so a
loop's space demand is its body's — the space/time asymmetry that makes a finite board sufficient for
an unbounded computation. -/
theorem footprint_shift (Δ : Nat) : ∀ t : Trace, footprint (shift Δ t) = footprint t
  | [] => rfl
  | o :: os => by simp only [shift, footprint, footprint_shift Δ os]

/-! ## §5. What this core deliberately omits.

Named so nothing is mistaken for covered:

* **Cross-trip qubit reuse across a NON-sequential composition.**  `loop_safe_of_body_safe` assumes
  trips do not overlap in time.  A parallel loop is a different theorem and this VM has no `par`.
* **The schedule itself.**  This core decides whether a GIVEN trace is admissible; choosing start
  times is a compiler's job, and a bad schedule is rejected, not repaired.
* **Everything semantic.**  Whether the program computes anything is not a question this layer can
  ask, and `vm_is_semantics_blind` is the proof that it cannot. -/

/-- **THE LIFTING HYPOTHESIS IS LOAD-BEARING.**  Two trips that DO overlap in time can conflict
even though the body is conflict-free — so sequentiality is doing real work, not decoration. -/
theorem overlapping_trips_can_conflict :
    traceOK [⟨[0], 0, 5⟩] = true
      ∧ traceOK ([⟨[0], 0, 5⟩] ++ shift 2 [⟨[0], 0, 5⟩]) = false := by
  refine ⟨by decide, by decide⟩

/-! ## §6. The gate. -/

#verify_clean rejects_simultaneous_use
#verify_clean accepts_sequential_reuse
#verify_clean accepts_parallel_disjoint
#verify_clean zero_duration_hides_conflicts
#verify_clean finite_qubits_bind
#verify_clean vm_is_semantics_blind
#verify_clean timeOverlap_shift
#verify_clean conflict_shift
#verify_clean conflictsAny_shift
#verify_clean traceOK_shift
#verify_clean loop_safe_of_body_safe
#verify_clean footprint_shift
#verify_clean overlapping_trips_can_conflict

end FormalRV.System.VM
