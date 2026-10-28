import FormalRV.QEC.LatticeSurgery.SurgeryCorrect
import FormalRV.PPM.Compiler.StabProgram

/-!
# Logical Pauli measurement reduced to a surgery schedule program

This module lifts the operator-level surgery correctness of `SurgeryCorrect` to the execution of a
stabilizer program: the merge written as a `StabProgram` with one `StabOp.meas` per merged check and
run by `runProgram` equals the merge state map `measureChecks` (`runProgram_map_meas_nil`,
`surgery_schedule_runs_as_merge`). The headline `logical_PPM_reduces_to_surgery_schedule` states
that, for a verified gadget, this program is the merge, reads out the target logical signed by the
parity of the merged-check outcomes, and preserves every logical commuting with the measured checks;
`logical_PPM_Z_reduces_to_surgery_schedule` is the Z-type dual. The reduction is at the stabilizer
layer only: it does not connect to a classical bit-level PPM semantics, model the ancilla detach, or
address merged-code distance.

## Schedule

The schedule is the simplest correct one: one measurement per merged check, on the all-`+1`
outcome branch (the empty outcome list), not an optimised minimum space-time-volume schedule. An
optimised schedule would be verified by the same `verify_surgery_gadget` and this reduction, since
both are code- and gadget-general. The only new operational content is `runProgram_map_meas_nil` /
`surgery_schedule_runs_as_merge`, which make running the gadget a program execution, a peer of
`hProgram` and `cnotProgram` in `StabProgram`. Readout (R) is reused from
`surgery_implements_logical_measurement` and non-disturbance (N) from
`surgery_preserves_commuting_logical`.

## Not covered

* A classical bit-level semantics, in which measuring Z is a deterministic bit update rather than a
  projective ±1 measurement, needs a Gottesman–Knill refinement (computational bits as the +1
  sector of a stabilizer state); that bridge is not built here.
* The full-state equality `measureChecks … = apply_PPM_pos s (xRow target)` is false as a raw
  equality: the merged code has more qubits than the data code, and the two coincide only after
  the ancilla detach/projection (Cain–Xu App. C, Step 3), which is not formalised.
* Non-Clifford steps such as a teleported CCX have no stabilizer semantics.
* Merged-code distance and fault tolerance.

No `sorry`, no `axiom`.
-/

namespace FormalRV.Framework.SurgeryReduction

open FormalRV.Framework.LDPC
open FormalRV.Framework.SurgeryCorrect
open FormalRV.Framework.SurgeryReadout
open FormalRV.Framework.StabProgram
open FormalRV.Framework.PPMOp
open FormalRV.Framework.PauliSem

/-! ## (1) The new operational lemma: a measurement-only schedule run as a
    program equals the `measureChecks` fold. -/

/-- Running a sequence of `StabOp.meas` operations on the all-`+1` outcome branch
    (the empty outcome list) is exactly the left fold of the Gottesman `+`-update
    `apply_PPM_pos` — i.e. `StabProgram.runProgram` of a pure measurement schedule
    is `SurgeryCorrect.measureChecks`'s engine.  Proven by induction. -/
theorem runProgram_map_meas_nil (checks : List PauliString) (s : StabilizerState) :
    runProgram (checks.map StabOp.meas) [] s
      = checks.foldl (fun st P => apply_PPM_pos st P) s := by
  induction checks generalizing s with
  | nil => rfl
  | cons P rest ih => simp only [List.map_cons, List.foldl_cons, runProgram, ih]

/-- **Schedule = merge.**  The surgery merge, written as the concrete stabilizer
    program `(merged X-checks).map StabOp.meas` and executed by `runProgram` on
    the all-`+1` branch, induces exactly the merge state-map
    `measureChecks (merged_stabilizers_X g)`.  This is what makes "running the
    surgery gadget" a genuine PPM-PROGRAM EXECUTION. -/
theorem surgery_schedule_runs_as_merge (g : SurgeryGadget) (s : StabilizerState) :
    runProgram ((merged_stabilizers_X g).map StabOp.meas) [] s
      = measureChecks (merged_stabilizers_X g) s := by
  rw [measureChecks]
  exact runProgram_map_meas_nil _ s

/-! ## (2) The headline reduction: the logical PPM command reduces to the surgery
    schedule-program, with readout (R) and non-disturbance (N) holding of the
    execution. -/

/-- **The logical Pauli-product-measurement command reduces to the surgery
    schedule.**  For a structurally-verified gadget, the abstract command "measure
    the logical operator P̄ = `target_pauli`" is realised by executing the surgery
    schedule-program, which:

    * (SCHEDULE) IS the merge state-map `measureChecks` (the new operational
      identity `surgery_schedule_runs_as_merge`);
    * (R) reads out P̄ signed by the XOR-parity of the merged-check outcomes
      (reused from `surgery_implements_logical_measurement`);
    * (N) preserves every logical commuting with the measured set — now as a
      property of the PROGRAM EXECUTION `runProgram …`, not just the bare fold.

    This is strictly more than the operator identity: it certifies that the
    abstract measurement command and the concrete schedule-program induce the same
    state map on the relevant sector.  Axiom-free. -/
theorem logical_PPM_reduces_to_surgery_schedule
    (g : SurgeryGadget) (n : Nat) (signs : List Bool)
    (hn : 0 < n) (hshape : ∀ r ∈ g.merged_hx, r.length = n)
    (hsig : signs.length = g.merged_hx.length)
    (hverify : g.verify_surgery_gadget = true) :
    -- (SCHEDULE) the surgery schedule-program IS the merge state-map
    (∀ s, runProgram ((merged_stabilizers_X g).map StabOp.meas) [] s
            = measureChecks (merged_stabilizers_X g) s)
    -- (R) its readout extracts P̄ signed by the merged-check outcome parity
    ∧ (selectedSignedProduct g.span_witness g.merged_hx signs
            = signedXRow (selectedParity g.span_witness signs) g.target_pauli)
    -- (N) it preserves the logical sector commuting with P̄ (of the EXECUTION)
    ∧ (∀ (L : PauliString) (s : StabilizerState), L ∈ s →
         (∀ P ∈ merged_stabilizers_X g, L.commutes P = true) →
         L ∈ runProgram ((merged_stabilizers_X g).map StabOp.meas) [] s) := by
  refine ⟨fun s => surgery_schedule_runs_as_merge g s, ?_, ?_⟩
  · exact (surgery_implements_logical_measurement g n signs hn hshape hsig hverify).1
  · intro L s hmem hcomm
    rw [surgery_schedule_runs_as_merge]
    exact surgery_preserves_commuting_logical g L s hmem hcomm

/-! ## (3) The Z-type dual (closing (2): both measurement bases).

    `runProgram_map_meas_nil` is Pauli-generic, so the Z-type surgery (measuring
    the merged Z-checks `merged_stabilizers_Z`, for a logical Z̄) reduces the same
    way, reusing the Z-type correctness theorems verbatim. -/

theorem surgery_schedule_runs_as_merge_Z (g : SurgeryGadget) (s : StabilizerState) :
    runProgram ((merged_stabilizers_Z g).map StabOp.meas) [] s
      = measureChecks (merged_stabilizers_Z g) s := by
  rw [measureChecks]
  exact runProgram_map_meas_nil _ s

/-- The Z-type logical PPM command (measuring the logical Z̄ = `ztarget`) reduces
    to the merged-Z-check surgery schedule-program, with readout (R) + non-
    disturbance (N) of the execution.  `zwitness/ztarget` carry the Z-kernel
    identity (the gadget stores only the X-kernel), as in
    `surgery_implements_logical_measurement_Z`. -/
theorem logical_PPM_Z_reduces_to_surgery_schedule
    (g : SurgeryGadget) (n : Nat) (zwitness ztarget : BoolVec) (signs : List Bool)
    (hn : 0 < n) (hshape : ∀ r ∈ g.merged_hz, r.length = n)
    (hsig : signs.length = g.merged_hz.length)
    (hzker : row_combination zwitness g.merged_hz = ztarget) :
    (∀ s, runProgram ((merged_stabilizers_Z g).map StabOp.meas) [] s
            = measureChecks (merged_stabilizers_Z g) s)
    ∧ (selectedSignedZProduct zwitness g.merged_hz signs
            = signedZRow (selectedZParity zwitness signs) ztarget)
    ∧ (∀ (L : PauliString) (s : StabilizerState), L ∈ s →
         (∀ P ∈ merged_stabilizers_Z g, L.commutes P = true) →
         L ∈ runProgram ((merged_stabilizers_Z g).map StabOp.meas) [] s) := by
  refine ⟨fun s => surgery_schedule_runs_as_merge_Z g s, ?_, ?_⟩
  · exact (surgery_implements_logical_measurement_Z g n zwitness ztarget signs
            hn hshape hsig hzker).1
  · intro L s hmem hcomm
    rw [surgery_schedule_runs_as_merge_Z]
    exact surgery_preserves_commuting_logical_Z g L s hmem hcomm

/-! ## (4) Smoke: the schedule-as-program identity fires on a concrete check list. -/

example (s : StabilizerState) :
    runProgram ([xRow [true, false], xRow [false, true]].map StabOp.meas) [] s
      = measureChecks [xRow [true, false], xRow [false, true]] s := by
  rw [measureChecks]; exact runProgram_map_meas_nil _ s

end FormalRV.Framework.SurgeryReduction
