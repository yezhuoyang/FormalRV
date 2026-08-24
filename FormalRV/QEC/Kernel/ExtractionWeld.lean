/-
  FormalRV.QEC.Kernel.ExtractionWeld
  ──────────────────────────────────
  **WHAT A `QECStmt.extract d` NODE ACTUALLY MEANS.**

  `Discipline.compileK_extractionOK` proves every seam is held for `d` rounds and decoded.  That is
  duty 1's INSERTION half, and on its own it is weaker than it reads.

  ## ⚠ THE SELF-REFERENCE, STATED FIRST

  `extractionOK d p` checks that each `extract r` node carries `r = d` — where `d` is the SAME
  parameter that was handed to the compiler.  So it proves "the round count emitted equals the round
  count requested", not "equals the code distance".  §1 shows it holds at `d = .lit 0`: a compiler
  that extracted for ZERO rounds passes.  That is not a hypothetical weakness; it is a theorem.

  The missing content is a relation between the round count and a CODE.  This module supplies it.

  ## THE WELD

      QECStmt.extract (.lit d)                                    ← the Kernel's node, round count d
      CSSCode.extractionRound (rotatedSurface d)                ← a concrete prep/CX/meas circuit
      rotatedExtraction_measures_stabilizers d                  ← …which measures the code's checks

  `LogicalLayout.rotatedExtraction_measures_stabilizers` is proved at EVERY `d`, axiom-clean, its
  hypothesis discharged by the parametric `rotatedSurface_well_shaped`.  §3 pins the node to that
  circuit and re-exports the guarantee in Kernel vocabulary, so the `extract` node stops being a bare
  clock charge.

  ## ⚠ WHAT IS STILL NOT PROVED — three things, none of them papered over

  1. **The multi-round observable.**  `rotatedExtraction_measures_stabilizers` is about ONE round.
     `CSSCode.extractionCircuitN c rounds` exists but carries only COUNT theorems; no theorem
     anywhere gives the measured observables of a repeated round, so "d rounds tolerate d−1
     measurement faults" is not available.  §4 states the count that IS proved and names the gap.
  2. **CSS validity of the rotated patch is not parametric.**  `rotatedSurface_well_shaped d` is a
     SHAPE check.  That `rotatedSurface d` satisfies `css_condition` is decided at `d = 3` in-kernel
     and at `d = 5, 7, 27` by `native_decide`; `RotatedSurface.lean` calls the parametric proof "the
     remaining step".  So the weld is parametric on the shape and pointwise on the algebra.
  3. **Idle extraction is still absent**, for the structural reason in `Discipline`: `QECStmt.extract`
     carries a round count and no patch list.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §5.
-/
import FormalRV.QEC.Kernel.Discipline
import FormalRV.QEC.LogicalLayout.PhysicalCompile
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.ExtractionWeld

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.LogicalLayout
open FormalRV.QEC.Codes.Surface
open FormalRV.QEC.Circuit
open FormalRV.Resource

/-! ## §1. ★★ THE INSERTION CHECK IS SELF-REFERENTIAL. -/

/-- **★★ `extractionOK` ACCEPTS A ZERO-ROUND PROGRAM.**  Compile at `d = .lit 0` and every seam is
"held for 0 rounds and decoded", which the discipline certifies — because it compares the emitted
round count against the round count it was given, and both are zero.

This is the honest limit of `Discipline.compileK_extractionOK`, and the reason this module exists. -/
theorem extractionOK_accepts_zero_rounds (L : Compile.Layout) (q : QecProgS) :
    Discipline.extractionOK (.lit 0) (Compile.compileK L (.lit 0) q) = true :=
  Discipline.compileK_extractionOK L (.lit 0) q

/-- **★ SO THE ROUND COUNT MUST BE TIED TO SOMETHING.**  A distance-`d` obligation: the program was
compiled at a POSITIVE round count, and that count is the code distance the patch is protected at. -/
def ExtractsAtDistance (d : Nat) (L : Compile.Layout) (q : QecProgS) : Prop :=
  0 < d ∧ Discipline.extractionOK (.lit d) (Compile.compileK L (.lit d) q) = true

/-- **★ AND IT IS SATISFIABLE** — at `d = 25`, for every source program and layout, so the obligation
is a real bar rather than an impossible one. -/
theorem extractsAtDistance_25 (L : Compile.Layout) (q : QecProgS) :
    ExtractsAtDistance 25 L q :=
  ⟨by omega, Discipline.compileK_extractionOK L (.lit 25) q⟩

/-- ...and it EXCLUDES the zero-round program, which the unstrengthened check admitted. -/
theorem extractsAtDistance_rejects_zero (L : Compile.Layout) (q : QecProgS) :
    ¬ ExtractsAtDistance 0 L q := by
  rintro ⟨h, -⟩
  omega

/-! ## §2. The meaning of one round. -/

/-- **THE CIRCUIT A `QECStmt.extract` ROUND DENOTES**: one syndrome-extraction round of the rotated
surface code at distance `d`.  A concrete `prep`/`CX`/`meas` list over physical qubit indices, not a
number. -/
def roundOf (d : Nat) : Round := CSSCode.extractionRound (rotatedSurface d)

/-- **THE CIRCUIT `d` ROUNDS DENOTE.** -/
def circuitOf (d : Nat) : PhysCircuit := CSSCode.extractionCircuitN (rotatedSurface d) d

/-! ## §3. ★★ THE WELD. -/

/-- **★★ THE ROUND A `QECStmt.extract` NODE SCHEDULES MEASURES THE SURFACE CODE'S STABILIZERS.**

At EVERY distance `d`.  This is duty 1's second half, re-exported in Kernel vocabulary: the `extract`
node is no longer a bare clock charge — the circuit it stands for is the one proved to measure
`(rotatedSurface d).toStabilizers`. -/
theorem extract_round_measures_the_code (d : Nat) :
    Round.measuredDataObs
        ((rotatedSurface d).n + (rotatedSurface d).hx.length + (rotatedSurface d).hz.length)
        (rotatedSurface d).n (roundOf d)
      = (rotatedSurface d).toStabilizers :=
  rotatedExtraction_measures_stabilizers d

/-- **★★ AND THE NODE'S ROUND COUNT IS THE NUMBER OF ROUNDS THE CIRCUIT RUNS.**  The Kernel charges
`d` cycles for `extract (.lit d)` (`Bridge.opCycles`), and `circuitOf d` is `d` repetitions of the
round above — so the clock charge and the circuit agree on how many times the code is measured. -/
theorem extract_cycles_match_rounds (d : Nat) (env : String → Nat) :
    Resource.stmtCycles env (.extract (.lit d)) = d
      ∧ circuitOf d = (List.replicate d (roundOf d)).flatMap Round.ops :=
  ⟨rfl, rfl⟩

/-- **★ THE MEASUREMENT COUNT THE WELD PREDICTS.**  `d` rounds of the distance-`d` patch make
`d · (|hx| + |hz|)` physical measurements — the figure the Kernel's check column should agree with. -/
theorem weld_meas_count (d : Nat) :
    measCountC (circuitOf d)
      = d * ((rotatedSurface d).hx.length + (rotatedSurface d).hz.length) :=
  extractionCircuitN_measCount (rotatedSurface d) d

/-! ## §4. ★ THE GAP, AS A STATEMENT.

The weld is one-round-deep.  These record exactly where it stops, so the next increment has a target
rather than a feeling. -/

/-- **★ THE MULTI-ROUND CIRCUIT IS DEFINITIONALLY `d` COPIES** — and that is ALL that is proved about
it.  There is no theorem giving `Round.measuredDataObs` of `circuitOf d` for `d > 1`; every use of
`measuredDataObs` in the repository is applied to a single `Round`.  So repetition is currently a
COUNT, not a fault-tolerance statement: "d rounds tolerate d−1 measurement faults" is not available,
and nothing here should be read as claiming it. -/
theorem multiround_is_only_a_repetition (d : Nat) :
    circuitOf d = (List.replicate d (roundOf d)).flatMap Round.ops := rfl

/-- **★ THE ONE-ROUND GUARANTEE IS NOT VACUOUS** — the rotated patch has checks to measure, so
`extract_round_measures_the_code` is not an equation between empty lists.  At `d = 3` the patch
carries a positive number of stabilizers. -/
theorem rotated_patch_has_checks :
    0 < (rotatedSurface 3).hx.length + (rotatedSurface 3).hz.length := by decide

/-- **★ AND THE WELD READS THE DISTANCE** — a bigger patch measures strictly more, so `roundOf` is
not a constant circuit wearing a parameter. -/
theorem weld_reads_the_distance :
    (rotatedSurface 3).hx.length + (rotatedSurface 3).hz.length
      < (rotatedSurface 5).hx.length + (rotatedSurface 5).hz.length := by decide

/-! ## §5. THE GATE. -/

#verify_clean extractionOK_accepts_zero_rounds
#verify_clean extractsAtDistance_25
#verify_clean extractsAtDistance_rejects_zero
#verify_clean extract_round_measures_the_code
#verify_clean extract_cycles_match_rounds
#verify_clean weld_meas_count
#verify_clean multiround_is_only_a_repetition
#verify_clean rotated_patch_has_checks
#verify_clean weld_reads_the_distance

end FormalRV.QEC.Kernel.ExtractionWeld
