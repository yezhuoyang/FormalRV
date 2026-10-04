import FormalRV.QParamSpecSys.Core.Schedule
import FormalRV.System.RecordBands
import FormalRV.Verifier.ProofGate

/-! Controls for system guards, signed rotations, and static resource projections.
Named theorems are kernel checked; the final section contains executable synthetic regressions.
These concern syntax preservation and enabled-branch reservations, not quantum execution. -/

namespace FormalRV.QParamSpecSys.ControlTests

open FormalRV.QEC.Parametric
open FormalRV.System.SysProg

private def rotation (negative : Bool) : SysOp :=
  { kind := if negative then .ppmRotateNeg (.var "e") (.var "m") (.var "r") (.var "b")
      else .ppmRotate (.var "e") (.var "m") (.var "r") (.var "b")
    qubits := [Site.dataAt (.lit 0)]
    startAt := ⟨.lit 10, .ns⟩ }

/-- The amount declared in `magic=` is read for either angle sign. -/
theorem signed_rotation_magic (env : String → Nat) :
    wMagicAt env (rotation false) = env "m" ∧
      wMagicAt env (rotation true) = env "m" := ⟨rfl, rfl⟩

/-- The rotation keeps its operands through synthesis and the following decode latency. -/
theorem signed_rotation_duration (P : SysParams) (env : String → Nat) :
    opHoldNsAt P env (rotation false).kind = P.magicLatencyNs + P.decoderLatencyNs ∧
      opHoldNsAt P env (rotation true).kind = P.magicLatencyNs + P.decoderLatencyNs := ⟨rfl, rfl⟩

/-- All four symbolic rotation fields are substituted, while the negative sign survives. -/
theorem rotation_fields_substituted :
    (substOp [("e", .lit 3), ("m", .lit 7), ("r", .lit 2), ("b", .lit 19)]
      (rotation true)).kind.pretty =
      "ppm_rotate  angle=-pi/2^3  magic=7  rounds=2  bits=19" := by decide

private def bands : List RecordBand := [⟨.var "cbase", .add (.var "cbase") (.lit 1), .c⟩]

/-- A call-site substitution updates the guard's record addresses and retains its body. -/
theorem guard_substitution_keeps_control :
    (substProg [("cbase", .lit 5)] (.lit 0)
      (.guard bands (.op (rotation true)))).pretty =
      "when c[5:5 + 1]:\n  @0 + 10 ns  ppm_rotate  angle=-pi/2^e  magic=m  rounds=r  bits=b  data[0]" :=
  by decide

/-- A runtime guard does not erase the operations from the static instruction reservation. -/
theorem guard_reserves_instruction :
    (costOf (.guard bands (.op (rotation true)))).ops = 1 ∧
      (costOf (.guard bands (.op (rotation true)))).magic = 1 := by
  simp [costOf, FormalRV.QParamSys.Parser.opsOf, FormalRV.QParamSys.Parser.opsOf.go,
    rotation, kindCost, SysCost.add, SysCost.zero, opSyscalls]

/-- A flat annotator must not turn a conditional block into unconditional instructions. -/
theorem guarded_annotation_refused :
    FormalRV.System.RecordBands.annotatable (.guard bands (.op (rotation true))) = false ∧
      (FormalRV.System.RecordBands.annotate 3 (.guard bands (.op (rotation true)))).pretty =
        (SysProg.guard bands (.op (rotation true))).pretty := by
  simp [FormalRV.System.RecordBands.annotatable, FormalRV.System.RecordBands.hasGuard,
    FormalRV.System.RecordBands.hasGuard.go, FormalRV.System.RecordBands.loopCount,
    FormalRV.System.RecordBands.loopCount.go, FormalRV.System.RecordBands.annotate]

/-- The schedule task retains the guard's record dependencies and adaptive status. -/
theorem guard_task_retains_dependencies (P : SysParams) (env : String → Nat) (i : Nat) :
    (Sched.guardTask P env [] bands (.op (rotation true)) i).idx = i ∧
      (Sched.guardTask P env [] bands (.op (rotation true)) i).adaptive = true ∧
      Sched.bandIvs env bands <+:
        (Sched.guardTask P env [] bands (.op (rotation true)) i).reads := by
  refine ⟨rfl, rfl, ?_⟩
  exact List.prefix_append _ _

private def timing : SysParams := ⟨25, 50, 550, 250, 1000, 10000, 135000, 25⟩
private def zeroEnv : String → Nat := fun _ => 0

private def allocation (base count time : Nat) : SysProg := .op
  { kind := .requestAncilla (.lit count), qubits := [Site.ancAt (.lit base)]
    startAt := ⟨.lit time, .ns⟩ }

private def closeFirst (measurement : Bool) : SysProg := .op
  { kind := if measurement then .measure 1 else .releaseAncilla (.lit 2)
    qubits := [⟨.anc, .lit 0, some (.lit 1), none⟩]
    startAt := ⟨.lit 1000, .ns⟩ }

private def lifetimeExample (guarded measurement : Bool) : SysProg :=
  .seq (allocation 0 2 0)
    (.seq (if guarded then .guard bands (closeFirst measurement) else closeFirst measurement)
      (allocation 2 3 2000))

/-- A guarded release cannot lower the peak from five to three: its false branch retains
the first allocation when the second allocation becomes live. -/
theorem guarded_release_keeps_live :
    (specOf timing zeroEnv (lifetimeExample true false)).peakQubits = 5 := by
  simp [specOf, lifetimeExample, allocation, closeFirst, livenessWindows, livenessWindows.go,
    peakLiveTagged, sortBy, insertDesc, timing, zeroEnv, Time.toNs, nexpr_eval,
    opHoldNsAt, opHoldNs, Site.ancAt]

/-- An unconditional release still retires the first allocation before the second starts. -/
theorem unconditional_release_retires :
    (specOf timing zeroEnv (lifetimeExample false false)).peakQubits = 3 := by
  simp [specOf, lifetimeExample, allocation, closeFirst, livenessWindows, livenessWindows.go,
    peakLiveTagged, sortBy, insertDesc, timing, zeroEnv, Time.toNs, nexpr_eval,
    opHoldNsAt, opHoldNs, Site.ancAt]

/-- The same conservative rule covers measurement's implicit retirement of its measured sites. -/
theorem guarded_measurement_keeps_live :
    (specOf timing zeroEnv (lifetimeExample true true)).peakQubits = 5 ∧
      (specOf timing zeroEnv (lifetimeExample false true)).peakQubits = 3 := by
  simp [specOf, lifetimeExample, allocation, closeFirst, livenessWindows, livenessWindows.go,
    peakLiveTagged, sortBy, insertDesc, timing, zeroEnv, Time.toNs, nexpr_eval,
    opHoldNsAt, opHoldNs, Site.ancAt]

private def saturatedTasks (demand : Nat) : List Task :=
  [ { idx := 0, start := 0, dur := 1000, siteHold := 1000
      sites := [(.data, 0)], writes := [], reads := [], adaptive := false, isDecode := false
      demand := fun r => if r == .gates then demand else 0 },
    { idx := 1, start := 1000, dur := 1000, siteHold := 1000
      sites := [(.data, 1)], writes := [], reads := [], adaptive := false, isDecode := false
      demand := fun r => if r == .gates then demand else 0 } ]

private def gateCap : Res → Option Nat := fun r => if r == .gates then some 4 else none

/-- The delayed task has no dependence edge: only resource saturation can justify its delay. -/
theorem saturation_has_no_dependency :
    ((saturatedTasks 3).filter (fun t => t.idx == 1)).all
      (fun t => releaseOf timing (saturatedTasks 3) t == 0) = true := by decide

/-- `3+3>4` blocks overlap; `2+2≤4` permits it. These controls test the resource branch of
tightness using an explicit synthetic cap, without any claim about an external machine. -/
theorem saturation_cap_is_load_bearing :
    scheduleTight timing noBackground gateCap (saturatedTasks 3) = true ∧
      scheduleTight timing noBackground gateCap (saturatedTasks 2) = false ∧
      scheduleTight timing noBackground (fun _ => none) (saturatedTasks 3) = false := by decide

#verify_clean signed_rotation_magic
#verify_clean signed_rotation_duration
#verify_clean rotation_fields_substituted
#verify_clean guard_substitution_keeps_control
#verify_clean guard_reserves_instruction
#verify_clean guarded_annotation_refused
#verify_clean guard_task_retains_dependencies
#verify_clean guarded_release_keeps_live
#verify_clean unconditional_release_retires
#verify_clean guarded_measurement_keeps_live
#verify_clean saturation_has_no_dependency
#verify_clean saturation_cap_is_load_bearing

/-! Small synthetic regressions for the static resource projection. All timing and resource
parameters are explicit; these checks do not depend on compiler-generated example totals. -/

private def decodeAt (t : Nat) : SysProg := .op
  { kind := .decodeSyndrome (.lit 3), qubits := [Site.ancAt (.lit t)]
    startAt := ⟨.lit t, .us⟩ }

-- Separate, overlapping, and touching half-open windows, with an empty-list control.
#guard peakOf wDecode (windows timing zeroEnv (.seq (decodeAt 0) (decodeAt 20))) == 1
#guard peakOf wDecode (windows timing zeroEnv (.seq (decodeAt 0) (decodeAt 1))) == 2
#guard peakOf wDecode (windows timing zeroEnv (.seq (decodeAt 0) (decodeAt 10))) == 1
#guard overlapWitness (windows timing zeroEnv (.seq (decodeAt 0) (decodeAt 10))) == 0
#guard overlapWitness (windows timing zeroEnv (.seq (decodeAt 0) (decodeAt 9))) == 2
#guard peakOf wDecode [] == 0 && overlapWitness [] == 0

private def measureAt (q t : Nat) : SysProg := .op
  { kind := .measure 0, qubits := [Site.patchAt (.lit q)], startAt := ⟨.lit t, .ns⟩ }

-- Concurrent disjoint sites are permitted; concurrency alone does not imply a collision.
#guard startsMonotone timing zeroEnv (.seq (measureAt 0 100) (measureAt 0 0)) == false
#guard serialFits timing zeroEnv (.seq (measureAt 3 0) (measureAt 3 100)) == false
#guard siteExclusive timing zeroEnv (.seq (measureAt 3 0) (measureAt 3 100)) == false
#guard siteExclusive timing zeroEnv (.seq (measureAt 3 0) (measureAt 4 100)) == true
#guard serialFits timing zeroEnv (.seq (measureAt 3 0) (measureAt 4 100)) == false
#guard startsMonotone timing zeroEnv (.seq (measureAt 3 0) (measureAt 4 100)) == true

private def spanExample (span : Time) : SysGadget :=
  { name := "spanExample", formals := [], span
    body := .seq (measureAt 0 0) (measureAt 0 3000) }

-- Body duration is 3550ns. Equivalent units are compared as times, including slack.
#guard gadgetSpansOK timing zeroEnv [spanExample ⟨.lit 3550, .ns⟩] == true
#guard gadgetSpansOK timing zeroEnv [spanExample ⟨.lit 3549, .ns⟩] == false
#guard badSpans timing zeroEnv [spanExample ⟨.lit 1000, .ns⟩] ==
  [("spanExample", 1000, 3550)]
#guard gadgetSpansOK timing zeroEnv [spanExample ⟨.lit 4, .us⟩] == true
#guard gadgetSpansOK timing zeroEnv [spanExample ⟨.lit 3, .us⟩] == false

private def repeatedBody : SysProg := .seq
  (.op
    { kind := .measure 0
      qubits := [Site.patchAt (.var "i")]
      startAt := ⟨.lit 0, .us⟩ })
  (.op
    { kind := .decodeSyndrome (.lit 3)
      qubits := [Site.patchAt (.var "i")]
      startAt := ⟨.lit 27, .us⟩ })

private def repeated (n : Nat) : SysProg :=
  .forRange "i" (.lit 0) (.lit n) ⟨.lit 54, .us⟩ repeatedBody

-- This projection keeps the last trip for timing and counts the syntax body once.
-- Its two windows do not constitute a check of every pair of loop iterations.
#guard makespan timing zeroEnv (repeated 4) == 3 * 54000 + 37000
#guard makespan timing zeroEnv (repeated 0) == 0
#guard (windows timing zeroEnv (repeated 4)).length == 2
#guard serialFits timing zeroEnv (repeated 4) == true
#guard (costOf (repeated 4)).ops == 2 && countLoops (repeated 4) == 1

private def physicalInstruction (kind : SysOpKind) (sites : List Site) : SysProg := .op
  { kind, qubits := sites, startAt := ⟨.lit 0, .ns⟩ }

private def physicalFragment : SysProg := .seq
  (physicalInstruction (.requestAncilla (.lit 1)) [Site.ancAt (.lit 0)])
  (.seq (physicalInstruction .route [Site.ancAt (.lit 0), Site.dataAt (.lit 1)])
    (physicalInstruction (.gate2q 0) [Site.ancAt (.lit 0), Site.dataAt (.lit 1)]))

-- Physical-site classification is independent of schedule feasibility.
#guard physicalOps physicalFragment == 3 && logicalOps physicalFragment == 0
#guard fullyPhysical physicalFragment == true
#guard (costOf physicalFragment).gate2q == 1 && (costOf physicalFragment).routes == 1
#guard fullyPhysical (.seq physicalFragment (measureAt 0 0)) == false
#guard fullyPhysical .skip == false

-- Free loop bounds must be visible even when the body contains only literal addresses.
#guard hasFreeIndex (.forRange "i" (.lit 0) (.var "R") ⟨.lit 54, .us⟩
  (measureAt 0 0)) == true
#guard hasFreeIndex (.forRange "i" (.lit 0) (.lit 4) ⟨.lit 54, .us⟩
  (measureAt 0 0)) == false

end FormalRV.QParamSpecSys.ControlTests
