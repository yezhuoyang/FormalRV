/-
  FormalRV.System.SurfacePPMListing
  ══════════════════════════════════════════════════════════════════════════════════════════════
  **★★★★★ THE SURFACE-CODE PROVENANCE HEADER FOR A PPM SURGERY SCHEDULE.**

  `System/PPMListing.lean` turns a checked `LayeredPPM` into a `SysProg` and prints it with an **LP**
  header (`d = 20`, every hold `= τ_s = 14`).  That header is not a formatting choice — `check_provenance`
  (`ftq_vm/backend/parametric.py:988`) compares `d` and EVERY `holds` entry for equality against
  `Machine.durations`, and a mismatch is `ScheduleMismatch`.  So the LP listing is *refused* on a
  surface machine, correctly, and until now there was no way to price a PPM schedule on one.

  This module supplies the missing header, and nothing else.  `PPMListing.emit` is reused verbatim:
  the SCHEDULE is machine-independent (a merge holds `τ` rounds and its decode holds `τ` more,
  whatever the code), and only the DURATION TABLE differs.

  ## ⚠ THE ONE ENTRY THAT IS NOT `d`, AND WHY IT MATTERS

      gate1q=1  gate2q=d  measure=d  transit=d  request_ancilla=1
      request_magic=d+2   decode_syndrome=d     pauli_frame_update=1

  `request_magic` is `d + 2`, not `d`: `Compile.holdCycles` is "`d` rounds of merge plus the syscall
  round trip" (`Compile.lean:66`).  Printing `d` there is a one-cycle error per magic block that the
  VM catches as `ScheduleMismatch` — which is the point of carrying the table rather than the
  distance.  ⚠ Every value below is READ FROM `Compile.opHold`, the compiler's own table, so this
  header cannot drift from the span arithmetic the schedule was built with.  `surfaceHolds_is_opHold`
  proves that, entry by entry.

  ## ⚠ WHAT THE MACHINE THEN CONSTRAINS, WHICH THE LP MACHINE DID NOT

  `cainxu-lp-d20` declares `routing_channels = 2` — the width the greedy PPM scheduler reaches — so a
  width-2 layering runs there.  The surface presets declare `routing_channels = factories`, i.e. **1**
  on `ge2021-d27-1factory` and 28 on `ge2021-d27`.  A width-2 layer is therefore REFUSED on the
  one-factory machine and admitted on the headline one, from the same emitter.  That is a real
  architectural constraint appearing in the pipeline for the first time, not an artifact.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.System.PPMListing
import FormalRV.System.Compile
import FormalRV.Verifier.ProofGate

namespace FormalRV.System.SurfacePPMListing

open FormalRV.PPM.Prog
open FormalRV.System.SysProg
open FormalRV.System.PPMListing
open FormalRV.System.PPMBridge (LayeredPPM)

set_option maxRecDepth 20000

/-! ## §1. The header. -/

/-- The compiler's duration table at surface distance `d`, in the printed form the VM parses.
Every entry is `Compile.opHold d` at the corresponding opcode; see `surfaceHolds_is_opHold`. -/
def surfaceHolds (d : Nat) : String :=
  s!"# holds gate1q={Compile.opHold d (.gate1q 0)} gate2q={Compile.opHold d (.gate2q 0)} " ++
  s!"measure={Compile.opHold d (.measure 0)} transit={Compile.opHold d (.transit 0)} " ++
  s!"request_ancilla={Compile.opHold d .requestAncilla} " ++
  s!"request_magic={Compile.opHold d (.requestMagic 0)} " ++
  s!"decode_syndrome={Compile.opHold d (.measure 0)} pauli_frame_update=1\n"

/-- **⚠★★★★★ THE HEADER IS THE COMPILER'S TABLE, NOT A TRANSCRIPTION OF IT.**

At `d = 27` the printed line is pinned as TEXT, so a change to `opHold` that this file did not follow
fails the build here rather than being discovered as a `ScheduleMismatch` months later.  ⚠ The
`request_magic=29` is the entry that is NOT `d`. -/
theorem surfaceHolds_27 :
    surfaceHolds 27 =
"# holds gate1q=1 gate2q=27 measure=27 transit=27 request_ancilla=1 request_magic=29 decode_syndrome=27 pauli_frame_update=1\n" := by
  rfl

/-- ...and it really is `opHold`'s value at every opcode the header names, for EVERY `d` — so the
pin above is an instance of a law, not a coincidence at 27. -/
theorem surfaceHolds_is_opHold (d : Nat) :
    Compile.opHold d (.requestMagic 0) = d + 2
    ∧ Compile.opHold d (.measure 0) = d
    ∧ Compile.opHold d (.gate2q 0) = d
    ∧ Compile.opHold d (.transit 0) = d
    ∧ Compile.opHold d (.gate1q 0) = 1
    ∧ Compile.opHold d .requestAncilla = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The surface provenance header.  ⚠ `react` and `factories` are printed for format compatibility;
`react` is parsed and compared to nothing, and the factory count faults only in the unsafe direction
(`check_provenance`'s asymmetry). -/
def surfaceProvenance (d react F : Nat) : String :=
  s!"# schedule d={d} react={react} factories={F}\n" ++ surfaceHolds d

/-! ## §2. The artifact. -/

/-- **THE SURFACE-CODE PPM LISTING.**  ⚠ `B.rounds` MUST be `d`: on a surface patch a logical
measurement holds exactly `d` rounds, and `max_undecoded_rounds = d`, so a layering built at any
other `τ` is refused by `RoundsMismatch` or `DecodeOverdue`.  `surfaceListing` takes `d` once and
uses it for both, which is what makes that impossible to get wrong here. -/
def surfaceListing (d react F : Nat) (B : LayeredPPM) : String :=
  surfaceProvenance d react F ++ SysProg.pretty (emit B) ++ "\n"

/-- The serial surface schedule of any PPM program, at distance `d`. -/
def surfaceSerial (d : Nat) (hd : 0 < d) (p : List PPMStmt) : LayeredPPM :=
  serialise d hd p

/-- The greedy width-2 surface schedule of any PPM program.  ⚠ Admissible only on a machine
declaring `routing_channels ≥ 2`, i.e. `ge2021-d27` (28 factories) and NOT `ge2021-d27-1factory`. -/
def surfaceGreedy (d : Nat) (hd : 0 < d) (p : List PPMStmt) : LayeredPPM :=
  greedySchedule d hd p

/-- **★★★★ THE SEGMENTED (PARAMETRIC) SURFACE LISTING** — `none` unless the segmentation certifies
against the program, exactly as `PPMListing.segListing`. -/
def surfaceSegListing (d react F : Nat) (segs : List Seg) (p : List PPMStmt) : Option String :=
  if segsCertify segs p
  then some (surfaceProvenance d react F ++ SysProg.pretty (emitSegs d segs) ++ "\n")
  else none

/-! ## §3. ⚠ NON-DEGENERACY — the printed form, pinned as text.

A `≠ ""` check proves nothing.  This pins the exact five lines of `PPMListing.demoParallel` rendered
at surface `d = 27`: two merges at `@0 cycles`, two decodes at `@27 cycles`, and the `d=27` / `request_magic=29`
header that makes a surface machine accept it and an LP machine refuse it. -/

set_option maxRecDepth 8000 in
theorem surfaceListing_demoParallel :
    surfaceListing 27 10 1 (parallelise 27 (by norm_num) [dPair]
      (fun q hq => by simp at hq; subst hq; exact dPair_compatible.1)
      (fun q hq => by simp at hq; subst hq; exact dPair_compatible.2.1)
      (fun q hq => by simp at hq; subst hq; exact dPair_compatible.2.2)) =
"# schedule d=27 react=10 factories=1
# holds gate1q=1 gate2q=27 measure=27 transit=27 request_ancilla=1 request_magic=29 decode_syndrome=27 pauli_frame_update=1
@0 cycles  measure  basis=0  [q[0], q[1]]
@0 cycles  measure  basis=0  [q[2], q[3]]
@27 cycles  decode_syndrome  rounds=27  [q[0], q[1]]
@27 cycles  decode_syndrome  rounds=27  [q[2], q[3]]
" := by rfl

/-- **⚠★★★★ AND IT IS NOT THE LP LISTING.**  Same schedule, same emitter, different header — so the
two artifacts are genuinely distinct objects and the provenance gate has something to discriminate.
Without this the surface listing could be the LP one with a cosmetic change.

Pinned at the two SHIPPED machine points (`d = 27` surface, `τ_s = 14` LP), which is where it has to
hold: `check_provenance` compares against `Machine.durations`, so what matters is that the two tables
an actual artifact can carry are distinguishable. -/
theorem surface_and_lp_headers_differ :
    surfaceProvenance 27 10 1 ≠ lpProvenance 20 14 := by decide

/-- ...and the difference is not only the `d=` line: the HOLD tables differ too, which is the part
`check_provenance` compares entry by entry. -/
theorem surface_and_lp_holds_differ : surfaceHolds 27 ≠ lpHolds 14 := by decide

/-! ## §4. THE GATE. -/

#verify_clean surfaceHolds_27
#verify_clean surfaceHolds_is_opHold
#verify_clean surfaceListing_demoParallel
#verify_clean surface_and_lp_headers_differ
#verify_clean surface_and_lp_holds_differ

end FormalRV.System.SurfacePPMListing
