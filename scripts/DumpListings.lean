/-
Regenerate the audit artifacts the FTQ-VM reads.

    LEAN_NUM_THREADS=1 lake env lean --run scripts/DumpListings.lean

⚠⚠⚠ **DO NOT RUN THIS UNTIL `ftq_vm` READS THE CURRENT LANGUAGE.**  It calls
`SysProg.pretty` — the CURRENT printer — and writes into `ftq_vm/listings/`, whose consumer
(`ftq_vm/backend/parse_listing.py`) still speaks the PRE-MIGRATION dialect: cycles not
nanoseconds, `in … ..<` not `lo ≤ v < hi`, no `call`, no `gadget`, no `idle_extract`, `q[…]`
only.  MEASURED: 0 of the 26 checked-in listings contain ANY current construct, and 0 of the 11
`FormalRV/System/Exercises/*.sysprog` parse in `ftq_vm` at all.

★ RUNNING THIS WOULD SILENTLY REPLACE 26 READABLE FILES WITH 26 UNREADABLE ONES.  Worse, if the
grammar were widened WITHOUT first porting the cost model, a current listing would parse and
then be priced on the cycle table — a silent ~1000× error, strictly worse than today's clean
refusal.  Port the ns cost model FIRST, the grammar second.

The files under `ftq_vm/listings/` are checked in, and this script is the ONLY thing that may write
them.  That is the provenance rule: the VM's round-trip (`ftq_vm/backend/roundtrip.py`) is evidence
about the Lean program only if the text it reads is what Lean printed.  A hand-edited listing would
make the whole cross-check circular in the wrong direction — the VM would be confirming a file
someone wrote to make it pass.

Re-run this after changing any program in `FormalRV/System/ShorSchedule.lean`, then re-run

    python -m ftq_vm.backend.roundtrip

and expect it to still agree.  If it does not, the listing and the theorems have diverged.
-/
import FormalRV.System.ShorSchedule
import FormalRV.System.Compile
import FormalRV.QEC.Kernel.ShorIndexed
import FormalRV.System.PPMListing
import FormalRV.Descent.Parametric
import FormalRV.Descent.ShorCapstoneWF
import FormalRV.Descent.FixedBridgeProof
import FormalRV.Audit.Gidney2025.L3_PPM
import FormalRV.Audit.GidneyEkera2021.FullSyscallListing

open FormalRV.System

/-! ## ★★★★★★ THE UNTRUSTED `PPMSym` WALKER.

⚠ **IT LIVES HERE AND NOT IN `System/` ON PURPOSE.**  It needs `Descent.PPMSym`, and `System/`
imports no `Descent/`.  It does not need to be trusted: `PPMListing.segsCertify` decides whether
whatever it proposes actually denotes the program, and `segListing` returns `none` otherwise.  So the
walker is free to be heuristic, and this file is free to be a script.

⚠ **WHY A WALKER AT ALL.**  `PPMSym.rots` unrolls `forRange` into a `foldl` over `List.range`, so by
the time any `PPMStmt` exists the loops are gone and their BOUNDS with them.  Searching the flat
output for a period can only ever recover a literal count; reading `PPMSym` recovers the loop the
program was written with.  That is the difference between a compressed listing and a parametric one. -/

open FormalRV.Descent FormalRV.PauliRotation FormalRV.Shor.Program.GateLang in
/-- Segments of a `PPMSym` subtree, threading the ancilla and outcome-slot counters exactly as
`lowerFlat` does.  A `forRange` becomes a loop segment when it starts at 0, runs at least three
trips, has trip-uniform body length, and its sites are affine; otherwise its trips are walked
individually so that INNER loops are still found. -/
partial def segsOf (env : VarEnv) (a s : Nat) (p : PPMSym) : List PPMListing.Seg × Nat × Nat :=
  let rs := PPMSym.rots env [] 0 p
  let aNext := a + (rs.map rotAnc).sum
  let sNext := s + (rs.map rotSlots).sum
  match p with
  | .app x y =>
      let rx := segsOf env a s x
      let ry := segsOf env rx.2.1 rx.2.2 y
      (rx.1 ++ ry.1, ry.2.1, ry.2.2)
  | .forRange v lo hi b =>
      let l := lo.eval env []
      let h := hi.eval env []
      let flat := lowerFlat a s rs
      let trips := h - l
      let bodyLen := if trips == 0 then 0 else flat.length / trips
      let rolled : Option PPMListing.Seg :=
        if l == 0 && trips ≥ 3 && bodyLen * trips == flat.length then
          match PPMListing.proposeLoop flat bodyLen with
          | some A => if A.certifies flat then some (.loop v A) else none
          | none => none
        else none
      match rolled with
      | some sg => ([sg], aNext, sNext)
      | none =>
          -- fall back: walk each trip, so inner loops are still recovered
          (List.range trips).foldl (fun st k =>
            let r := segsOf ((v, l + k) :: env) st.2.1 st.2.2 b
            (st.1 ++ r.1, r.2.1, r.2.2)) (([] : List PPMListing.Seg), a, s)
  | _ => ([.flat (lowerFlat a s rs)], aNext, sNext)

/-- ⚠ SEAM 2 — THE COMPILER'S DURATION MODEL MUST TRAVEL WITH THE ARTIFACT.

The period `sched` emits is derived from `Compile.opHold`; the VM checks ownership against
`Machine.durations`.  They agreed at d = 27 and NOTHING CHECKED THAT THEY AGREED — both documents
recorded it as "maintained by hand across a language boundary", which is a promise, not a check.
Emitting the table turns it into one: the VM compares every entry and faults on disagreement,
exactly as it does for `d` / `react` / `F`.

⚠ It caught a defect on its first use, in the LEAN half: `opHold .pauliFrameUpdate` was 0 — a
zero-duration occupancy, which `VM.Occ.OK` forbids and `zero_duration_hides_conflicts` exhibits as
the cheat that hides every conflict.  `opHold_pos` now rules it out for every kind. -/
def holds (d : Nat) : String :=
  let h := fun k => Compile.opHold d k
  s!"# holds gate1q={h (.gate1q 0)} gate2q={h (.gate2q 0)} measure={h (.measure 0)} " ++
  s!"transit={h (.transit 0)} request_ancilla={h .requestAncilla} " ++
  s!"request_magic={h (.requestMagic 0)} decode_syndrome={h (.decodeSyndrome (.lit 0))} " ++
  s!"pauli_frame_update={h .pauliFrameUpdate}
"

/-- ⚠ A7 — THE LISTING MUST RECORD THE MACHINE ITS LITERALS WERE COMPUTED FOR.

A schedule's block spacing and loop periods are LITERALS: 135 and 1080 in `shor_full.sysprog` are
`blockCyclesF 27 1` and `toffoliCycles 27`.  Nothing in the printed text recorded that, so the same
text ran against a `d = 51` machine and was priced without complaint — a d=27 schedule accepted as a
d=51 schedule.  `MergeTooShort` cannot catch it, because `request_magic` leaves no measurement
record and the distance never enters.

Same class as the `12000`-vs-`135` bug the `Time` type was introduced to prevent: the UNIT travelled
with the magnitude and the DISTANCE did not.  The VM reads this header and raises `ScheduleMismatch`
when it disagrees with the machine. -/
def provenance (d react F : Nat) : String :=
  s!"# schedule d={d} react={react} factories={F}
" ++ holds d

def main : IO Unit := do
  IO.FS.writeFile "ftq_vm/listings/shor_adder_T4.sysprog"
    (provenance 27 10 1 ++ SysProg.SysProg.pretty (ShorSchedule.adderLoop 8 4 27 0 0 4) ++ "\n")
  IO.FS.writeFile "ftq_vm/listings/shor_adder_T200.sysprog"
    (provenance 27 10 1 ++ SysProg.SysProg.pretty (ShorSchedule.adderLoop 8 4 27 0 0 200) ++ "\n")
  IO.FS.writeFile "ftq_vm/listings/shor_adder_symbolic.sysprog"
    (provenance 27 10 1 ++ SysProg.SysProg.pretty (ShorSchedule.adderLoopP 27 1) ++ "\n")
  IO.FS.writeFile "ftq_vm/listings/shor_modexp.sysprog"
    (provenance 27 10 1 ++ SysProg.SysProg.pretty (ShorSchedule.modExpLoopP 27 1) ++ "\n")
  IO.FS.writeFile "ftq_vm/listings/shor_iqft.sysprog"
    (provenance 27 10 1 ++ SysProg.SysProg.pretty (ShorSchedule.iqftLoopP 27 1) ++ "\n")
  IO.FS.writeFile "ftq_vm/listings/shor_full.sysprog"
    (provenance 27 10 1 ++ SysProg.SysProg.pretty (ShorSchedule.shorFullP 27 1) ++ "\n")
  IO.FS.writeFile "ftq_vm/listings/shor_full_28factories.sysprog"
    (provenance 27 10 28 ++ SysProg.SysProg.pretty (ShorSchedule.shorFullP 27 28) ++ "
")
  IO.FS.writeFile "ftq_vm/listings/shor_iqft_wide.sysprog"
    (provenance 27 10 1 ++ SysProg.SysProg.pretty (ShorSchedule.iqftLoopWideP 27 1) ++ "
")
  -- ★ COMPILED, not transcribed: `sched` applied to the QEC layer's own `shorI`.
  IO.FS.writeFile "ftq_vm/listings/shor_compiled.sysprog"
    (provenance 27 10 1 ++ SysProg.SysProg.pretty (Compile.sched 27 10 1 FormalRV.QEC.Kernel.ShorIndexed.shorI) ++ "
")
  -- ────────────────────────────────────────────────────────────────────────────────────────
  -- ★★★★★ THE LP-CODE PARALLEL-PPM LISTINGS.  A DIFFERENT MACHINE: `cainxu-lp-d20`.
  --
  -- ⚠ These carry `d=20` and a tau_s=14 hold table, NOT d=27.  Running them on a GE2021 preset
  -- raises `ScheduleMismatch`, and running the nine GE2021 listings on the LP machine does too.
  -- That is the provenance gate working, not a bug.
  --
  -- ⚠ `groundPPM` ends in `.getD []`, so a FAILED compilation silently returns the EMPTY program
  -- and every count taken from it would pass vacuously.  The guard below is the whole reason this
  -- block is not three lines.
  let ppm := FormalRV.Descent.groundPPM 2 3 2 2
  if ppm.isEmpty then
    IO.eprintln "REFUSING to write the LP listing: groundPPM 2 3 2 2 = [] -- `.getD []` swallowed a
compile failure, so the artifact would be vacuous."
  else
    let sched := PPMListing.serialise 14 (by norm_num) ppm
    IO.FS.writeFile "ftq_vm/listings/shor_lp_ppm_serial.sysprog" (PPMListing.listing 20 sched)
    IO.println s!"LP serial listing: {ppm.length} PPM statements -> {sched.layers.length} surgery layers"
    -- ★★★★★★ THE SAME PROGRAM, SCHEDULED WIDTH-2 BY `Sched.greedyLayers`.
    --
    -- ⚠ THIS IS THE ONE THAT MAKES THE PARALLELISM CLAIM CHECKABLE.  The serial listing above is
    -- width 1 throughout, so it demonstrates the FORMAT and no parallelism at all; `demoParallel`
    -- is two hand-written statements.  This is Shor's own arithmetic, paired by a scheduler whose
    -- output is proved to pass `layeringOK ppmCompat` (`greedy_layering_ok` +
    -- `ppmCompat_of_sitesDisjoint`) and proved to be admitted by the VM's ownership check
    -- (`greedySchedule_layer_admitted`) BEFORE the file is written.
    --
    -- ⚠ The layer count printed here is the whole empirical result.  It is NOT ⌈n/2⌉:
    -- `greedySchedule_cannot_beat_halving` bounds it below by that, and the gap is what patch
    -- contention costs.
    let gsched := PPMListing.greedySchedule 14 (by norm_num) ppm
    IO.FS.writeFile "ftq_vm/listings/shor_lp_ppm_greedy.sysprog" (PPMListing.listing 20 gsched)
    IO.println s!"LP greedy listing: {ppm.length} PPM statements -> {gsched.layers.length} surgery \
layers (serial would be {ppm.length}; floor is {(ppm.length + 1) / 2})"
  -- The width-2 layer: two merges in ONE window, `ppmCompat`-checked both ways.
  IO.FS.writeFile "ftq_vm/listings/shor_lp_ppm_parallel.sysprog"
    (PPMListing.listing 20 PPMListing.demoParallel)
  -- ────────────────────────────────────────────────────────────────────────────────────────
  -- ★★★★★★ END-TO-END QPE, ON THE OBJECT THE LP15 LEDGER IS BUILT FROM.
  --
  -- ⚠ WHAT WAS WRONG BEFORE.  Every LP listing above is `groundPPM`, i.e. `shorArith` = "the
  -- vanilla-Shor modular multiplier, gadget calls inlined" — its own docstring says it is
  -- `shorProgram`'s loop body WITH THE QPE `ctrl` WRAPPER REMOVED.  So there was no H layer, no
  -- controlled-power ladder, no inverse QFT and no phase readout in any shipped LP artifact, and
  -- calling it "Shor" overstated it.
  --
  -- `ShorCapstoneWF.shorPPM` is the whole compiled program: `lowerFlat n 0 (qpeRots (k+1) …)` —
  -- H layer ++ oracle ++ banded inverse QFT — followed by `measurePhasePPM`, the phase-register
  -- measure-and-reset sweep.  The oracle is `framedOracleGate 1 2 3 2 2`, which is EXACTLY the gate
  -- `Audit/CainXu2026/VanillaShorOnLP15.orc1` is `gateRots` of, i.e. the object whose census gives
  -- the 25 097-seam ledger.  So this listing and that ledger are about one program.
  --
  -- ⚠ `--tstack` IS REQUIRED.  `lowerFlat` recurses once per rotation and the oracle has 9 909 of
  -- them; at the default interpreter stack this dies with "deep recursion was detected".  Run
  --     LEAN_NUM_THREADS=1 lake env lean --tstack=40000 --run scripts/DumpListings.lean
  let qpe := FormalRV.Descent.ShorCapstoneWF.shorPPM 12 1 2 40
               (FormalRV.Descent.FixedBridgeProof.framedOracleGate 1 2 3 2 2)
  if qpe.isEmpty then
    IO.eprintln "REFUSING to write the QPE listing: shorPPM returned the empty program."
  else
    -- ⚠ ONLY THE GREEDY SCHEDULE IS WRITTEN, AND THAT IS NOT LAZINESS.  A serial QPE listing would
    -- be a second 3 MB artifact carrying no information the greedy one lacks: the serial window
    -- count IS the merge count, and every merge appears in the greedy listing.  So the VM recovers
    -- both numbers — and hence the speedup — from ONE file (`crosscheck_lp.check_parallel_speedup`).
    let qgre := PPMListing.greedySchedule 14 (by norm_num) qpe
    IO.FS.writeFile "ftq_vm/listings/shor_lp_qpe_greedy.sysprog" (PPMListing.listing 20 qgre)
    IO.println s!"LP end-to-end QPE: {qpe.length} PPM statements -> greedy {qgre.layers.length} \
layers (serial would be {qpe.length}; floor {(qpe.length + 1) / 2})"
  -- ────────────────────────────────────────────────────────────────────────────────────────
  -- ★★★★★★ THE FIRST *PARAMETRIC* LP LISTING — a `forRange`, not a flat block.
  --
  -- ⚠ AND ITS SCOPE IS A MEASUREMENT, NOT A PREFERENCE.  `PPMListing.findLoop` certifies a loop
  -- only when the emitted sites really are affine in the trip index, with at least THREE trips (a
  -- two-trip proposal reads its strides from the only two trips it is then checked against, so it
  -- certifies unconditionally — see `two_trip_certificate_is_vacuous`).  Under that check:
  --
  --     hLayerRots 8   lowered  ->  body 9,  8 trips  — 100%
  --     measurePhasePPM 8       ->  body 2,  8 trips  — 100%
  --     aqft2Rots 8    lowered  ->  NO CERTIFIED LOOP
  --     groundPPM 2 3 2 2       ->  NO CERTIFIED LOOP
  --     groundPPM 3 5 2 3       ->  NO CERTIFIED LOOP
  --
  -- So the QPE preparation layer and the phase readout are parametric; the inverse QFT and the
  -- 25 062-seam ORACLE are not, at any size tested.  The oracle is ~99% of the end-to-end program,
  -- which is why `shor_lp_qpe_greedy.sysprog` above stays flat and 3 MB.
  --
  -- BOTH forms of the same program are written, so the VM can check that the loop expands to
  -- exactly the flat schedule (`crosscheck_lp.check_parametric_expands_to_flat`).  A parametric
  -- listing nobody expanded is a claim about a printer.
  let hl := FormalRV.PauliRotation.lowerFlat 40 0 (FormalRV.PauliRotation.hLayerRots 8)
  match PPMListing.loopListing 20 14 20 hl with
  | none =>
      IO.eprintln "REFUSING to write the parametric listing: no certified loop in the H layer."
  | some txt => do
      IO.FS.writeFile "ftq_vm/listings/shor_lp_qpe_hlayer_param.sysprog" txt
      IO.FS.writeFile "ftq_vm/listings/shor_lp_qpe_hlayer_flat.sysprog"
        (PPMListing.listing 20 (PPMListing.serialise 14 (by norm_num) hl))
      IO.println s!"LP parametric listing: {hl.length} statements -> one loop header"
  -- ────────────────────────────────────────────────────────────────────────────────────────
  -- ★★★★★★ THE PARAMETRIC ORACLE LISTING — loops taken from the PROGRAM, not from its output.
  --
  -- ⚠ The bounds here are `PPMSym`'s own, so they are the loops `modMulMCP` was written with.  Where
  -- a loop is not expressible as one `SysProg.forRange` body the walker unrolls it and says so; the
  -- residual is then a property of the ALGORITHM (the multiplier is specialised to the constants
  -- `a`, `N`, so its `ite`s branch per trip and the trips genuinely differ), not of this emitter.
  -- ⚠ `bits = 3`, NOT the `bits = 2` of the listings above.  At `bits = 2` the multiplier's loops
  -- run TWO trips, and a two-trip loop is refused because its certificate would be vacuous
  -- (`two_trip_certificate_is_vacuous`).  So "0 loops at bits = 2" is a fact about the instance
  -- size, not about the emitter — which is exactly why the point is moved rather than the floor.
  let oracle := FormalRV.Descent.groundPPM 3 5 2 3
  match FormalRV.Descent.Circ.toPPMSym (FormalRV.Descent.shorArith 3 5 2 3) with
  | none => IO.eprintln "REFUSING the parametric oracle listing: toPPMSym = none"
  | some sym => do
      let segs := (segsOf [] 40 0 sym).1
      match PPMListing.segListing 20 14 segs oracle with
      | none =>
          IO.eprintln "REFUSING the parametric oracle listing: the segmentation does NOT certify \
against groundPPM 3 5 2 3 -- the walker and the ground compiler disagree."
      | some txt => do
          IO.FS.writeFile "ftq_vm/listings/shor_lp_oracle_param.sysprog" txt
          IO.FS.writeFile "ftq_vm/listings/shor_lp_oracle_flat.sysprog"
            (PPMListing.listing 20 (PPMListing.serialise 14 (by norm_num) oracle))
          IO.println s!"LP parametric ORACLE: {segs.length} segments, \
{PPMListing.loopSegs segs} of them loops, rolling {PPMListing.rolledStmts segs} of \
{oracle.length} statements ({(100 * PPMListing.rolledStmts segs) / oracle.length}%)"
  -- ────────────────────────────────────────────────────────────────────────────────────────
  -- ★★★★★★ THE GIDNEY-2025 LISTINGS.  The first `.sysprog` artifacts in this repo that come
  -- from the G25 program rather than from vanilla Shor.
  --
  -- ⚠ SCOPE, STATED IN THE ARTIFACT ITSELF.  These schedule the two REVERSIBLE leaves of the G25
  -- density column (`cxCascadeOn`, `ppBuildOn`).  They are NOT the per-prime body: `gOnePrimeOn`
  -- contains the `mz`/`mx`/`mx_rz` release cells and the phase gates, which `Circ.rots?` refuses
  -- — proved constructor by constructor in `FormalRV.Descent.MeasuredPPMGap`.  A listing named
  -- "gidney25" that silently scheduled the empty program would be exactly the vacuity that file
  -- exists to block, so both objects are guarded below AND pinned by kernel-checked length and
  -- seam theorems in `Audit/Gidney2025/L3_PPM.lean`.
  let g25cx := FormalRV.Audit.Gidney2025.L3PPM.cxCascadePPM
  let g25pp := FormalRV.Audit.Gidney2025.L3PPM.ppBuildPPM
  if g25cx.isEmpty || g25pp.isEmpty then
    IO.eprintln "REFUSING to write the G25 listings: a G25 gadget lowered to the EMPTY PPM \
program -- `.getD []` swallowed a compile failure, so the artifact would be vacuous."
  else
    let g25cxSched := PPMListing.greedySchedule 14 (by norm_num) g25cx
    let g25ppSched := PPMListing.greedySchedule 14 (by norm_num) g25pp
    IO.FS.writeFile "ftq_vm/listings/gidney25_cxcascade_greedy.sysprog"
      (PPMListing.listing 20 g25cxSched)
    IO.FS.writeFile "ftq_vm/listings/gidney25_ppbuild_greedy.sysprog"
      (PPMListing.listing 20 g25ppSched)
    IO.println s!"G25 cxCascade: {g25cx.length} PPM statements -> greedy \
{g25cxSched.layers.length} layers (serial would be {g25cx.length})"
    IO.println s!"G25 ppBuild:   {g25pp.length} PPM statements -> greedy \
{g25ppSched.layers.length} layers (serial would be {g25pp.length})"
  -- ────────────────────────────────────────────────────────────────────────────────────────
  -- ★★★★★★ THE FULL-SYSCALL LISTING: the T-FACTORY CALL, IN THE ARTIFACT.
  --
  -- Every listing above emits `measure` + `decode_syndrome` and nothing else, so the magic-state
  -- demand never reached the text (`ParametricPPMSurgery.emit_no_magic_syscall` proves it).  This
  -- one emits `request_magic`, and `FullSyscall.emitFull_magic_count` proves the count in the
  -- listing equals the count in the program.
  --
  -- ⚠ SURFACE machine, d=27 — NOT the LP machine: `cainxu-lp-d20` has `factory_count = None`, so
  -- the magic bank is unmodelled there and the call would be priced at zero.
  -- ⚠ `alloc_ancilla` / `route` are NOT emitted: every shipped preset has `alloc_latency_base`
  -- and `routing_latency_base` = None, so the VM raises `ZeroDuration` on them.
  let fsPPM := FormalRV.Descent.groundPPM 2 3 2 2
  if fsPPM.isEmpty then
    IO.eprintln "REFUSING to write the full-syscall listing: groundPPM 2 3 2 2 = []"
  else
    let fsSched := PPMListing.greedySchedule 27 (by norm_num) fsPPM
    IO.FS.writeFile "ftq_vm/listings/shor_fullsyscall_28factories.sysprog"
      (FormalRV.Audit.GidneyEkera2021.FullSyscall.listingFull 27 10 28 fsSched)
    IO.FS.writeFile "ftq_vm/listings/shor_fullsyscall_1factory.sysprog"
      (FormalRV.Audit.GidneyEkera2021.FullSyscall.listingFull 27 10 1 fsSched)
    IO.println s!"FULL-SYSCALL: {fsPPM.length} PPM statements -> {fsSched.layers.length} layers, magic requests = {FormalRV.Resource.countMagicT fsPPM + FormalRV.Resource.countMagicCCZ fsPPM}"
    -- ★★★★★★ AND THE COMPLETE SYSTEM-CALL LISTING: alloc_ancilla + route + request_magic +
    -- measure + decode_syndrome.  Target machine `ge2021-d27-routed`, the preset that DECLARES
    -- the allocation and routing cost models (`system_params.py`; the numbers are the repo's own).
    -- allocSlot = 27 + 1*1400 patches; routeSlot = 27 + 3*4 sites, both from that preset.
    IO.FS.writeFile "ftq_vm/listings/shor_syscalls_routed.sysprog"
      (FormalRV.Audit.GidneyEkera2021.FullSyscall.listingSys 27 10 1 1500 40 fsSched)
    IO.println s!"FULL SYSCALLS (routed): alloc 1 + route/merge/decode {fsPPM.length} each + {FormalRV.Resource.countMagicT fsPPM} magic"
  IO.println "listings regenerated from FormalRV.System.ShorSchedule"
