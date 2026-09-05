/-
  scripts/EmitPhysExtraction.lean — THE PHYSICAL SYNDROME-EXTRACTION LISTING.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/EmitPhysExtraction.lean

  Writes `FormalRV/System/Exercises/90_PhysExtraction_d3.sysprog`: one full round of syndrome
  extraction for the [[9,1,3]] rotated surface patch, as PHYSICAL system calls, inside a loop whose
  bound is a PARAMETER.

  ⚠ Contrast with 10_DJ..70_Gidney2025 in the same directory: those are LOGICAL listings whose sites
  name code patches and whose resource lines read `gate2q: 0`.  This one names physical qubits.
-/
import FormalRV.System.PhysicalLowering
open FormalRV.System.SysProg FormalRV.System.PhysicalLowering FormalRV.QEC.Parametric

def D : Nat := 3

def main : IO Unit := do
  let c := surf3
  let body := extractionLoop D c (.var "R")
  let hdr :=
    s!"# 90_PhysExtraction_d3 — SYNDROME EXTRACTION AT THE PHYSICAL LEVEL.  GENERATED; regenerate\n" ++
    s!"#   with scripts/EmitPhysExtraction.lean.\n" ++
    "#\n" ++
    s!"# ⚠ EVERY SITE HERE IS A PHYSICAL QUBIT, not a code patch — that is what `space=phys` says.\n" ++
    s!"#   Data qubits 0..{c.n - 1} are the [[9,1,3]] rotated surface patch; {c.hx.length + c.hz.length} syndrome\n" ++
    s!"#   ancillas start at {c.n} and EACH IS ALLOCATED BY A SYSTEM CALL before use.\n" ++
    "#\n" ++
    "# ⚠ A TWO-QUBIT GATE IS ONLY PERMITTED BETWEEN QUBITS A `route` HAS BROUGHT TOGETHER, so each\n" ++
    "#   check routes its ancilla with its whole support before emitting a single CNOT.\n" ++
    "#\n" ++
    s!"# ★ THE LOOP BOUND IS THE PARAMETER `R`, not a literal.  This listing is the SAME SIZE at\n" ++
    s!"#   R = 3 and at R = 4096 — the property `nodes_independent_of_bounds` states.  A compressor\n" ++
    s!"#   over a flat listing could never produce it: it recovers a literal period, never `R`.\n" ++
    s!"# ★ TIMES BELOW ARE REAL TIME.  The schedule is computed in surface-code cycles and
" ++
    s!"#   converted ONCE, here, at the machine's declared cycle duration: 1 cycle = 1 µs
" ++
    s!"#   (SYSTEM_MODEL_ASSUMPTIONS.md; ge2021_cycle_time_us = 1; ftq_vm cycle_ns = 1000),
" ++
    s!"#   so a cycle count and its µs figure share a numeral.  ⚠ THE UNIT IS THE CLAIM.
" ++
    s!"# cycle = 1000 ns
" ++
    s!"# schedule d={D} react=10 factories=1\n" ++
    s!"# holds gate1q=1 gate2q={D} measure={D} transit={D} request_ancilla=1 " ++
    s!"request_magic={D + 2} decode_syndrome={D} pauli_frame_update=1\n"
  let txt := hdr ++ SysProg.prettySafe body ++ "\n"
  IO.FS.writeFile "FormalRV/Examples/SystemDemos/90_PhysExtraction_d3.sysprog" txt
  IO.println s!"90_PhysExtraction_d3: {(txt.splitOn "\n").length} lines, round period {roundPeriodOf D c} cycles"
