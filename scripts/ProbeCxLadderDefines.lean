/-
  scripts/ProbeCxLadderDefines.lean — the PARSED shape of the three readout `define`s, dumped from
  `80_CainXu2026.prog` itself, so the `*_lookup` pins in `Audit/CainXu2026/ResourceProof.lean` are
  TRANSCRIBED FROM THE PARSE rather than guessed.  ⚠ I do not own that file; this is what its
  owner needs in order to move `tIdealRead_lookup` and `rotIdealRead_lookup`.

  Also re-derives the `Σ_m` readout sub-columns at the ADMISSIBLE point (`wExp=1, nA=3,
  numMults=3`) on the OLD and NEW arithmetic, so the whole-program line's new `t` and `rot` are a
  computation and not a re-quote.
-/
import FormalRV.QParamSpec.QParamFromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false

qparmspec_defs cxD from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
qparmspec_defs geD from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

open FormalRV.QParamSpec.QParamSpec in
def dumpD (tag : String) (ds : DefEnv) (nm : String) : IO Unit :=
  match ds.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── {tag} {nm}: NOT FOUND"
  | some (_, d) => IO.println s!"── {tag} {nm} params={d.params}\n     {repr d.body}"

#eval show IO Unit from do
  for nm in ["ladderLen", "tIdealRead", "rotIdealRead", "cliffIdealRead"] do
    dumpD "CX" cxD nm
    dumpD "GE" geD nm

/-- the ladder trip count, transcribed from the body's own bounds. -/
def lad (we na m i : Nat) : Nat := (m * we + i) - ((m * we) / na) * na

#eval show IO Unit from do
  IO.println "═══ Σ_m over numMults=3 of the readout sub-columns, at wExp=1 nA=3 ═══"
  let we := 1; let na := 3; let nm := 3
  let sL   := fun m => ((List.range we).map (fun i => lad we na m i)).sum
  let sMin := fun m => ((List.range we).map (fun i => min (lad we na m i) 1)).sum
  let sMon := fun m => ((List.range we).map (fun i => lad we na m i - 1)).sum
  let tot  := fun (f : Nat → Nat) => ((List.range nm).map f).sum
  IO.println s!"   per-m L      = {(List.range nm).map sL}"
  IO.println s!"   OLD  Σ t = {3 * tot sMin}   Σ rot = {3 * tot sL}   Σ cliff = {tot (fun m => we + 2 * sL m)}"
  IO.println s!"   NEW  Σ t = {2 * tot sMin}   Σ rot = {2 * tot sMon}  Σ cliff = {tot (fun m => we + 2 * sL m)}"
