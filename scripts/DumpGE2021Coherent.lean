/-
  Emit the GE2021 **coherent-QFT** artifacts the FTQ VM reads.

      LEAN_NUM_THREADS=1 lake env lean --tstack=80000 --run scripts/DumpGE2021Coherent.lean

  ⚠ `--tstack` IS REQUIRED.  `alloc` and `lowerFlatN` walk a 13 764-event list by explicit recursion;
  the default 8 MB stack dies with "deep recursion" partway through, which manifests as a truncated
  listing rather than an error, so the flag is not optional.

  ## WHAT THIS EMITS THAT NOTHING ELSE DOES

  Every `.sysprog` in `ftq_vm/listings/` before this script is one of two things: a schedule of
  VANILLA Shor (`shor_*`), or a schedule of two REVERSIBLE Gidney-2025 leaves.  None of them is a
  paper's own program, and none contains a coherent QFT — `Circ.toPPMSym` refuses `H`, `Rz`, `ctrl`,
  `measure` and `cif`, which is every constructor a QFT is made of.

  `Descent/CoherentPPM.lean` lifts that restriction, so these are the first listings that schedule
  **GE2021's own frozen program, with the ideal (coherent) QFT the paper's success analysis assumes**
  (`main.tex:533`).  The semi-classical sibling is emitted beside it at the same environment, because
  the delta between the two is the object of the exercise and a delta between one program in this
  repo and a number in a paper is not measurable.

  ## ⚠ SCOPE, STATED IN THE ARTIFACT

  * `GE2021Paper.fullEnvG` is a **toy** environment (`bits = 6`, `N = 15`, `numMults = 3`).  It is
    the environment the frozen program is instantiated at, and both programs are read there so the
    comparison is like-for-like.  No figure here is an RSA-2048 figure; §3 of the accompanying
    report projects those parametrically and says so.
  * A listing is a **schedule**.  It is not evidence that the LP- or surface-encoded program computes
    anything: there is still no encoding map from GE2021's logical wires to code blocks.
-/
import FormalRV.System.PPMListing
import FormalRV.System.SurfacePPMListing
import FormalRV.Descent.CoherentPPM
import FormalRV.Shor.Program.GE2021IdealQFT

open FormalRV.System
open FormalRV.Descent.CoherentPPM
open FormalRV.Shor.Program
open FormalRV.Shor.Program.GateLang
open FormalRV.PPM.Prog
open FormalRV.Resource

/-- **THE ANCILLA POOL, AND WHY IT IS 8.**

Measured on this program at pool sizes 4, 8, 16, 32, 64, 128, 256: the greedy schedule is **34 046
layers at every one of them**, identical to the monotone lowering's.  So bounding the ancilla
footprint costs exactly nothing in schedule length — the width-2 pairing is blocked by DATA-patch
contention, never by an ancilla.  8 is taken as the smallest size with headroom over the deepest
block this program emits (`maxDepth = 5` ⇒ `rotAncN = 4` wires). -/
def POOL : Nat := 8

/-- Compile one instantiated `Circ` to a PPM program at its own wire bound.
Returns (pooled program, monotone program, dataW, monotone ancilla top, census). -/
def compilePPM (env : VarEnv) (p : Circ) : Option (PPMProg × PPMProg × Nat × Nat × Census) :=
  match Circ.toQParamPPMAST p with
  | none => none
  | some sym =>
      let es := QParamPPMAST.events env GidneyPrograms.arrs 0 sym
      let dw := Circ.wireBound env GidneyPrograms.arrs p
      let mono := alloc dw ⟨dw + 1, 0, []⟩ es
      let pooled := allocPool dw (dw + 1) POOL 0 ⟨dw + 1, 0, []⟩ es
      some (pooled.1, mono.1, dw, mono.2.anc, census es)

def pct (a b : Nat) : Nat := if b == 0 then 0 else (100 * a) / b

def main : IO Unit := do
  IO.println "══ GE2021 coherent-QFT → PPM → surgery schedule ══"
  let jobs : List (String × VarEnv × Circ) :=
    [ ("coherent",      GE2021IdealQFT.idealEnvG, GE2021IdealQFT.ge2021IdealQFTFullShorInst)
    , ("semiclassical", GE2021Paper.fullEnvG,     GE2021Paper.ge2021FullShorInst) ]
  for (nm, env, prog) in jobs do
    match compilePPM env prog with
    | none =>
        IO.eprintln s!"REFUSING {nm}: toQParamPPMAST = none — the program leaves the compiled fragment."
    | some (ppm, mono, dw, ancTop, cen) =>
      if ppm.isEmpty then
        IO.eprintln s!"REFUSING {nm}: the compiled PPM program is EMPTY — a silent `.getD []`."
      else if !(PPMProg.wf ppm) then
        IO.eprintln s!"REFUSING {nm}: the compiled PPM program is NOT well-formed."
      else if ppm.length != mono.length then
        IO.eprintln s!"REFUSING {nm}: pooling changed the STATEMENT COUNT ({ppm.length} vs \
{mono.length}) — the pool must reuse wires, never drop work."
      else if countMagicT ppm != countMagicT mono then
        IO.eprintln s!"REFUSING {nm}: pooling changed the MAGIC BUDGET — wires may be pooled, \
magic states may not."
      else do
        let gre  := PPMListing.greedySchedule 14 (by norm_num) ppm
        let sSer := SurfacePPMListing.surfaceSerial 27 (by norm_num) ppm
        let sGre := SurfacePPMListing.surfaceGreedy 27 (by norm_num) ppm
        IO.println s!"── {nm} ──"
        IO.println s!"   PPM statements   {ppm.length}"
        IO.println s!"   census           {repr cen}"
        IO.println s!"   countMagicT      {countMagicT ppm}"
        IO.println s!"   FOOTPRINT  data {dw} + pool {POOL} + flag 1 = {dw + POOL + 1} logical"
        IO.println s!"   ⚠ MONOTONE lowering would need {ancTop - dw} ancillas \
({dw + (ancTop - dw)} logical) — {(ancTop - dw) / POOL}× more, and the FTQ VM refuses it \
with BoardOverflow at d=27"
        IO.println s!"   serial layers    {ppm.length}"
        IO.println s!"   greedy layers    {gre.layers.length}   \
(speedup ×100 = {pct (100 * ppm.length) gre.layers.length})"
        -- ⚠ FOUR ARTIFACTS, NOT SIX.  Each of these is ~4.9 MB of flat text, so only the ones that
        -- are actually READ by a checker are written: the coherent program on BOTH machines and on
        -- both schedules (that is the parallelism and the code-family comparison), and the
        -- semi-classical sibling on the surface machine only (that is the coherent-vs-recycled
        -- delta).  The two combinations left out are regenerable by editing this list.
        --
        -- Surface machine (`ge2021-d27` / `ge2021-d27-1factory`): τ = d = 27.
        IO.FS.writeFile s!"ftq_vm/listings/ge2021_{nm}_surface_greedy.sysprog"
          (SurfacePPMListing.surfaceListing 27 10 28 sGre)
        if nm == "coherent" then
          -- LP / qLDPC machine (`cainxu-lp-d20`): τ_s = 14, d = 20.
          IO.FS.writeFile s!"ftq_vm/listings/ge2021_{nm}_lp_greedy.sysprog"
            (PPMListing.listing 20 gre)
          IO.FS.writeFile s!"ftq_vm/listings/ge2021_{nm}_surface_serial.sysprog"
            (SurfacePPMListing.surfaceListing 27 10 1 sSer)
          IO.println s!"   wrote 3 listings for {nm}"
        else
          IO.println s!"   wrote 1 listing for {nm}"
  IO.println "══ done ══"
