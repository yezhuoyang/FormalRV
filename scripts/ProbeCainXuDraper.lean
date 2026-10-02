/-
  scripts/ProbeCainXuDraper.lean — SCRATCH PROBE (delete when done).

  ★★★ **THE CIRCUIT RAIL, MEASURED — NOT TRANSCRIBED.**

  `CainXu2026.prog`'s QCLA `resource` lines are now DRAPER's closed forms, quoted from
  `Library/quant-ph.0406142/source/log-adder.tex`.  The question is whether our CIRCUIT costs that.

  ⚠ RAIL 1 (the spec rail, `SExpr.evalF cxDefs`) CANNOT BE `#eval`'d: `evalF` lands in ℂ and `toN`
  is `noncomputable` — QParamExpr.lean §4 ships exactly ONE interpreter, by design.  So rail 1 is
  discharged SYMBOLICALLY, in `ResourceProof.lean`, and this probe supplies rail 2:

    RAIL 2:  `Circ.cost?` on `elabAt cxGadgets` of the gadget's own CALL — the elaboration of the
             real parse of the real file, priced by the frozen leaf costs.

  Its output is compared against Draper's closed forms in
  `scratchpad/draper_vs_ours.py`.  ⚠ A circuit that fails to fully elaborate prices as `none`, and
  that is REPORTED rather than skipped — `refusals-cannot-see-a-dropped-gadget-call`.
-/
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof
import FormalRV.Descent.CoherentPPM

open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)

def circCost (c : Circ) : Option Cost :=
  Circ.cost? [] [] (elabAt cxGadgets [] 200 [] c)

def widths : List Nat := (List.range 64).map (· + 1)

def emit (nm : String) (mk : Nat → Nat → Circ) : IO Unit := do
  for n in widths do
    let lg := Nat.log 2 n
    match circCost (mk n lg) with
    | none   => IO.println s!"{nm},{n},{lg},NONE,NONE,NONE"
    | some c => IO.println s!"{nm},{n},{lg},{c.toff},{c.cliff},{c.t}"

def dumpDef (nm : String) : IO Unit :=
  match cxDefs.find? (fun kv => kv.1 == nm) with
  | none => IO.println s!"# DEFINE {nm}: NOT FOUND"
  | some (_, d) => IO.println s!"# DEFINE {nm}({d.params}) = {repr d.body}"

def main : IO Unit := do
  for nm in ["wgt", "popCount", "pToff", "gToff", "cToff", "carryToff", "oopToff", "oopCliffD",
             "ipToff", "ipCliffD", "ctrlToff", "ctrlCliffD"] do
    dumpDef nm
  IO.println "gadget,n,lg,toff,cliff,t"
  emit "qclaCarry" (fun n lg =>
    Circ.call "qclaCarry" [.lit n, .lit lg, .lit 0, .lit 1, .lit (2*n), .lit (4*n)] MapExpr.idM)
  emit "qclaOutOfPlace" (fun n lg =>
    Circ.call "qclaOutOfPlace"
      [.lit n, .lit lg, .lit 0, .lit n, .lit 1, .lit (2*n), .lit (4*n)] MapExpr.idM)
  emit "qclaInPlace" (fun n lg =>
    Circ.call "qclaInPlace"
      [.lit n, .lit lg, .lit 0, .lit n, .lit 1, .lit (2*n), .lit (4*n)] MapExpr.idM)
  emit "qclaCtrlInPlace" (fun n lg =>
    Circ.call "qclaCtrlInPlace"
      [.lit n, .lit lg, .lit 0, .lit 1, .lit (n+1), .lit 1, .lit (2*n+1), .lit (3*n+2),
       .lit (4*n+2), .lit (5*n+2)] MapExpr.idM)
