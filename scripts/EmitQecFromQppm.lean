/-
  scripts/EmitQecFromQppm
  ───────────────────────
  **THE COMPILER: `.qppm` → `.qec` TEXT.**

  ⚠ This is a COMPILER, not a printer for a hand-built Lean term.  The distinction is the owner's
  rule — *"you should directly write .qec file, and only parse it by Lean; .qec file is the first
  class citizen"* — and it is respected here: the SOURCE is `FormalRV/PPM/Examples/*.qppm`, the
  OUTPUT is `.qec` text, and no `.qec` is ever a print of a Lean program someone typed.

  ★ The emitted text is the artifact.  `qec_def` then binds it, and the obligation is that parse.

  ⚠ WHAT IS NOT PARAMETRIC HERE, AND WHY.  `BlockFamily.count : Nat` — a code-block COUNT is a
  numeral in the declaration type, so the `codes:` line is emitted at a chosen parameter point even
  though the PROGRAM stays parametric.  Making it symbolic means `count : IdxExpr`, which changes a
  structure with many consumers; recorded rather than silently papered over.

  ⚠ The naive sequential qubit map (owner's rule) is why ONE family of `k = 1` patches is emitted:
  the inverse of `flatIdx` is then the identity, so `q[i]` is `Q[i][0]` with no arithmetic — and
  `IdxExpr` has no division to express the general inverse with.
-/
import FormalRV.QParamQEC.Lower
import FormalRV.QParamQEC.Render
import FormalRV.QParamPPM.File
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamQEC FormalRV.QParamPPM FormalRV.QEC FormalRV.QEC.Kernel

/-- source path, output name, and the parameter point the `codes:` line is sized at. -/
def jobs : List (String × String × List (String × Nat)) :=
  [ ("FormalRV/PPM/Examples/10_DJ.qppm",        "10_DJ",        [("n", 4), ("a", 5), ("rec", 1)])
  , ("FormalRV/PPM/Examples/20_Grover.qppm",    "20_Grover",    [("n", 4), ("k", 2), ("s", 1), ("anc", 1), ("rec", 1)])
  , ("FormalRV/PPM/Examples/30_MeasAdder.qppm", "30_MeasAdder", [("n", 2)])
  , ("FormalRV/PPM/Examples/ex_DJ.qppm",        "ex_DJ",        [("n", 4), ("a", 5), ("rec", 1)])
  , ("FormalRV/PPM/Examples/ex_MeasAdder.qppm", "ex_MeasAdder", [("n", 2)]) ]

def main : IO Unit := do
  for (src, nm, pt) in jobs do
    let txt ← FormalRV.QParamSpec.Core.SourceLoad.loadProg src
    match Parser.parseFile txt with
    | .error e => IO.println s!"{nm}: PARSE FAILED: {e}"
    | .ok f =>
      match lowerBody f.gadgets 3 f.prog with
      | .error e => IO.println s!"{nm}: REFUSED: {e}"
      | .ok prog =>
        match ofGExpr f.qubits, ofGExpr f.cwidth with
        | .ok qE, .ok cE =>
          let env : String → Nat := fun v => ((pt.find? (fun p => p.1 == v)).map Prod.snd).getD 0
          let width := qE.eval env
          let fam : BlockFamily :=
            ⟨"Q", width, Codes.Surface.rotatedSurface 3, 1⟩
          let qf : File.QecFile :=
            { params := f.params, points := [pt], decl := ⟨[fam]⟩
            , qubits := qE, cbits := cE, anc := .lit 0, prog := prog, claims := [] }
          let out := renderFile qf
          IO.FS.writeFile s!"FormalRV/QEC/Exercises/{nm}.qec" out
          IO.println s!"{nm}: WROTE nodes={QECProg.nodes prog}, q-width={width}"
        | .error e, _ => IO.println s!"{nm}: q-width REFUSED: {e}"
        | _, .error e => IO.println s!"{nm}: c-width REFUSED: {e}"
