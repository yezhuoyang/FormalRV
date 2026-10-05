/-
  scripts/emitters/EmitGidneyPrograms.lean — regenerate `PROGRAM_*_EXACT.txt`.

  This exists because the first version of those dumps was produced by a scratch file that was
  then deleted, so the notes' claim that they were "regenerable by the same method" was false.
  An audit caught it. The emitter is now a tracked script.

  It is NOT `Circ.prettyG` alone: `prettyG` renders one circuit and emits no gadget bodies and no
  header. This walks the transitive `call` closure and renders each gadget body with
  `Circ.renderG`, which is the repo's own renderer — so the CONTENT is machine-generated from the
  Lean definitions, but the FILE is this script's output, not `prettyG`'s.

  Run:  lake env lean scripts/emitters/EmitGidneyPrograms.lean
-/
import FormalRV.Shor.Program.Gidney2025Paper
import FormalRV.Shor.Program.GE2021Paper

open FormalRV.Shor.Program.GateLang

/-- Gadget names called anywhere in a circuit. -/
partial def callsOf : Circ → List String
  | .call n _           => [n]
  | .cif _ b            => callsOf b
  | .ctrl _ b           => callsOf b
  | .embed _ b          => callsOf b
  | .inv b              => callsOf b
  | .ite _ a b          => callsOf a ++ callsOf b
  | .seq a b            => callsOf a ++ callsOf b
  | .forRange _ _ _ b   => callsOf b
  | .forRangeH _ _ _ b  => callsOf b
  | .forRangeDown _ _ b => callsOf b
  | _                   => []

/-- Transitive closure of gadget calls, caller-first. -/
partial def reach (genv : GadgetEnv) (seen : List String) (n : String) : List String :=
  if seen.contains n then seen
  else match genv.find n with
    | none   => seen
    | some d => (callsOf d.body).foldl (fun s m => reach genv s m) (seen ++ [n])

def reachAll (genv : GadgetEnv) (c : Circ) : List String :=
  (callsOf c).foldl (fun s m => reach genv s m) []

def renderGadget (genv : GadgetEnv) (n : String) : String :=
  match genv.find n with
  | none   => "  (gadget " ++ n ++ " NOT FOUND)"
  | some d =>
      "gadget " ++ d.name ++ "(" ++ String.intercalate ", " d.params ++ ")"
        ++ (if d.doc == "" then "" else "\n  -- " ++ d.doc) ++ "\n"
        ++ String.intercalate "\n" (Circ.renderG genv "  " d.body)

def dumpFor (title : String) (genv : GadgetEnv) (c : Circ) : String :=
  let names := reachAll genv c
  "════════════ " ++ title ++ " ════════════\n"
    ++ "(regenerate with: lake env lean scripts/emitters/EmitGidneyPrograms.lean — do not hand-edit)\n"
    ++ "Top level rendered by `Circ.prettyG`; gadget bodies by `Circ.renderG`; the closure walk\n"
    ++ "and this header are the script's.\n\n"
    ++ "TOP LEVEL\n=========\n" ++ Circ.prettyG genv c
    ++ "\n\nGADGETS REACHED (" ++ toString names.length ++ ", caller-first)\n"
    ++ "================================================\n"
    ++ String.intercalate ", " names ++ "\n\n"
    ++ String.intercalate "\n\n" (names.map (renderGadget genv))

def main : IO Unit := do
  IO.FS.writeFile "FormalRV/Shor/Program/PROGRAM_GIDNEY2025_EXACT.txt"
    (dumpFor "GIDNEY 2025 (arXiv:2505.15917) — gidney2025FullShor"
      FormalRV.Shor.Program.Gidney2025Paper.env
      FormalRV.Shor.Program.Gidney2025Paper.gidney2025FullShor)
  IO.FS.writeFile "FormalRV/Shor/Program/PROGRAM_GE2021_EXACT.txt"
    (dumpFor "GE2021 (arXiv:1905.09749) — ge2021FullShor"
      FormalRV.Shor.Program.GE2021Paper.env
      FormalRV.Shor.Program.GE2021Paper.ge2021FullShor)
  IO.println "regenerated"

#eval main
