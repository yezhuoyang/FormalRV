/-
  Exercise.Show — THE REVIEW VIEW: every program pretty-printed, PARAMETRIC first.
  The canonical Lean-parseable store is `Exercise/Programs.lean`; this file only displays it.
  `#eval` output is untrusted display, never evidence.
-/
import Exercise.Programs
import Exercise.DJ

namespace Exercise.Show

open FormalRV.Shor.Program.GateLang
open Exercise.Programs

private def banner (s : String) : IO Unit := do
  IO.println ""
  IO.println ("═══════════ " ++ s ++ " ═══════════")

#eval do
  banner "§1 DEUTSCH–JOZSA — PARAMETRIC (n, rec free; oracle a call)"
  IO.println (Circ.pretty dj)
  banner "§2 GROVER — PARAMETRIC (n, k, anc, rec free; oracle a call)"
  IO.println (Circ.pretty grover)
  banner "§3 MEASUREMENT-BASED-UNCOMPUTATION ADDER — PARAMETRIC (call to the shipped gadget)"
  IO.println (Circ.pretty measAdder)
  banner "§3 …and the gadget's OWN body, one level open (renderG through the library)"
  IO.println (Circ.prettyG FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets measAdder)
  banner "§4 LOOKUP / QROM — PARAMETRIC (call to the shipped unaryQROMCoh)"
  IO.println (Circ.pretty lookup)
  banner "§5 VANILLA SHOR — PARAMETRIC (the frozen shipped program, aliased)"
  IO.println (Circ.pretty shor)

#eval do
  banner "§2 GROVER — INSTANTIATED, n = 3, k = 1, oracle s = 7 (= |111⟩: ctrl 0 (CZ 1 2))"
  let genv : GadgetEnv :=
    [ { name := "groverOracle", params := ["n"]
      , doc := "phase flip on |11…1⟩ — the s = 2^n − 1 demo instance"
      , body := Circ.ctrl (GExpr.lit 0) (Circ.CZ (GExpr.lit 1) (GExpr.lit 2)) } ]
  let env : VarEnv := [("n", 3), ("k", 1), ("anc", 3), ("rec", 8)]
  IO.println (Circ.pretty (Circ.instantiate genv [] 64 env grover))
  banner "§2 GROVER — INSTANTIATED, n = 2, k = 1 (the ite takes the BARE-CZ branch: no chain)"
  let genv2 : GadgetEnv :=
    [ { name := "groverOracle", params := ["n"]
      , doc := "phase flip on |11⟩"
      , body := Circ.CZ (GExpr.lit 0) (GExpr.lit 1) } ]
  let env2 : VarEnv := [("n", 2), ("k", 1), ("anc", 2), ("rec", 6)]
  IO.println (Circ.pretty (Circ.instantiate genv2 [] 64 env2 grover))

end Exercise.Show
