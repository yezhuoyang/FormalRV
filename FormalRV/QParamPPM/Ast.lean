/-
  FormalRV.QParamPPM.Ast
  ──────────────────────
  **QParamPPM — THE PARAMETRIC PPM PROGRAM LANGUAGE.  One layer below QParam.**

  Sibling of `FormalRV/QParam/` exactly as `QParamSpecPPM/` is of `QParamSpec/`.

  ## What "one layer below QParam" means, precisely

  QParam's AST is `Circ`: gates over wires.  QParamPPM's AST is **`QParamPPMAST`**
  (`Descent/CoherentPPM.lean:152`), whose docstring says it best — *"The `Circ` skeleton — loops
  stay loops, `m` stays `m`."*  Same structure, different leaves:

  | | QParam (`Circ`) | QParamPPM (`QParamPPMAST`) |
  |---|---|---|
  | leaves | `X H Z CX CZ CCX Rz` | Pauli-product **measurements**, **rotations**, **frames** |
  | structure | `seq` `ite` `forRange*` `embed` | the SAME |
  | placement | `@ map` on a `call` | `@ shift(e)` (`embed`) |

  ⇒ A reader who knows a `.prog` can read a `.qppm`: only the leaf alphabet changed.  That is the
  whole point of keeping one grammar family.

  ## ★ NO NEW PROGRAM IR

  `check_one_syntax_per_layer.py` records 20 program IRs under PPM already.  QParamPPM adds **none**:
  it is a SURFACE — parser, printer, binding — over the `QParamPPMAST` that already exists.  A 21st
  inductive would have been the duplication the one-home rule forbids, and the owner's standing
  directive with it.

  ## ⚠ WHAT THIS LANGUAGE CANNOT SAY YET, AND WHY IT MATTERS

  ★ **Phase L0 IS DONE**: `QParamPPMAST` has `call`, so QParamPPM has gadgets and a program keeps its
  loop and gadget structure all the way down.

  ⚠ Placement is bounded: `id()` and `shift(e)` are realised; any other `MapExpr` yields no events
  at elaboration and is counted by `refusals`.  A general `QParamPPMAST.place` (mirroring `Circ.place`'s
  12 arms) does not exist.
-/
import FormalRV.Descent.CoherentPPM

namespace FormalRV.QParamPPM

open FormalRV.Shor.Program.GateLang FormalRV.Descent.CoherentPPM

/-- The AST of a QParamPPM program IS `QParamPPMAST` — re-exported under this language's name so the
corpus and the spec layer never mention `Descent`. -/
abbrev Body := QParamPPMAST

/-- A parsed `.qppm` file.

Mirrors `QParamSpec.Parser.ProgFile` field for field where the two languages agree, so a reader
moving between the layers meets the same record. -/
structure QppmFile where
  /-- `params n, a, rec` — the symbolic parameters. -/
  params  : List String := []
  /-- ★★★★ **THE `amps` NAMES THE ARTIFACT DECLARES** — e.g. `amps α`.
  ⚠⚠ **WITHOUT THIS FIELD EVERY SPEC CITING AN AMPLITUDE IS VACUOUS, AND SILENTLY SO.**
  `SExpr.evalF`'s `.app` arm is `| none => 0`, so `ensures {{ Σ x . α(x) * … }}` over an artifact
  that cannot resolve `α` denotes the **ZERO VECTOR** — no error, no warning, and every TEXT gate
  still byte-green.  Measured before the table was carried: 65 of 126 transferred triples had an
  unresolved name, including all 8 of `20_Grover`'s. -/
  amps    : List String := []
  /-- ★★★★ **THE `define` TABLE, AS THE RAW LINES ON DISK** — the other half of what a spec MEANS.
  Kept as TEXT for the same reason `specs` is: folding it and re-printing would need a `Defn`
  printer agreeing with the reader exactly, a round-trip this corpus has been bitten by nine times.
  `QParamSpecPPM.SpecParse.envOf` folds them; this only carries.
  ⚠ CONTINUATIONS INCLUDED — a `define` body may wrap onto an indented next line (`20_Grover`'s
  `grvAmp` does), and taking only the `define` line would truncate the body into a DIFFERENT,
  well-formed expression. -/
  defines : List String := []
  /-- `program[q: …, c: …]` — declared qubit and classical widths. -/
  qubits  : GExpr := .lit 0
  cwidth  : GExpr := .lit 0
  /-- ★ PHASE L0: the file's `gadget` blocks.  Before `QParamPPMAST` gained `call` this field could not
  have existed -- a gadget had nowhere to be called FROM. -/
  gadgets : List PPMGadget := []
  /-- The program itself. -/
  prog    : Body := .nop
  /-- The `spec` block's `requires` line, if present (QParamSpecPPM owns its meaning). -/
  requires? : Option String := none
  /-- The `spec` block's `resource` line, as key/value text (QParamSpecPPM parses it). -/
  resource? : Option (List (String × String)) := none
  /-- ★★ **ONE SPEC PER UNIT -- the gadgets AND the program, exactly as `.prog` has.**

  `20_Grover.prog` carries EIGHT `spec` blocks, one per gadget; the `.qppm` carried one, about the
  program, and it stated resource only.  A gadget with no spec is a gadget nothing can be held to.

  ★ STORED AS THE BLOCK'S LINES, not as parsed structure -- the same split this reader already
  makes for the program's spec: *"the program reader must not know what a `resource` key MEANS --
  that is the spec language's job"*.  QParamSpecPPM interprets; this only carries. -/
  specs   : List (String × List String) := []

instance : Inhabited QppmFile := ⟨{}⟩

end FormalRV.QParamPPM
