/-
  FormalRV.QParamPPM.Ast
  ──────────────────────
  **QParamPPM — THE PARAMETRIC PPM PROGRAM LANGUAGE.  One layer below QParam.**

  Sibling of `FormalRV/QParam/` exactly as `QParamSpecPPM/` is of `QParamSpec/`.

  ## What "one layer below QParam" means, precisely

  QParam's AST is `Circ`: gates over wires.  QParamPPM's AST is **`PPMSymN`**
  (`Descent/CoherentPPM.lean:152`), whose docstring says it best — *"The `Circ` skeleton — loops
  stay loops, `m` stays `m`."*  Same structure, different leaves:

  | | QParam (`Circ`) | QParamPPM (`PPMSymN`) |
  |---|---|---|
  | leaves | `X H Z CX CZ CCX Rz` | Pauli-product **measurements**, **rotations**, **frames** |
  | structure | `seq` `ite` `forRange*` `embed` | the SAME |
  | placement | `@ map` on a `call` | `@ shift(e)` (`embed`) |

  ⇒ A reader who knows a `.prog` can read a `.qppm`: only the leaf alphabet changed.  That is the
  whole point of keeping one grammar family.

  ## ★ NO NEW PROGRAM IR

  `check_one_syntax_per_layer.py` records 20 program IRs under PPM already.  QParamPPM adds **none**:
  it is a SURFACE — parser, printer, binding — over the `PPMSymN` that already exists.  A 21st
  inductive would have been the duplication the one-home rule forbids, and the owner's standing
  directive with it.

  ## ⚠ WHAT THIS LANGUAGE CANNOT SAY YET, AND WHY IT MATTERS

  `PPMSymN` has **no `call`**, so QParamPPM has no gadgets.  Every `.qppm` in the corpus is
  therefore either hand-written or the INLINED image of a `.prog`, and a program that inlines has
  lost its loop and gadget structure — the very thing a parametric layer exists to keep.
  Phase L0 of `REFACTOR_PLAN_LOWER_LAYERS.md` ("`PPMSymN` gains `call`") is what closes this, and
  it is not done.  Stated here because a language's missing constructor is invisible from its
  examples.
-/
import FormalRV.Descent.CoherentPPM

namespace FormalRV.QParamPPM

open FormalRV.Shor.Program.GateLang FormalRV.Descent.CoherentPPM

/-- The AST of a QParamPPM program IS `PPMSymN` — re-exported under this language's name so the
corpus and the spec layer never mention `Descent`. -/
abbrev Body := PPMSymN

/-- A parsed `.qppm` file.

Mirrors `QParamSpec.Parser.ProgFile` field for field where the two languages agree, so a reader
moving between the layers meets the same record. -/
structure QppmFile where
  /-- `params n, a, rec` — the symbolic parameters. -/
  params  : List String := []
  /-- `program[q: …, c: …]` — declared qubit and classical widths. -/
  qubits  : GExpr := .lit 0
  cwidth  : GExpr := .lit 0
  /-- The program itself. -/
  prog    : Body := .nop
  /-- The `spec` block's `requires` line, if present (QParamSpecPPM owns its meaning). -/
  requires? : Option String := none
  /-- The `spec` block's `resource` line, as key/value text (QParamSpecPPM parses it). -/
  resource? : Option (List (String × String)) := none

instance : Inhabited QppmFile := ⟨{}⟩

end FormalRV.QParamPPM
