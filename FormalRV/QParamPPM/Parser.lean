/-
  FormalRV.QParamPPM.Parser
  ─────────────────────────
  **THE QParamPPM READER — `.qppm` text in, `PPMSymN` out.**

  ## ★★ WHAT IS REUSED, AND WHY THAT IS THE POINT

  QParam and QParamPPM are ONE GRAMMAR WITH DIFFERENT LEAVES, so this reader shares QParam's
  machinery outright rather than restating it:

  | shared, imported from `QParamSpec.Parser` | |
  |---|---|
  | `parseExpr` | the `GExpr` arithmetic inside every index — ONE arithmetic for both layers |
  | `parsePred` | `if p:` means the same thing at both layers |
  | `indentOf` | the block-structure layout rule |
  | `Core.SourceLoad` | path → text, the same one-home loader the `.prog` rail uses |

  ⚠ Those four were `private` in `QParamSpec/Parser.lean` and are now not.  That is a 4-keyword
  diff to a CONTENDED file, with no signature or behaviour change — the alternative was a second
  `GExpr` reader, which is precisely the duplication the one-home rule forbids.  I had in fact
  written one before catching it.

  ## What is NOT shared: the leaves

      measure <P> -> c[e]      a Pauli-product measurement into classical slot `e`
      frame <P>                a Pauli-frame update
      when c[e]: <stmt>        the outcome-conditioned form  (PPMSymN.cond)
      @ shift(e): <stmt>       placement                      (PPMSymN.embed)
      for lo <= v < hi:        the loop                       (PPMSymN.forRange)

  A Pauli product is juxtaposed factors: `Z[0]Z[1]`, `X[i]`.

  ⚠ **NO GADGETS.**  `PPMSymN` has no `call`, so this grammar has no gadget production — a missing
  CONSTRUCTOR, not a missing keyword.  See `Ast.lean`.
-/
import FormalRV.QParamPPM.Ast
import FormalRV.QParamSpec.Parser

namespace FormalRV.QParamPPM.Parser

open FormalRV.Shor.Program.GateLang FormalRV.Descent.CoherentPPM
open FormalRV.PPM.Prog FormalRV.QParamPPM

/-- Shared with the `.prog` reader — not a second arithmetic. -/
-- ⚠ The namespace is `Exercise.Parser`, NOT `FormalRV.QParamSpec.Parser`: the file lives at
-- `FormalRV/QParamSpec/Parser.lean` but keeps the old namespace, which is this repo's stated
-- filename/namespace divergence. Referencing the PATH would not resolve.
abbrev parseExpr := Exercise.Parser.parseExpr
/-- Shared with the `.prog` reader. -/
abbrev indentOf := Exercise.Parser.indentOf

def clean (l : String) : String := ((l.splitOn "#").headD "").trim

/-- Lines as `(lineNo, indent, text)`, using the SHARED indentation rule. -/
def layout (src : String) : List (Nat × Nat × String) :=
  (src.splitOn "\n").zipIdx.filterMap (fun (raw, i) =>
    let c := clean raw
    if c.isEmpty then none else some (i + 1, indentOf raw, c))

/-! ## §1. Pauli products — the one genuinely new lexical form. -/

/-- Split `Z[0]Z[1]` into `["Z[0]", "Z[1]"]`. -/
def splitFactors (s : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] => (if cur.isEmpty then acc else String.mk cur.reverse :: acc).reverse
    | c :: rest =>
        if (c == 'X' || c == 'Y' || c == 'Z') && !cur.isEmpty
        then go rest [c] (String.mk cur.reverse :: acc)
        else go rest (c :: cur) acc
  go s.trim.toList [] []

/-- `Z[0]` → `(PKind.z, GExpr)`. -/
def parseFactor (s : String) : Except String (PKind × GExpr) := do
  let t := s.trim
  let k ← if t.startsWith "X" then .ok PKind.x
          else if t.startsWith "Y" then .ok PKind.y
          else if t.startsWith "Z" then .ok PKind.z
          else .error s!"expected a Pauli factor X/Y/Z in `{s}`"
  let body := (t.drop 1).toString.trim
  if !(body.startsWith "[" && body.endsWith "]") then
    .error s!"expected `{t.take 1}[index]` in `{s}`"
  else
    let e ← parseExpr ((body.drop 1).toString.dropRight 1)
    .ok (k, e)

/-- A Pauli product, as a list of factors. -/
def parsePauli (s : String) : Except String (List (PKind × GExpr)) :=
  (splitFactors s).mapM parseFactor

/-! ## §2. Statements.

⚠ Every leaf is a `RotSym`-free measurement/frame form.  `PPMSymN.rot` exists and this grammar does
NOT expose it: a rotation at symbolic depth is what the `Circ → PPM` compiler EMITS, not something a
human writes at this layer, and a surface production for it would invite hand-written rotations that
no `Circ` ever produced. -/

/-- **`measure <P> -> c[e]`** — a Pauli-PRODUCT measurement.
⚠ This used to be REFUSED.  `PPMSymN` had only single-wire `meas`, so the parametric layer could
not express its own ground layer's principal leaf; `PPMSymN.measP` was added for exactly this. -/
def measStmt (P : List (PKind × GExpr)) (dst : GExpr) : Except String Body :=
  if P.isEmpty then .error "`measure` needs at least one Pauli factor" else .ok (.measP P dst)

/-- **`frame <P>`** — a Pauli-frame update.  Classical, zero physical operations. -/
def frameStmt (P : List (PKind × GExpr)) : Except String Body :=
  if P.isEmpty then .error "`frame` needs at least one Pauli factor" else .ok (.frameP P)

end FormalRV.QParamPPM.Parser
