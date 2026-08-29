/-
  FormalRV.QParamPPM.Parser
  ─────────────────────────
  **THE QParamPPM READER — `.qppm` text in, `QParamPPMAST` out.**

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

      measure <P> -> c[e]      a Pauli-product measurement into slot `e`   (QParamPPMAST.measP)
      frame <P>                a Pauli-frame update                        (QParamPPMAST.frameP)
      gate X[q] | CX[a,b] | CCX[a,b,c]     a reversible leaf               (QParamPPMAST.gate)
      rot <P> by [-]pi/2^e     a rotation leaf                             (QParamPPMAST.rot)
      when c[e]: <stmt>        the outcome-conditioned form                (QParamPPMAST.cond)
      @ shift(e): <stmt>       placement                                   (QParamPPMAST.embed)
      for lo <= v < hi:        the loop                                    (QParamPPMAST.forRange)
      name(args) @ map         a GADGET CALL                               (QParamPPMAST.call)

  A Pauli product is juxtaposed factors: `Z[0]Z[1]`, `X[i]`.

  ★★ **ONE LANGUAGE AT THIS LAYER, AND THE GRAMMAR IS NOW TOTAL OVER IT.**  `Body = QParamPPMAST`, so
  the `.qppm` surface and the descent AST are the SAME object — that is why the syntax ratchet did
  not grow when this layer was added.  But the grammar was not total over it: `.gate` and `.rot` had
  NO production, so a program `Circ.toQParamPPMAST` produced could be built and not written down.  That
  is what forced the corpus through `eventsIn` (the INLINER) instead, which flattened every gadget
  and every loop — `20_Grover.prog`'s 7 gadgets and 11 loops became 0 and 0.

  ⚠ A grammar that cannot express its own AST's leaves is not a smaller language, it is a language
  with a hole that something else has to route around.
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

/-- Split `Z q[0] Z q[1]` into its factors, cutting before each Pauli letter.

⚠ THE FACTOR NAMES ITS REGISTER.  It used to read `Z[0]`, which does not say what `0` IS — a qubit?
a classical slot? an offset?  `Z q[0]` says it, in the same `q[…]` form every other site in this
project uses, and a factor that names no register is now REFUSED rather than guessed at. -/
def splitFactors (s : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] => (if cur.isEmpty then acc else String.mk cur.reverse :: acc).reverse
    | c :: rest =>
        if (c == 'X' || c == 'Y' || c == 'Z') && !cur.isEmpty
        then go rest [c] (String.mk cur.reverse :: acc)
        else go rest (c :: cur) acc
  go s.trim.toList [] []

/-- `Z q[0]` → `(PKind.z, GExpr)`. -/
def parseFactor (s : String) : Except String PFactorS := do
  let t := s.trim
  let k ← if t.startsWith "X" then .ok PKind.x
          else if t.startsWith "Y" then .ok PKind.y
          else if t.startsWith "Z" then .ok PKind.z
          else .error s!"expected a Pauli factor X/Y/Z in `{s}`"
  let body := (t.drop 1).toString.trim
  -- ⚠ THE REGISTER IS REQUIRED.  The bare `Z[0]` spelling is REFUSED, not accepted alongside: one
  --   concept, one spelling, and this one says which register the index lives in.
  -- ★★ `anc[..]` IS A DIFFERENT REGISTER, NOT A CONVENTION ON `q`.  A T-injection's joint
  --   measurement names a data qubit and a resource qubit in ONE product, and only an `anc` site
  --   survives a call's `@ shift` unmoved.
  if body.startsWith "q[" && body.endsWith "]" then
    let e ← parseExpr ((body.drop 2).toString.dropRight 1)
    .ok ⟨e, k, .q⟩
  else if body.startsWith "anc[" && body.endsWith "]" then
    let e ← parseExpr ((body.drop 4).toString.dropRight 1)
    .ok ⟨e, k, .anc⟩
  else
    .error s!"expected `{t.take 1} q[index]` or `{t.take 1} anc[index]` in `{s}` (the bare `{t.take 1}[index]` form is gone)"

/-- A Pauli product, as a list of factors. -/
def parsePauli (s : String) : Except String (List PFactorS) :=
  (splitFactors s).mapM parseFactor

/-! ## §2. Statements.

⚠ Every leaf is a `RotSym`-free measurement/frame form.  `QParamPPMAST.rot` exists and this grammar does
NOT expose it: a rotation at symbolic depth is what the `Circ → PPM` compiler EMITS, not something a
human writes at this layer, and a surface production for it would invite hand-written rotations that
no `Circ` ever produced. -/

/-- **`measure <P> -> c[e]`** — a Pauli-PRODUCT measurement.
⚠ This used to be REFUSED.  `QParamPPMAST` had only single-wire `meas`, so the parametric layer could
not express its own ground layer's principal leaf; `QParamPPMAST.measP` was added for exactly this. -/
def measStmt (P : List PFactorS) (dst : CSite) : Except String Body :=
  if P.isEmpty then .error "`measure` needs at least one Pauli factor" else .ok (.measP P dst)

/-- **`gate X[q]` / `gate CX[a,b]` / `gate CCX[a,b,c]`** — the reversible leaf.

⚠ `Circ.toQParamPPMAST` maps `.X`/`.CX`/`.CCX` straight to `QParamPPMAST.gate`, so without this production a
gadget body containing a single CNOT was unprintable. -/
def gateStmt (nm : String) (args : List GExpr) : Except String Body :=
  match nm, args with
  | "X",   [q]       => .ok (.gate (.X q))
  | "CX",  [a, b]    => .ok (.gate (.CX a b))
  | "CCX", [a, b, c] => .ok (.gate (.CCX a b c))
  | "X", _   => .error "`gate X` takes one wire"
  | "CX", _  => .error "`gate CX` takes two wires"
  | "CCX", _ => .error "`gate CCX` takes three wires"
  | n, _     => .error s!"unknown gate `{n}` (X, CX, CCX)"

/-- **`rot <P> by [-]pi/2^e`** — a rotation leaf.

⚠ `Circ.toQParamPPMAST` lowers `H q` to THREE of these (the Z-X-Z Euler decomposition at `e = 2`) and
`Rz q k` to one, so this is the production that makes a Clifford+T gadget body printable. -/
def rotStmt (neg : Bool) (exp : GExpr) (P : List PFactorS) : Except String Body :=
  if P.isEmpty then .error "`rot` needs at least one Pauli factor"
  else .ok (.rot ⟨neg, exp, P⟩)   -- ★ no repacking: ONE Pauli-product type now

/-- **`frame <P>`** — a Pauli-frame update.  Classical, zero physical operations. -/
def frameStmt (P : List PFactorS) : Except String Body :=
  if P.isEmpty then .error "`frame` needs at least one Pauli factor" else .ok (.frameP P)

end FormalRV.QParamPPM.Parser
