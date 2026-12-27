import FormalRV.QParamPPM.Ast
import FormalRV.QParamSpec.Parser

/-!
# Statement reader for QParamPPM

This module reads the leaves of `.qppm` statements into `QParamPPMAST`, reusing QParam's machinery
from `QParamSpec.Parser` rather than restating it: the arithmetic reader `parseExpr` (one index
arithmetic for both layers) and the layout rule `indentOf`. What it adds are the leaves: Pauli
products (`splitFactors`, `parseFactor`, `parsePauli`) and the measurement, gate, rotation and frame
statements (`measStmt`, `gateStmt`, `rotStmt`, `frameStmt`). The block structure, `when`, `for`,
`@ shift` and gadget calls are read by `FormalRV/QParamPPM/File.lean`, which also reuses QParam's
predicate reader `parsePred`.

Leaf syntax, as `File.lean` dispatches to these builders:

    measure <P> -> c[e]                  a Pauli-product measurement (or -> m[e])
    frame <P>                            a Pauli-frame update
    gate X q[i]                          a reversible leaf
    gate CX q[a], q[b]
    gate CCX q[a], q[b], q[c]
    rot <P> by [-]pi/2^e                 a rotation leaf

A Pauli product juxtaposes factors that name their register, as in `Z q[0] Z q[1]` or `X anc[i]`;
the bare `Z[0]` form is refused. An `anc` site is a separate register, not a convention on `q`, and
survives a call's `@ shift` unmoved. The surface body type `Body` is `QParamPPMAST` itself, and the
`gate` and `rot` productions are what let the gate and rotation leaves that `Circ.toQParamPPMAST`
emits be written down.
-/

namespace FormalRV.QParamPPM.Parser

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.PPM.Prog

/-- Shared with the `.prog` reader — not a second arithmetic. -/
-- The namespace is `Exercise.Parser`, not `FormalRV.QParamSpec.Parser`: the file lives at
-- `FormalRV/QParamSpec/Parser.lean` but keeps the old namespace, which is this repo's stated
-- filename/namespace divergence. Referencing the path would not resolve.
abbrev parseExpr := Exercise.Parser.parseExpr
/-- Shared with the `.prog` reader. -/
abbrev indentOf := Exercise.Parser.indentOf

def clean (l : String) : String := ((l.splitOn "#").headD "").trimAscii.copy

/-- Lines as `(lineNo, indent, text)`, using the shared indentation rule. -/
def layout (src : String) : List (Nat × Nat × String) :=
  (src.splitOn "\n").zipIdx.filterMap (fun (raw, i) =>
    let c := clean raw
    if c.isEmpty then none else some (i + 1, indentOf raw, c))

/-! ## §1. Pauli products — the one genuinely new lexical form. -/

/-- Split `Z q[0] Z q[1]` into its factors, cutting before each Pauli letter.

The factor names its register.  It used to read `Z[0]`, which does not say what `0` is — a qubit?
a classical slot? an offset?  `Z q[0]` says it, in the same `q[…]` form every other site in this
project uses, and a factor that names no register is now refused rather than guessed at. -/
def splitFactors (s : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] => (if cur.isEmpty then acc else String.ofList cur.reverse :: acc).reverse
    | c :: rest =>
        if (c == 'X' || c == 'Y' || c == 'Z') && !cur.isEmpty
        then go rest [c] (String.ofList cur.reverse :: acc)
        else go rest (c :: cur) acc
  go s.trimAscii.copy.toList [] []

/-- `Z q[0]` → `(PKind.z, GExpr)`. -/
def parseFactor (s : String) : Except String PFactorS := do
  let t := s.trimAscii.copy
  let k ← if t.startsWith "X" then .ok PKind.x
          else if t.startsWith "Y" then .ok PKind.y
          else if t.startsWith "Z" then .ok PKind.z
          else .error s!"expected a Pauli factor X/Y/Z in `{s}`"
  let body := (t.drop 1).toString.trimAscii.copy
  -- The register is required.  The bare `Z[0]` spelling is refused, not accepted alongside: one
  --   concept, one spelling, and this one says which register the index lives in.
  -- `anc[..]` is a different register, not a convention on `q`.  A T-injection's joint
  --   measurement names a data qubit and a resource qubit in one product, and only an `anc` site
  --   survives a call's `@ shift` unmoved.
  if body.startsWith "q[" && body.endsWith "]" then
    let e ← parseExpr ((body.drop 2).toString.dropEnd 1).copy
    .ok ⟨e, k, .q⟩
  else if body.startsWith "anc[" && body.endsWith "]" then
    let e ← parseExpr ((body.drop 4).toString.dropEnd 1).copy
    .ok ⟨e, k, .anc⟩
  else
    .error s!"expected `{t.take 1} q[index]` or `{t.take 1} anc[index]` in `{s}` (the bare `{t.take 1}[index]` form is gone)"

/-- A Pauli product, as a list of factors. -/
def parsePauli (s : String) : Except String (List PFactorS) :=
  (splitFactors s).mapM parseFactor

/-! ## §2. Statements.

The leaves are a Pauli-product measurement (`measStmt`), a reversible gate (`gateStmt`), a rotation
(`rotStmt`) and a frame update (`frameStmt`).  The `gate` and `rot` productions exist so that the
leaves `Circ.toQParamPPMAST` emits can be printed and read back; `File.lean` parses them. -/

/-- **`measure <P> -> c[e]`** — a Pauli-product measurement.
This used to be refused.  `QParamPPMAST` had only single-wire `meas`, so the parametric layer could
not express its own ground layer's principal leaf; `QParamPPMAST.measP` was added for exactly this. -/
def measStmt (P : List PFactorS) (dst : CSite) : Except String Body :=
  if P.isEmpty then .error "`measure` needs at least one Pauli factor" else .ok (.measP P dst)

/-- **`gate X[q]` / `gate CX[a,b]` / `gate CCX[a,b,c]`** — the reversible leaf.

`Circ.toQParamPPMAST` maps `.X`/`.CX`/`.CCX` straight to `QParamPPMAST.gate`, so without this production a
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

`Circ.toQParamPPMAST` lowers `H q` to three of these (the Z-X-Z Euler decomposition at `e = 2`) and
`Rz q k` to one, so this is the production that makes a Clifford+T gadget body printable. -/
def rotStmt (neg : Bool) (exp : GExpr) (P : List PFactorS) : Except String Body :=
  if P.isEmpty then .error "`rot` needs at least one Pauli factor"
  else .ok (.rot ⟨neg, exp, P⟩)   -- no repacking: one Pauli-product type now

/-- **`frame <P>`** — a Pauli-frame update.  Classical, zero physical operations. -/
def frameStmt (P : List PFactorS) : Except String Body :=
  if P.isEmpty then .error "`frame` needs at least one Pauli factor" else .ok (.frameP P)

end FormalRV.QParamPPM.Parser
