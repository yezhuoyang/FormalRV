/-
  FormalRV.QParamQEC.File
  ───────────────────────
  **THE PARAMETRIC `.qec` READER — text in, a `QECProg` out.  Loops stay loops.**

  `ParserProgram.parseProgram` reads a `.qec` into `List QECStmt`.  That single choice is what cost
  this layer everything: one layer down, `QECProg` (`QEC/Kernel/Syntax.lean:241`) has a real
  `forRange`, and `Kernel/Resource.lean` carries fifteen cost columns over it — `progCycles`,
  `progMerges`, `progMagic`, `progPeakTiles`, `progChecks`, … — each with an EXACT `sumOver`/
  `maxOver` loop arm, each proved.  A flat list cannot reach any of them, which is why
  `60_GE2021.qec` is 11,082 unrolled lines.

  This module is the reader that reaches them.

  ## ★★ ZERO NEW CONSTRUCTORS

  `QECProg` gains nothing.  `if` and a gadget `call` are DERIVED, not added:

  * **`if g:`** is `forRange` over a 0/1 bound.  `IdxExpr.sub` is `Nat` monus
    (`Parametric/Syntax.lean:58`), so `ltI x y = 1 - (1 - (y - x))` is an Iverson bracket in the
    arithmetic the type already has, and `cost (if g: A) = g * cost A` — EXACT, not a ceiling.
  * **`g(e₁,…,e_k)`** is `k` nested ONE-TRIP `forRange`s binding the formals, under `k` more that
    SNAPSHOT the arguments in the caller's scope first.  `sumOver s 1 f = f s`, so the cost of a
    call IS the cost of its body with the formals bound.  No inliner, no fuel, no substitution
    lemma, and nothing that can silently expand to `.skip`.

  ⚠ Adding constructors instead was the first design, and it was WRONG for a reason worth keeping:
  `ShorD25.Column` (`ShorD25.lean:359`) is a structure with fields `val`, `seq_add`, `loop_exact`
  **and nothing else**, so a new `QECProg` arm leaves every `Column` instance in the tree silently
  UNCONSTRAINED on that arm.  A constructor no `Column` law mentions is a node that may cost
  anything.  The blast radius was never churn; it was vacuity.

  ## The `#`-prefixed binder is UNWRITABLE, by construction

  Desugared binders are named `#g<line>`, `#a<line>$<k>`, …  `clean` strips everything from `#` to
  end of line, so **no source line can name one** and no user index can capture it.  Same device as
  `.qppm`'s `idxVar = "#i"`.

  ## ⚠ WHAT IS CHECKED AT A PARAMETER POINT, AND WHY IT MUST BE

  Under a loop, `c:`/`anc:` totals and address ranges are `IdxExpr`.  **Normalising two `IdxExpr`s
  to compare them is UNSOUND** — `.sub` is truncated, so `IdxExpr` is not a ring and `(a-b)+b ≠ a`
  whenever `b > a`.  So those checks are done by EVALUATION at the file's declared `witness` points.
  That is a spot-check and is written down as one; `≥ 1` point is a parse condition so it can never
  be vacuous, and the file names the points it is honest at.
-/
import FormalRV.QParamQEC.ParserProgram
import FormalRV.QEC.Parametric.IdxRead

namespace FormalRV.QParamQEC.File

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC QecDecl
open FormalRV.PPM.Prog FormalRV.QParamQEC.Parser

/-! ## §1. A symbolic address — `family[E][E]`.

`Addr` (`Layout.lean:77`) has `Nat` block and logical indices, so it cannot name `P[i][0]` inside a
loop.  `AddrE` is its symbolic image; `evalAddrE` grounds it at a parameter point, which is where
`addrOK` is checked. -/

/-- `family[E][E]` — a logical qubit, addressed symbolically. -/
structure AddrE where
  family  : String
  block   : IdxExpr
  logical : IdxExpr
  deriving Repr

/-- Ground a symbolic address at a parameter point. -/
def AddrE.at (env : String → Nat) (a : AddrE) : Addr :=
  ⟨a.family, a.block.eval env, a.logical.eval env⟩

/-- `P[i][0]` → `⟨"P", .var "i", .lit 0⟩`.  ⚠ The logical index is ALWAYS written, even at `k = 1`:
`lp39_surgery_cost_is_logical_index_dependent` proves it selects a different cost inside one block. -/
def parseAddrE (s : String) : Option AddrE :=
  match s.trim.splitOn "[" with
  | [fam, b, l] => do
      let be ← parseIdx (b.dropRight 1)
      let le ← parseIdx (l.dropRight 1)
      return ⟨fam.trim, be, le⟩
  | _ => none

/-- `Z[P[i][0]]` → `(PKind.z, ⟨"P", .var "i", .lit 0⟩)`. -/
def parseFactorE (s : String) : Option (PKind × AddrE) :=
  let t := s.trim
  if t.isEmpty then none else
  let axis := if t.startsWith "X" then some PKind.x
              else if t.startsWith "Z" then some PKind.z
              else if t.startsWith "Y" then some PKind.y else none
  axis.bind (fun a => (parseAddrE (unbracket (t.drop 1).toString)).map (fun ad => (a, ad)))

def parseFactorsE (s : String) : Option (List (PKind × AddrE)) :=
  ((s.trim.splitOn " ").filter (fun x => !x.trim.isEmpty)).mapM parseFactorE

/-- Every factor of a merge shares one axis — the surface has no mixed-axis merge, and admitting one
silently would misprice it. -/
def commonAxisE : List (PKind × AddrE) → Option (PKind × List AddrE)
  | [] => none
  | (a, x) :: rest =>
      if rest.all (fun p => p.1 == a) then some (a, x :: rest.map Prod.snd) else none

/-! ## §2. A half-open symbolic range `tag[E,E)`. -/

/-- `c[0, 24*n)` / `anc[5*i, 5*i+5)` — a half-open range with symbolic bounds. -/
structure RangeE where
  lo : IdxExpr
  hi : IdxExpr
  deriving Repr

/-- Parse `tag[lo,hi)`.  ⚠ `IdxExpr` contains no comma, so splitting on `,` is exact. -/
def parseRangeE (tag : String) (s : String) : Option RangeE :=
  let t := s.trim
  if !(t.startsWith (tag ++ "[") && t.endsWith ")") then none else
  match ((t.drop (tag.length + 1)).dropRight 1).toString.splitOn "," with
  | [a, b] => do
      let lo ← parseIdx a
      let hi ← parseIdx b
      return ⟨lo, hi⟩
  | _ => none

/-- Width of a range at a parameter point. -/
def RangeE.widthAt (env : String → Nat) (r : RangeE) : Nat := r.hi.eval env - r.lo.eval env

/-! ## §3. ★ THE DERIVED CONTROL FLOW — Iverson brackets over `IdxExpr`.

Only `lit`, `add` and `sub` are used, and `sub` is `Nat` monus.  Truth tables:
`ltI x y = 1 - (1 - (y - x))` is `1` exactly when `x < y`, `0` otherwise. -/

/-- `x < y`, as `1` or `0`. -/
def ltI (x y : IdxExpr) : IdxExpr := .sub (.lit 1) (.sub (.lit 1) (.sub y x))
/-- `x ≤ y`. -/
def leI (x y : IdxExpr) : IdxExpr := ltI x (.add y (.lit 1))
/-- `x = y`. -/
def eqI (x y : IdxExpr) : IdxExpr := .sub (.lit 1) (.add (.sub x y) (.sub y x))
/-- Logical negation of a 0/1 guard. -/
def notI (g : IdxExpr) : IdxExpr := .sub (.lit 1) g

/-- **`if g: A`** — a loop whose trip count is the guard.  Runs the body once when `g = 1`, never
when `g = 0`, so `cost (if g: A) = g * cost A` exactly. -/
def iteProg (ln : Nat) (g : IdxExpr) (thn els : QECProg) : QECProg :=
  let t := QECProg.forRange s!"#g{ln}" (.lit 0) g thn
  match els with
  | .skip => t
  | e => .seq t (QECProg.forRange s!"#e{ln}" (.lit 0) (notI g) e)

/-- **A CALL** — `k` one-trip loops binding the formals, under `k` more that SNAPSHOT the arguments
in the caller's scope first.

★ The snapshot half is not decoration.  Without it a caller whose loop variable shares a name with
an earlier formal silently reads the wrong value — no parse error, and a plausible number.  Because
`#`-names are unwritable, no argument can mention a snapshot binder and no formal's value can depend
on an earlier formal's, so capture is STRUCTURALLY impossible. -/
def callProg (ln : Nat) (formals : List String) (args : List IdxExpr) (body : QECProg) : QECProg :=
  let n := formals.length
  let snap (k : Nat) : String := s!"#a{ln}${k}"
  -- inner: bind each formal from its snapshot, one trip each
  let bindAll : QECProg :=
    (List.range n).foldr
      (fun k acc =>
        let s : IdxExpr := .var (snap k)
        QECProg.forRange (formals.getD k "_") s (.add s (.lit 1)) acc)
      body
  -- outer: snapshot each argument in the CALLER's scope, one trip each
  (List.range n).foldr
    (fun k acc =>
      let a := args.getD k (.lit 0)
      QECProg.forRange (snap k) a (.add a (.lit 1)) acc)
    bindAll

/-! ## §4. The file. -/

/-- A gadget: a name, its formals, and its body. -/
structure Gadget where
  name    : String
  formals : List String
  body    : QECProg

/-- A parsed `.qec` file.  Mirrors `QParamPPM.QppmFile` field for field where the two languages
agree, so a reader moving between the layers meets the same record. -/
structure QecFile where
  params : List String := []
  /-- ★ The parameter points the arithmetic checks are RUN at.  `≥ 1` is a parse condition. -/
  points : List (List (String × Nat)) := []
  decl   : QecDecl := ⟨[]⟩
  qubits : IdxExpr := .lit 0
  cbits  : IdxExpr := .lit 0
  anc    : IdxExpr := .lit 0
  prog   : QECProg := .skip
  /-- The `resource { … }` line, as key/value pairs.  ⚠ CARRIED, not interpreted — `QParamSpecQEC`
  owns its meaning, the same two-reader split the `.prog` rail uses. -/
  claims : List (String × Nat) := []

instance : Inhabited QecFile := ⟨{}⟩

/-- Environment at one declared point. -/
def envOf (pt : List (String × Nat)) : String → Nat :=
  fun v => ((pt.find? (fun p => p.1 == v)).map Prod.snd).getD 0

/-! ## §5. Lexical layer — indentation blocks, shared with the `.qppm` reader's discipline. -/

/-- `(lineNo, indent, cleaned)` for every non-blank line.  ⚠ Indent is the RAW leading-space count,
not `spaces / 2`: the halving truncates, so an odd indent could not come back. -/
abbrev Lines := List (Nat × Nat × String)

def layout (src : String) : Lines :=
  (src.splitOn "\n").zipIdx.filterMap (fun (l, i) =>
    let c := clean l
    if c.isEmpty then none else
      some (i + 1, ((l.takeWhile (fun ch => ch == ' ')).toString).length, c))

/-- Right-nested sequencing, with `skip` absorbed so an empty block cannot become a node. -/
def seqAll : List QECProg → QECProg
  | []      => .skip
  | [b]     => b
  | b :: bs => .seq b (seqAll bs)

end FormalRV.QParamQEC.File
