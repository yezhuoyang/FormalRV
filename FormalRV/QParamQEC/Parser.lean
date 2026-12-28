import FormalRV.QParamQEC.Statements
import FormalRV.QEC.Codes.LiftedProduct.LPSurgeryCostModel
import FormalRV.QEC.CodeDimension
import FormalRV.QParamSpec.Core.SourceLoad
-- The second registry tier (`codeOfName`'s LP arms, and the `[[n,k,·]]` numbers for them).
--   Its own header states what it trusts.  It pulls in ~16 MB of `BasisImport` oleans, which is
--   why it is a module and not four more lines here: the dependency should be greppable.
import FormalRV.QParamQEC.CodeRegistry

/-!
# Reader for `.qec` declarations and statements

This module reads `.qec` text into a `QecDecl` and its statements: the `codes:` lines (`parseCode`,
`parseFamily`), addresses `family[block][logical]` with the logical index always written
(`parseAddr`), Pauli factors (`parseFactors`), classical ranges (`parseCRange`) and round counts. A
code is named by its construction, so `codeOfName`, the single closed registry of constructions,
takes the constructor name (such as `rotatedSurface`) and nothing else, and path loading reuses
`QParamSpec.Core.SourceLoad`. The `program[...]` section is read in `ParserProgram.lean`.

A family and distance would not determine the code: the rotated surface code at distance 3 has
`n = 9` and the hypergraph-product surface code `surfaceHGP 3` has `n = 13`, so a `surface(3)` would
not fix the physical qubit count. The logical index of an address is written even at `k = 1`,
because it can select a different cost inside one block
(`lp39_surgery_cost_is_logical_index_dependent`).

Editing a `.qec` file changes nothing Lake tracks, so a build after such an edit replays; change the
`.lean` file that reads it before trusting a result.
-/

namespace FormalRV.QParamQEC.Parser

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC QecDecl
open FormalRV.PPM.Prog

/-! ## §1. Lexical helpers. -/

/-- Strip a `#` comment and surrounding whitespace. -/
def clean (l : String) : String :=
  ((l.splitOn "#").headD "").trimAscii.copy

/-- Non-blank, comment-free lines, paired with their 1-based source line number. -/
def logicalLines (src : String) : List (Nat × String) :=
  (src.splitOn "\n").zipIdx.filterMap (fun (l, i) =>
    let c := clean l
    if c.isEmpty then none else some (i + 1, c))

/-- Drop the outermost `[` … `]` if present. -/
def unbracket (s : String) : String :=
  if s.startsWith "[" && s.endsWith "]" then ((s.drop 1).toString.dropEnd 1).copy else s

/-! ## §2. Codes — `name : count x construction(arg)`.

The registry is closed.  An unknown construction is a parse error, never a default code: a
silently-substituted code would make every resource number wrong while the file still parsed. -/

/-- Build the code named by a construction and a distance. -/
def codeOfName (nm : String) (d : Nat) : Option CSSCode :=
  if nm == "rotatedSurface" then some (Codes.Surface.rotatedSurface d)
  -- `Surface` is the type name the typed-register grammar uses (`codes: Surface [[9,1,3]]`,
  --   `gadget probe(abase, Surface[9] Q)`).  Same construction, spelled the way a register
  --   declaration reads.  An alias, not a second code: `codeOfName` stays the single registry, so
  --   a file cannot name a construction this function does not build.
  else if nm == "Surface" then some (Codes.Surface.rotatedSurface d)
  else if nm == "steane" || nm == "Steane" then some steaneCSS
  else if nm == "lp39" || nm == "LP39" then some Codes.LP.CostModel.lp39
  -- The four Cain–Xu lifted-product codes, **delegated** to `CodeRegistry` (plus `LPTiny`, the
  --   pin fixture).  Delegated, not copied: `codeOfName` must stay the single closed registry its
  --   header promises, and a second table here would be the one that drifts.  `CodeRegistry` is
  --   also where the logical basis for these names lives, and `#guard`s there tie the two together
  --   — a name buildable here but with no basis there is a real state (`bb18` would be one), and
  --   `resolveRegs` still refuses it for a register.  The two tiers are deliberately separate.
  else (CodeRegistry.code? nm)

/-- The `(n, k)` a registry-supplied code is checked against, when there is one.

**This exists to keep `derivedK` off the parse path.**  Measured: `rank lp20.hx` alone is 222 s,
so `derivedK lp20` is ~7.5 min — paid by every parse of every file naming the code, on every build.
For a registry code the declared `k` is checked against the length of its logical basis instead, and
`n` against the registry's `n` rather than by forcing the ~15 s matrix construction.  Weaker, and
said so in `CodeRegistry.nk?`'s docstring. -/
def registryNK (nm : String) : Option (Nat × Nat) := CodeRegistry.nk? nm

/-- **`NAME[[n,k,d]]` — the standard code-parameter notation, and it is checked.**

The declared `n` and `k` are verified against the constructed code: `n` against `CSSCode.n`, `k`
against `CodeDimension.derivedK` (`n − rank hx − rank hz`).  A file that misstates either is
refused, so `[[n,k,d]]` is a claim the parser holds you to rather than a comment.

**`d` is not checked.**  Computing a code distance is a minimum-weight search, far beyond what a
parser may do; for `rotatedSurface` it is the constructor argument so it is true by construction,
but for `steane` and `lp39` it is taken on trust.  Write `?` where the distance is not established
— `lp39` is `[[39,7,?]]` in this tree, whose own header writes `[[39, 7, ·]]`.

**And for a `CodeRegistry` code, `k` is the registry's, not `derivedK`'s.**  Same kind of
admission, in the same place: `derivedK lp20` is ~7.5 min (measured) and cannot sit on a parse path,
so `[[4350,1224,?]]`'s `1224` is checked against the length of the code's logical basis and its `n`
against the registry's `n`.  `Instances.lean` records these codes' distances as upper bounds
(`[[2610, 744, ≤16]]`), so **write `?` for their `d`** — a written `20` would state something
nothing in this tree establishes, and `d` is ignored. -/
def parseCode (s : String) : Except String (CSSCode × Nat) :=
  match s.trimAscii.copy.splitOn "[[" with
  | [nm, rest] =>
      let inner := (rest.trimAscii.copy.dropEnd 2).copy
      match inner.splitOn "," with
      | [nS, kS, dS] =>
          match nS.trimAscii.copy.toNat?, kS.trimAscii.copy.toNat? with
          | some n, some k =>
              -- `?` ⇒ 0, unused except by rotatedSurface
              let d := (dS.trimAscii.copy.toNat?).getD 0
              match codeOfName nm.trimAscii.copy d with
              | none => .error s!"unknown code construction `{nm.trimAscii.copy}` — the registry is closed"
              | some c =>
                  -- One `match`, two arms, and the same two claims in both: `n` and `k` are
                  --   checked either against the constructed matrices or against the registry's
                  --   recorded numbers.  The registry arm is never a skip.
                  match registryNK nm.trimAscii.copy with
                  | some (rn, rk) =>
                      if rn != n then
                        .error s!"declared [[{n},…]] but `{nm.trimAscii.copy}` has n = {rn}"
                      else if rk != k then
                        .error s!"declared [[…,{k},…]] but `{nm.trimAscii.copy}` has k = {rk}"
                      else .ok (c, k)
                  | none =>
                    if c.n != n then
                      .error s!"declared [[{n},…]] but `{nm.trimAscii.copy}` has n = {c.n}"
                    else if FormalRV.QEC.derivedK c != k then
                      .error s!"declared [[…,{k},…]] but `{nm.trimAscii.copy}` has k = {FormalRV.QEC.derivedK c}"
                    else .ok (c, k)
          | _, _ => .error s!"expected [[n,k,d]] with numeric n and k in `{s}`"
      | _ => .error s!"expected [[n,k,d]] in `{s}`"
  | _ => .error s!"expected standard notation `name[[n,k,d]]` in `{s}`"

/-- Parse one `codes:` line, e.g. `P : 2 x rotatedSurface[[9,1,3]]`. -/
def parseFamily (l : String) : Except String BlockFamily :=
  match l.splitOn ":" with
  | [nm, rhs] =>
      match rhs.trimAscii.copy.splitOn "x" with
      | [cnt, code] =>
          match cnt.trimAscii.copy.toNat? with
          | none => .error s!"bad count in `{l}`"
          | some c => (parseCode code.trimAscii.copy).map
            (fun (cd, k) => ⟨nm.trimAscii.copy, c, cd, k⟩)
      | _ => .error s!"expected `count x construction` in `{l}`"
  | _ => .error s!"expected `name : count x construction` in `{l}`"

/-! ## §3. Addresses and factors. -/

/-- `P[0][1]` → `⟨"P", 0, 1⟩`. -/
def parseAddr (s : String) : Option Addr :=
  match s.trimAscii.copy.splitOn "[" with
  | [fam, b, l] =>
      match (b.dropEnd 1).copy.toNat?, (l.dropEnd 1).copy.toNat? with
      | some bi, some li => some ⟨fam.trimAscii.copy, bi, li⟩
      | _, _ => none
  | _ => none

/-- `Z[P[0][1]]` → `(PKind.z, ⟨"P",0,1⟩)`. -/
def parseFactor (s : String) : Option (PKind × Addr) :=
  let t := s.trimAscii.copy
  if t.isEmpty then none else
  let axis := if t.startsWith "X" then some PKind.x
              else if t.startsWith "Z" then some PKind.z
              else if t.startsWith "Y" then some PKind.y else none
  axis.bind (fun a => (parseAddr (unbracket (t.drop 1).toString)).map (fun ad => (a, ad)))

/-- Split a factor list `Z[..] Z[..]` on spaces, tolerating repeats. -/
def parseFactors (s : String) : Option (List (PKind × Addr)) :=
  ((s.trimAscii.copy.splitOn " ").filter (fun x => !x.trimAscii.copy.isEmpty)).mapM parseFactor

/-- Every factor of a merge shares one axis — the surface has no mixed-axis merge, and admitting
one silently would misprice it.  Returns the common axis. -/
def commonAxis : List (PKind × Addr) → Option (PKind × List Addr)
  | [] => none
  | (a, x) :: rest =>
      if rest.all (fun p => p.1 == a) then some (a, x :: rest.map Prod.snd) else none

/-! ## §4. Statements. -/

/-- **The two classical registers.**

This is a register split, not a rename, and that is why the tag exists.  The shipped corpus
writes `c[…]` for both a seam's syndrome (decoder input) and a logical measurement's outcome (the
algorithm's answer) — one index space carrying two things.  The owner's naming mandate separates
them: *"The classical bits that store syndrome must be named `syndrome[i]` … the classical bits
storing other measurements use a different register, by default `c[i]`."*  A parser that accepted
the new spelling without recording which register it saw would have thrown the distinction away at
the door.

The default is `.c`, so every `⟨lo, hi⟩` already in the tree still elaborates and every legacy
  file still parses to exactly what it parsed to before. -/
inductive CReg where
  /-- `c[…]` — measurement outcomes, the algorithm's own answers. -/
  | c
  /-- `syndrome[…]` — decoder input. -/
  | syndrome
  deriving DecidableEq, Repr, Inhabited

def CReg.spelling : CReg → String
  | .c => "c"
  | .syndrome => "syndrome"

/-- A classical range `c[lo,hi)` or `syndrome[lo,hi)`. -/
structure CRange where
  lo : Nat
  hi : Nat
  /-- Which register.  Defaults to `.c` so legacy anonymous constructors are unaffected. -/
  reg : CReg := .c
  deriving DecidableEq, Repr

/-- `c[0,24)` → `⟨0,24,.c⟩`;  `syndrome[0,48)` → `⟨0,48,.syndrome⟩`.

A grep for `c[` cannot tell you whether a reader accepts `syndrome[` — this one did not, and
  nothing in the tree did: the emitted `.qec` was refused at its first `extract … -> syndrome[…)`
  with `expected extract addr rounds=n -> c[lo,hi)`. -/
def parseCRange (s : String) : Option CRange :=
  let t := s.trimAscii.copy
  let tagged : Option (CReg × String) :=
    if t.startsWith "syndrome[" then some (.syndrome, (t.drop 9).toString)
    else if t.startsWith "c[" then some (.c, (t.drop 2).toString)
    else none
  match tagged with
  | none => none
  | some (rg, body) =>
    if !t.endsWith ")" then none else
    match (body.dropEnd 1).copy.splitOn "," with
    | [a, b] => match a.trimAscii.copy.toNat?, b.trimAscii.copy.toNat? with
                | some lo, some hi => if lo < hi then some ⟨lo, hi, rg⟩ else none
                | _, _ => none
    | _ => none

/-- `rounds=3` → `3`. -/
def parseRounds (s : String) : Option Nat :=
  if s.trimAscii.copy.startsWith "rounds=" then (s.trimAscii.copy.drop 7).toString.toNat? else none

/-! ## §5. The program section lives in `ParserProgram.lean`.

`parseProgram` there is the one file parser for this grammar. -/

end FormalRV.QParamQEC.Parser
