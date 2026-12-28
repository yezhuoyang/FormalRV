import FormalRV.QParamQEC.File.Reader

/-!
# The parametric `.qec` reader: the file, `resolve` and the `resource` obligation

The top level of a file (`parseWitness`, `parseClaims`, `readTop`, `checkHeader`); `resolve`, which
keeps the cost identity of a call while the representation stays parametric (`resolveProg`); the
`resource` line as an obligation: the keys counted off the program the reader built, with the
tables grounded first (`groundProg`), compared to what the file claims at every witness point
(`checkClaims`); and the entry points `parseQecSource` and `parseQecFile`.
-/

namespace FormalRV.QParamQEC.File

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC QecDecl
open FormalRV.PPM.Prog FormalRV.QParamQEC.Parser

/-! ## §14. The file. -/

/-- `witness n=2, r=3, tSynth=[0,0,1,1]` — scalars and tables at one point. -/
def parseWitness (ln : Nat) (s : String) : Except String WPoint :=
  let fields := (splitTop ',' s).filter (fun x => !x.isEmpty)
  if fields.isEmpty then
    .error s!"line {ln}: `witness` binds nothing — an EMPTY point checks nothing, so it is refused"
  else
    fields.foldl
      (fun acc fd =>
        match acc with
        | .error e => .error e
        | .ok p =>
          match fd.splitOn "=" with
          | [nm, v] =>
            let nmT := nm.trimAscii.copy
            let vT := v.trimAscii.copy
            if vT.startsWith "[" && vT.endsWith "]" then
              let items := (((vT.drop 1).toString.dropEnd 1).copy.splitOn ",").map
                (·.trimAscii.copy)
              match (items.filter (fun x => !x.isEmpty)).mapM String.toNat? with
              | some ns => .ok { p with tables := p.tables ++ [(nmT, ns)] }
              | none => .error s!"line {ln}: table `{nmT}` must be a list of numerals"
            else
              match vT.toNat? with
              | some n => .ok { p with vars := p.vars ++ [(nmT, n)] }
              | none => .error s!"line {ln}: `{nmT}` must be bound to a numeral"
          | _ => .error s!"line {ln}: expected `name=value` in `witness`, got `{fd}`")
      (.ok {})

/-- `resource { merges: 4, extracts: n, decodes: 2*n }` — the claim, as an `IdxExpr`.

**A resource value is symbolic, and demanding a numeral refused eight of the ten parametric
examples.**  `toNat?` was the reader here, so `merges: n` — which is what a file with `params n`
must write — was rejected as "not a numeral", and the message named the resource key, so it read
like a malformed file rather than a language that could not say what the corpus says.

And it made the negative control vacuous.  `wrong_resource_control.qec` is supposed to be
refused because `extracts: 5` contradicts a loop that extracts `r` times.  It was refused — for
writing `decodes: r`.  A control refused for the wrong reason looks exactly like a control that
works, and it goes on looking that way until something else starts passing.

A malformed entry is refused rather than dropped: a key that silently vanished here would make
the cost obligation pass on a claim the file never made. -/
def parseClaims (ln : Nat) (l : String) : Except String (List (String × IdxExpr)) :=
  let t := (l.drop 8).toString.trimAscii.copy
  let inner := if t.startsWith "{" &&
    t.endsWith "}" then ((t.drop 1).toString.dropEnd 1).copy else t
  -- `splitTop`, not `splitOn ","` — a value may be `tSynth[0,1]` or `f(a, b)`, whose comma is
  --   inside brackets.  §0.
  (splitTop ',' inner).filter (fun x => !x.isEmpty) |>.foldl
    (fun acc fd =>
      match acc with
      | .error e => .error e
      | .ok kvs =>
        match fd.splitOn ":" with
        | [k, v] =>
          match parseIdx v.trimAscii.copy with
          | some e => .ok (kvs ++ [(k.trimAscii.copy, e)])
          | none => .error s!"line {ln}: `resource` value for `{k.trimAscii.copy}` is not an index expression"
        | _ => .error s!"line {ln}: expected `key: value` inside the `resource` braces")
    (.ok [])

/-- Everything the file reader accumulates. -/
structure FState where
  params  : List String := []
  arrays  : List String := []
  pts     : List WPoint := []
  fams    : List FamilyE := []
  /-- `codes:` — the file's registry of code types.  Names no register and allocates no patch. -/
  types   : List CodeType := []
  /-- The program's register declarations, kept symbolically for the printer. -/
  progRegs : List RegDecl := []
  -- `regs : List (String × List FamilyE)` — "each gadget's declared registers, for the call-site
  --   compatibility check" — was deleted here.  It was write-only: one assignment in `readTop` and
  --   not a single reader in the tree.  The check it was reserved for now exists (§0b′, the call
  --   production) and reads `GadgetR.gad.regs` and the CALLER's `ReadCtx.fams` instead, because
  --   those are what the call site has in hand.  A field whose docstring names a check it does not
  --   feed is worse than no field: it sends the next reader to the wrong place.
  gads    : List GadgetR := []
  qubits  : IdxExpr := .lit 0
  cbits   : IdxExpr := .lit 0
  anc     : IdxExpr := .lit 0
  prog    : QECProg := .skip
  claims  : List (String × IdxExpr) := []
  hasProg : Bool := false
  obs     : List Oblig := []
  cExt    : List Extent := []
  aExt    : List Extent := []
  tabs    : List (Nat × String) := []

instance : Inhabited FState := ⟨{}⟩

/-- **The section reader.**  Sections live at indentation `0`; everything deeper belongs to the
section above it and is consumed by the reader for that section — which returns its remainder. -/
def readTop : Nat → FState → Lines → Except String FState
  | 0, _, _ => .error "file reader ran out of fuel — this is a reader defect, not a file defect"
  | _ + 1, S, [] => .ok S
  | f + 1, S, (ln, i, l) :: rest =>
    if i != 0 then .error s!"line {ln}: `{l}` is indented but opens no section"
    else if l.startsWith "params" then
      let ns := (((l.drop 6).toString.splitOn ",").map (·.trimAscii.copy)).filter
        (fun x => !x.isEmpty)
      readTop f { S with params := S.params ++ ns } rest
    else if l.startsWith "arrays" then
      let ns := (((l.drop 6).toString.splitOn ",").map (·.trimAscii.copy)).filter
        (fun x => !x.isEmpty)
      readTop f { S with arrays := S.arrays ++ ns } rest
    else if l.startsWith "witness" then
      match parseWitness ln (l.drop 7).toString with
      | .error e => .error e
      | .ok p => readTop f { S with pts := S.pts ++ [p] } rest
    else if l == "codes:" then
      let body := rest.takeWhile (fun x => x.2.1 > 0)
      let after := rest.drop body.length
      if body.isEmpty then .error s!"line {ln}: `codes:` declares nothing"
      else
        -- §0b.  `codes:` lists types.  A line naming a register is refused by
        --    `parseCodeType`, because that named block is exactly what a gadget must not reach.
        -- A type line may open a `stab` block (§0c): `Surface [[9,1,3]]:` followed by indented
        --    `stab` / `logX[j]` / `logZ[j]` lines.  The block is folded into the type and checked
        --    by `stabOK` right here — a group carried and not checked is decoration.
        let minInd := (body.map (fun e => e.2.1)).foldl Nat.min 1000
        let step : Except String (List CodeType) :=
          body.foldl
            (fun acc (e : Nat × Nat × String) =>
              match acc with
              | .error x => .error x
              | .ok ts =>
                if e.2.1 > minInd then
                  -- a `stab`/`logX`/`logZ` line: attach it to the type most recently declared
                  match ts.getLast?, parseStabLine e.2.2 with
                  | none, _ => .error s!"line {e.1}: `{e.2.2}` before any code type"
                  | _, none => .error s!"line {e.1}: expected `stab P`, `logX[j] P` or `logZ[j] P`"
                  | some ty, some sl =>
                      let d : StabDecl := ty.stab.getD {}
                      let d' := match sl with
                                | .gen p => { d with stabs := d.stabs ++ [p] }
                                | .lx j p => { d with logX := d.logX ++ [(j, p)] }
                                | .lz j p => { d with logZ := d.logZ ++ [(j, p)] }
                      .ok (ts.dropLast ++ [{ ty with stab := some d' }])
                else
                  -- a type line; a trailing `:` merely opens its block
                  let raw := e.2.2.trimAscii.copy
                  let line := if raw.endsWith ":" then (raw.dropEnd 1).copy else raw
                  match parseCodeType line with
                  | .error x => .error s!"line {e.1}: {x}"
                  | .ok ty =>
                    if ts.any (fun g => g.tyName == ty.tyName) then
                      .error s!"line {e.1}: code type `{ty.tyName}` is listed twice"
                    else .ok (ts ++ [ty]))
            (.ok S.types)
        -- every declared group is held to `stabOK`; a type with no block is untouched.
        -- **Keyed on `t.stab.isSome` — on a *written* block — and that is the point (§0d).**
        --    The registry may supply a basis where the file is silent, and it is consulted in
        --    `resolveRegs`, not here.  Do not "optimise" this into `if the name is a registry code
        --    then skip`: that is the vacuity hole the whole lane was designed around — a file
        --    could then write a wrong group under `LP20` and have it ignored, which is worse than
        --    where §0c started.
        let step : Except String (List CodeType) := step.bind (fun (ts : List CodeType) =>
          match ts.findSome? (fun (t : CodeType) =>
                  match t.stab with
                  | none => none
                  | some d =>
                    -- the group itself, then its agreement with the construction where one exists
                    match stabOK t.tyName t.n t.k d with
                    | some e => some e
                    | none => t.code.bind (fun c => declMatchesCode t.tyName c d)) with
          | some e => .error s!"`codes:` — {e}"
          | none => .ok ts)
        match step with
        | .error e => .error e
        | .ok ts => readTop f { S with types := ts } after
    else if l.startsWith "gadget " && l.endsWith ":" then
      -- `dropUsesE` here is not cosmetic — without it the suffix is swallowed silently, which
      --   Is worse than a refusal.  For
      --       gadget jointZZ(a, b, rv_ancbase, rv_synbase, rv_recbase) uses c: 48, anc: 5, q: 2:
      --   the old body split on `(` and handed `parseParams` the string
      --       "a, b, rv_ancbase, rv_synbase, rv_recbase) uses c: 48, anc: 5, q: "
      --   — a closing paren in the middle, the declaration read as formals, and the final `2`
      --   chopped off by `dropRight 1`.  The file did not fail here; it failed several hundred
      --   lines later with "register `P`, which this unit does not declare", pointing at a line
      --   that was correct.
      match (dropUsesE (((l.drop 7).toString.trimAscii.copy).dropEnd 1).copy).splitOn "(" with
      | [nm0, ps] =>
        -- A gadget declares its totals in a bracket, exactly as `.prog` does:
        --   `gadget groverIterate[q: anc + n - 2](n, s, anc):`.  The bracket sits
        --   between the name and the formals, so the name is what precedes it.
        --   Without this the gadget's name became `jointZZ[q: 2, c: 48, anc: 5]`
        --     and every call to `jointZZ` then named an undeclared gadget.
        let nm := (nm0.splitOn "[").headD nm0
        -- §0b.  The signature carries index formals and register declarations.  The gadget
        --    addresses only the registers named here — `unknownReg` refuses anything else — and
        --    each register contributes a synthesised `<Name>base` formal, because the body is
        --    compiled once and the caller supplies the offset.
        match parseParams (ps.dropEnd 1).copy with
        | .error e => .error s!"line {ln}: {e}"
        | .ok (ixs, rds) =>
        match resolveRegs S.types rds with
        | .error e => .error s!"line {ln}: {e}"
        | .ok regs =>
        let formals := ixs ++ regs.map (fun r => regBaseName r.name)
        if S.gads.any (fun g => g.gad.name == nm.trimAscii.copy) then
          .error s!"line {ln}: gadget `{nm.trimAscii.copy}` is declared twice"
        else if nextInd rest == 0 then
          .error s!"line {ln}: `gadget {nm.trimAscii.copy}` has an empty body"
        else
          match readBlockAt (rest.length + 1) (nextInd rest)
                  ⟨S.types, regs, gadgetBases regs, S.gads⟩ {} rest [] with
          | .error e => .error e
          | .ok (body, st', rest') =>
            if body.isEmpty then .error
              s!"line {ln}: `gadget {nm.trimAscii.copy}` has an empty body"
            else
              readTop f { S with gads := S.gads
                            ++ [⟨⟨nm.trimAscii.copy, formals, seqAll body, rds⟩,
                                 st'.obs, st'.cExt, st'.aExt, st'.tabs⟩] } rest'
      | _ => .error s!"line {ln}: expected `gadget name(formals):`"
    else if l.startsWith "program[" then
      if S.hasProg then .error s!"line {ln}: a second `program[…]:` header" else
      match parseHeaderE l, splitProgHeader l with
      | none, _ => .error s!"line {ln}: expected `program[q: E, c: E, anc: E] (Type[N] Name, …):`"
      | _, none => .error s!"line {ln}: expected `program[q: E, c: E, anc: E] (Type[N] Name, …):`"
      | some (q, c, a), some (_, regsS) =>
        -- §0b.  The program is the root: its registers are the file's patches, laid out by
        --    prefix sum.  `codes:` supplied the types; this line supplies the blocks.
        match parseParams regsS with
        | .error e => .error s!"line {ln}: {e}"
        | .ok (stray, rds) =>
        if !stray.isEmpty then
          .error s!"line {ln}: `program` takes REGISTER declarations only, but got `{stray.headD ""}` — a program has no index parameters, it is the root"
        else
        match resolveRegs S.types rds with
        | .error e => .error s!"line {ln}: {e}"
        | .ok regs =>
        if regs.isEmpty then
          .error s!"line {ln}: `program` declares no registers — after `codes:` was reduced to a type registry, the program is what brings blocks into existence"
        else
        if nextInd rest == 0 then .error s!"line {ln}: `program` has an empty body" else
        match readBlockAt (rest.length + 1) (nextInd rest)
                ⟨S.types, regs, progBases regs, S.gads⟩ {} rest [] with
        | .error e => .error e
        | .ok (body, st', rest') =>
          if body.isEmpty then .error s!"line {ln}: `program` has an empty body" else
          readTop f { S with hasProg := true, qubits := q, cbits := c, anc := a,
                             fams := regs, progRegs := rds,
                             prog := seqAll body,
                             obs := S.obs ++ st'.obs,
                             cExt := S.cExt ++ st'.cExt,
                             aExt := S.aExt ++ st'.aExt,
                             tabs := S.tabs ++ st'.tabs
                                      ++ ([q, c, a].flatMap arrNamesOf).map (fun n => (ln, n)) }
            rest'
    else if l.startsWith "resource" then
      match parseClaims ln l with
      | .error e => .error e
      | .ok kvs => readTop f { S with claims := S.claims ++ kvs } rest
    else .error s!"line {ln}: unknown section `{l}`"

/-- **C7** — the declared `program[q:, c:, anc:]` widths against the body, at every point. -/
def checkHeader (S : FState) (pts : List WPoint) : Except String Unit :=
  match firstSome
          (fun (p : WPoint) =>
            let D := declAt S.fams p.env p.aenv
            let q := QecDecl.totalLogical D
            let qd := S.qubits.eval p.env p.aenv
            if q != qd then
              some s!"header says q: {qd} but `codes:` declares {q} logical qubits at witness `{p.pretty}`"
            else
              match extMaxAt p S.cExt, extMaxAt p S.aExt with
              | .error e, _ => some e
              | _, .error e => some e
              | .ok ch, .ok ah =>
                let cd := S.cbits.eval p.env p.aenv
                let ad := S.anc.eval p.env p.aenv
                if ch != cd then
                  some s!"header says c: {cd} but the body writes syndrome up to bit {ch} at witness `{p.pretty}`"
                else if ah != ad then
                  some s!"header says anc: {ad} but the body reaches ancilla {ah} at witness `{p.pretty}`"
                else none)
          pts with
  | some e => .error e
  | none => .ok ()

/-! ## §15. `resolve` — the cost identity, kept, while the representation stays parametric.

Calls are not inlined, so the proofs stay parametric.  `QECProg.call` carries a name and
arguments and no body, so the printed program is finite and parameter-independent.  But fifteen
cost columns walk a `QECProg` with no gadget table, and a column that cannot see a body would
charge a call zero — which is what a dropped gadget also looks like.

The two concerns are therefore separated.  `.call` is how a call is represented.  `callProg` —
`k` one-trip `forRange`s binding the formals under `k` more that snapshot the arguments — is what a
call means to a cost column, and `resolve` is the one function that goes from the first to the
second.  The cost columns take no gadget-environment parameter.

`resolve` needs no fuel.  A gadget's body is resolved against the gadgets declared before it,
so the environment is built by a fold over the declaration list and the recursion is structural.
That is the same C8 argument the reader already relies on: the table holds only gadgets already
read, so a call can never name a gadget declared later. -/

/-- A gadget table whose bodies are already resolved: name, formals, resolved body. -/
abbrev ResolvedEnv := List (String × List String × QECProg)

/-- Rewrite every `.call` to the `callProg` encoding against an already-resolved table.

**An unresolvable call is a refusal, not a `.skip`.**  At PPM the miss arm is `| none => .lit 0`
(`Descent/QParamPPM.lean:654`) — a call to a name nobody defined expands to a program that costs
nothing, which is the defect this whole node exists to stop reproducing. -/
def resolveIn (G : ResolvedEnv) : QECProg → Except String QECProg
  | .skip => .ok .skip
  | .stmt s => .ok (.stmt s)
  | .seq a b => do return .seq (← resolveIn G a) (← resolveIn G b)
  | .forRange v lo hi b => do return .forRange v lo hi (← resolveIn G b)
  | .call nm args =>
      match G.find? (fun g => g.1 == nm) with
      | none => .error s!"call to `{nm}`, which no `gadget` block in this file defines"
      | some (_, formals, body) =>
          if formals.length != args.length then
            .error s!"`{nm}` takes {formals.length} argument(s) but {args.length} were given"
          -- `callProg 0` — the line number is only used to make the `#` binder names unique
          --   within one expansion, and a resolved program is never printed back.
          else .ok (callProg 0 formals args body)

/-- Resolve the gadget table itself, in declaration order — each body against its predecessors.
A fold, so termination is the list's, not a fuel's. -/
def resolveEnv (gads : List Gadget) : Except String ResolvedEnv :=
  gads.foldl
    (fun (acc : Except String ResolvedEnv) (g : Gadget) =>
      match acc with
      | .error e => .error e
      | .ok G =>
        match resolveIn G g.body with
        | .error e => .error s!"gadget `{g.name}`: {e}"
        | .ok b => .ok (G ++ [(g.name, g.formals, b)]))
    (.ok [])

/-- **The file's program, resolved.**  The one call a cost column should be handed.

`QECProg.hasCall` on the result is `false` by construction — that is the property that makes a
number quoted off it mean anything, and it is worth asserting at the call site rather than assuming
here. -/
def resolveProg (gads : List Gadget) (p : QECProg) : Except String QECProg := do
  resolveIn (← resolveEnv gads) p

/-! ## §14b. The `resource` line is an obligation, not a label.

The seven keys are counted off the program the same reader just built, and compared to what the file
claims, at every witness point.  Both operands come from the same bytes — the claim from the
`resource` line, the count from the `program` block — so there is nothing for a human to transcribe
and nothing to fall out of step.

**An unknown key is refused, not ignored.**  A `resource { merges: 4, widgets: 9 }` whose second
key nothing counts would otherwise be a claim the file makes and no one checks — and it would read
as checked, because the line is there and the file is green.  That is the vacuity `01`–`09` already
demonstrate by carrying no `resource` block at all; there is no reason to build a second way in. -/

/-- The seven counted columns, by the name a `resource` line uses.  These are the canonical
columns from `Kernel/Resource.lean`, `Kernel/DecodeColumn.lean` and `Semantics/BatchRank.lean` — not
a second counter written here, which could only ever agree with them by luck. -/
def countedColumn (k : String) : Option ((String → Nat) → QECProg → Nat) :=
  match k with
  | "merges"   => some FormalRV.QEC.Kernel.Resource.progMerges
  -- The seam count and the product count are different numbers.  A `mergeBatch` opens one
  --   seam (`merges`) measuring several logical products (`ppms`).  That difference is the
  --   high-rate-surgery speedup, and until these two rows existed the width appeared in no
  --   checkable column at all: `Resource.stmtMerges` prices `.mergeBatch _ => 1`, so a width-1160
  --   seam and a width-1 seam were the same file as far as `resource` could tell.
  | "ppms"     => some FormalRV.QEC.Kernel.Resource.progPPMs
  -- And `ppms` alone is inflatable from the file's own text: `mergeBatch [P,P,P]` declares 3
  --   and is worth 1.  This is the honest unit, `dim⟨L⟩`.  It is opt-in — `checkClaims` iterates
  --   over the keys the file writes — so a file may claim `ppms` and omit `ppmrank`.  It is a
  --   column, not a substitute for the disjointness/independence obligations on the statement
  --   itself (§9a); what it buys is that a fabricated speedup cannot be claimed honestly.
  | "ppmrank"  => some FormalRV.QEC.Semantics.BR.progPPMRank
  | "extracts" => some FormalRV.QEC.Kernel.Decode.progExtracts
  | "decodes"  => some FormalRV.QEC.Kernel.Decode.progDecodes
  | "allocs"   => some FormalRV.QEC.Kernel.Resource.progAllocs
  | "magic"    => some FormalRV.QEC.Kernel.Resource.progMagic
  | _          => none

/-! ### Grounding the tables before counting

`Resource.progMagic` and friends take `env : String → Nat` and evaluate every `IdxExpr` with
`e.eval env` — no array environment.  `IdxExpr.eval` reads an unbound table as **0**, silently, so
a program whose trip count is `tSynth[j+1]` was counted as a loop of zero trips: `ppmrot.qec`
claims `magic: tSynth[j+1] = 1` and the columns reported **0**.

The witness point supplies the tables; grounding them into the term before counting is what a
witness point is for, and it keeps the columns' signatures untouched. -/

/-- Replace every `arr` read by its value at this point. -/
def groundArr (aenv : FormalRV.Symbolic.ArrEnv) (env : String → Nat) : IdxExpr → IdxExpr
  | .lit n => .lit n
  | .var v => .var v
  | .add a b => .add (groundArr aenv env a) (groundArr aenv env b)
  | .sub a b => .sub (groundArr aenv env a) (groundArr aenv env b)
  | .mul a b => .mul (groundArr aenv env a) (groundArr aenv env b)
  | .pow a b => .pow (groundArr aenv env a) (groundArr aenv env b)
  | .div a b => .div (groundArr aenv env a) (groundArr aenv env b)
  | .mod a b => .mod (groundArr aenv env a) (groundArr aenv env b)
  | .arr nm i => .lit ((IdxExpr.arr nm (groundArr aenv env i)).eval env aenv)
  | .tableMax nm i => .lit ((IdxExpr.tableMax nm (groundArr aenv env i)).eval env aenv)
  | .ifLt x y a b =>
      .ifLt (groundArr aenv env x) (groundArr aenv env y) (groundArr aenv env a)
        (groundArr aenv env b)
  | .recBand lo hi st => .recBand (groundArr aenv env lo) (groundArr aenv env hi)
    (groundArr aenv env st)

def groundRegion (aenv : FormalRV.Symbolic.ArrEnv) (env : String → Nat) : RegionE → RegionE
  | .rect r c w => .rect (groundArr aenv env r) (groundArr aenv env c) (groundArr aenv env w)
  | .cells cs => .cells (cs.map (fun c => (groundArr aenv env c.1, groundArr aenv env c.2)))

def groundFac (aenv : FormalRV.Symbolic.ArrEnv) (env : String → Nat) (f : LFactor) : LFactor :=
  ⟨groundArr aenv env f.patch, groundArr aenv env f.logical, f.kind⟩

def groundStmt (aenv : FormalRV.Symbolic.ArrEnv) (env : String → Nat) : QECStmt → QECStmt
  | .alloc r => .alloc (groundRegion aenv env r)
  | .free => .free
  | .request g => .request (groundRegion aenv env g)
  | .release => .release
  | .mergeOp t b => .mergeOp (t.map (groundFac aenv env)) b
  | .condMerge sel a b =>
      .condMerge (sel.map (groundArr aenv env)) (a.map (groundFac aenv env))
        (b.map (groundFac aenv env))
  | .mergeBatch ts => .mergeBatch (ts.map (fun t => t.map (groundFac aenv env)))
  | .extract r st => .extract (groundArr aenv env r) st
  | .split st => .split st
  | .decode r sr => .decode (groundArr aenv env r) sr
  | .magic k c d => .magic k (groundArr aenv env c) d
  -- A frame's target is grounded like any other, and it must be: its factors carry `patch` and
  --   `logical` indices exactly as a merge's do, so leaving them symbolic here would make a
  --   grounded program still mention a table read.
  | .frameUpd t => .frameUpd (t.map (groundFac aenv env))
  | .condFrame sel t =>
      .condFrame (sel.map (groundArr aenv env)) (t.map (groundFac aenv env))
  | .ppmRot neg ax e m a b r =>
      .ppmRot neg (ax.map (groundFac aenv env)) (groundArr aenv env e) (groundArr aenv env m)
        a b (groundArr aenv env r)

/-- The program with every table read replaced by its value at this point. -/
def groundProg (aenv : FormalRV.Symbolic.ArrEnv) (env : String → Nat) : QECProg → QECProg
  | .skip => .skip
  | .stmt s => .stmt (groundStmt aenv env s)
  | .seq a b => .seq (groundProg aenv env a) (groundProg aenv env b)
  | .forRange v lo hi b =>
      .forRange v (groundArr aenv env lo) (groundArr aenv env hi) (groundProg aenv env b)
  | .call nm args => .call nm (args.map (groundArr aenv env))

/-- Check every claimed key against its column, at every point.

**`prog` must be resolved.**  Every column charges a `.call` zero (`QECProg.hasCall` says why),
so handing this the raw program would price a file whose whole body is one gadget call at zero and
report the `resource` line as satisfied.  The caller resolves; this asserts it rather than trusting
it, because "I resolved first" is exactly the kind of discipline that holds until it doesn't. -/
def checkClaims (prog : QECProg) (claims : List (String × IdxExpr)) (pts : List WPoint) :
    Except String Unit :=
  if prog.hasCall then
    .error "internal: checkClaims was given an UNRESOLVED program — every call would cost 0"
  else
  match firstSome
          (fun (kv : String × IdxExpr) =>
            match countedColumn kv.1 with
            | none =>
                some s!"`resource` claims `{kv.1}`, which is not a counted column — the seven are \
merges, ppms, ppmrank, extracts, decodes, allocs, magic.  A key nothing counts is a claim nothing \
checks."
            | some col =>
                firstSome (fun (p : WPoint) =>
                  let want := kv.2.eval p.env p.aenv
                  -- ground the tables into the term, then count.  See the note above.
                  let got  := col p.env (groundProg p.aenv p.env prog)
                  if want == got then none
                  else some s!"`resource` claims {kv.1}: {kv.2.pretty} = {want}, but the program \
performs {got} at witness `{p.pretty}`")
                  pts)
          claims with
  | some e => .error e
  | none => .ok ()

/-- Everything the reader recovers.

`QecFile` (§4) is `Render.renderFile`'s input and is left exactly as it was, which means it has no
place for the `arrays` line, a point's tables, or a family count that is an `IdxExpr`.  Those are
not decoration — without them the checks above cannot be re-run by a later consumer — so they ride
here, and `QecFile` is the projection. -/
structure QecSource where
  file    : QecFile
  arrays  : List String := []
  points  : List WPoint := []
  fams    : List FamilyE := []
  gadgets : List Gadget := []

/-- **The parse.**

`QecSource.file.decl` grounds the family counts at the first witness point, because
`BlockFamily.count` is a `Nat` (`BlockFamily` in `FormalRV/QParamQEC/Layout.lean`).  Every check
above ran against `QecSource.fams` at every point; the `QecFile` projection is honest only at the
first.  A file with no `params` has literal counts, so there the projection is exact. -/
def parseQecSource (src : String) : Except String QecSource :=
  let ls := layout src
  match readTop (ls.length + 1) {} ls with
  | .error e => .error e
  | .ok S =>
    -- The check is on `codes:` (types), not on registers.  `fams` comes from the PROGRAM's
    --   register list, so a library — no program by definition — had none and was refused for
    --   "no `codes:` section" while having one right there.
    if S.types.isEmpty then
      .error "no `codes:` section — a .qec file must declare its code types"
    -- A file with no `program` block is a **library**, legal exactly when it defines gadgets.
    -- This is `FormalRV/QParamPPM/File.lean`'s rule, and it is the same rule because it is about
    -- the same four files: `primer`, `cuccaro`, `gidney` and `modmult` have no top-level program in
    -- either language — they exist to be called.  A `.qppm` library that could not compile to a
    -- `.qec` library would make the two languages disagree about what a file is.
    -- The emptiness check is kept, not dropped: a file with neither a program nor a gadget is
    --   still nothing at all, and that is the case this refusal was really guarding.
    else if !S.hasProg && S.gads.isEmpty then
      .error "no `program[q: E, c: E, anc: E]:` section and no `gadget` blocks — the file defines nothing"
    -- C9.  A parametric file whose checks were never evaluated anywhere states nothing at all.
    else if !S.params.isEmpty && S.pts.isEmpty then
      .error "`params` is declared but no `witness` point is — every arithmetic check would be vacuous"
    else
      -- A file with no parameters has literal arithmetic, so the empty point is the only point and
      -- it is exact there — not a spot check.
      let pts := if S.pts.isEmpty then [({} : WPoint)] else S.pts
      match firstSome
              (fun (p : WPoint) =>
                firstSome (fun (v : String) =>
                  if p.vars.any (fun b => b.1 == v) then none
                  else some s!"witness `{p.pretty}` does not bind the declared parameter `{v}` — an unbound parameter reads 0")
                  S.params) pts with
      | some e => .error e
      | none =>
        -- C10.  `IdxExpr.eval` reads an unbound table as `0`, silently; these two refusals are
        --    the only thing standing between that default and a check that passes on it.
        match firstSome
                (fun (t : Nat × String) =>
                  if S.arrays.contains t.2 then none
                  else some s!"line {t.1}: an index expression reads table `{t.2}`, which no `arrays` line declares")
                S.tabs with
        | some e => .error e
        | none =>
          match firstSome
                  (fun (p : WPoint) =>
                    firstSome (fun (t : Nat × String) =>
                      if p.tables.any (fun x => x.1 == t.2) then none
                      else some s!"line {t.1}: table `{t.2}` is not supplied at witness `{p.pretty}`")
                      S.tabs) pts with
          | some e => .error e
          | none =>
            match runObligs S.fams pts S.obs with
            | .error e => .error e
            | .ok _ =>
              match checkHeader S pts with
              | .error e => .error e
              -- §14b.  The `resource` line is checked here, inside the parse, so a file whose
              --    claim contradicts its own program is not a `QecFile` at all.
              | .ok _ =>
              -- Resolve, then count.  The resolution is also the check that every call names
              --   a gadget the file declares, so an undeclared callee is refused here rather than
              --   costing nothing.
              match resolveProg (S.gads.map GadgetR.gad) S.prog with
              | .error e => .error e
              | .ok rp =>
              match checkClaims rp S.claims pts with
              | .error e => .error e
              | .ok _ =>
                let p0 := pts.headD {}
                .ok { file := { params := S.params,
                                points := pts.map WPoint.vars,
                                decl := declAt S.fams p0.env p0.aenv,
                                qubits := S.qubits, cbits := S.cbits, anc := S.anc,
                                prog := S.prog, claims := S.claims, types := S.types, regs :=
                                  S.progRegs,
                                gadgets := S.gads.map GadgetR.gad },
                      arrays := S.arrays, points := pts, fams := S.fams,
                      gadgets := S.gads.map GadgetR.gad }

/-- **The reader.**  Text in, a `QecFile` out — the `.qec` file is the artifact and this is the only
thing that turns it into a term. -/
def parseQecFile (src : String) : Except String QecFile :=
  (parseQecSource src).map QecSource.file

end FormalRV.QParamQEC.File
