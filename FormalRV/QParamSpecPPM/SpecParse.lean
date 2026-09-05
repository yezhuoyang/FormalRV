/-
  FormalRV.QParamSpecPPM.SpecParse
  ────────────────────────────────
  **A `.qppm`'s `assumes`/`ensures` AS A PARSE — the step that turns a comment into an obligation.**

  ## WHAT WAS MISSING

  `QppmFile.specs : List (String × List String)` is RAW TEXT, and its only two consumers were the
  reader that splits the block and the printer that writes it back.  There was no `specTriple`, no
  `SpecAST`, no obligation of any kind anywhere in `QParamSpecPPM/` — so every semantic clause in
  all fourteen artifacts was a COMMENT, and "128 units carry a full triple" counted TEXT.

  ★★ AND KEEPING IT AS TEXT WAS RIGHT, FOR THE EMITTER.  `SourceSpecs.specBlocksOf` explains why:
  the clauses are transferred UNCHANGED, so re-parsing them only to print them back would need a
  printer agreeing with the reader exactly — a round-trip this corpus has been bitten by nine times.
  That argument is about EMISSION and it is correct about emission.  It is not an argument about
  proving.  So this module adds a parse **alongside** the text: the artifact still carries verbatim
  lines, `CheckQppmRoundTrip` still holds them byte-identical, and the READER additionally folds
  those same lines into the `SpecBlock` that `QParamMeaning.specTriple` already consumes.

  ## ⚠ THE OBLIGATION IS THE PARSE OF **THIS FILE**, AND OF NOTHING ELSE

  It would be much easier to reuse the `.prog`'s already-parsed block on the grounds that
  `CheckQppmClauseTransfer` shows the text identical.  That gate is a `lake env lean --run` SCRIPT,
  not a theorem, and a spec read against another file's dictionary is the pairing risk
  `QParamFromProg` §2 names.  Everything here — clauses, `amps`, `define` table — comes out of the
  one `QppmFile`.

  ## ⚠⚠ AND A PARSE IS NOT YET A MEANING — §3 IS THE LOAD-BEARING PART

  `SExpr.evalF`'s `.app` arm is `| none => 0` and `parseAtom` emits `.app f ps` for ANY name,
  declared or not.  So a block that parses cleanly against an EMPTY `DefEnv` reads every call to a
  `define`d function as the number ZERO: `ensures {{ Σ x < 2^n . l1Update(n, s, α)(x) * … }}`
  denotes the ZERO VECTOR, and the "obligation" says the gadget annihilates the state.  Measured on
  this corpus before `QppmFile.defines` existed: **65 of 126 transferred triples** had at least one
  unresolved call, including **all 8 of `20_Grover`'s**.  Nothing textual could see it —
  `CheckQppmClauseTransfer` was byte-green throughout, because the text was never the problem.

  §3 therefore REFUSES a block with an unresolved name instead of returning it, and `qppm_spec_def`
  propagates the refusal.  A vacuous spec cannot become a Lean constant on this rail.
-/
import FormalRV.QParamPPM.File
import FormalRV.QParamSpec.QParamParser
import FormalRV.QParamSpec.Core.SourceLoad

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Elab
open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Parser

namespace FormalRV.QParamSpecPPM.SpecParse

/-! ## §1 THE THREE THINGS THE PPM SPEC SURFACE DOES THAT `QParamParser` REFUSES

Measured, not assumed: fed its own lines verbatim, the reader refuses **all 227** blocks in the
corpus. `scripts/CheckQppmSpecParse.lean` §1 reports the split and re-measures it on every run.

| cause | blocks | what it is |
|---|---|---|
| `·` for multiplication | 165 | the shipped corpus's surface is `·`/` mod `/`<=`; `QParamParser` reads `*`/`%`/`≤`. `QParamFromProg`'s docstring records the two surfaces as a migration in progress. |
| `frame`/`magicT`/`synthEps`/`bound` | 60 | the PPM `resource` line is a DIFFERENT VOCABULARY — `ResKey` fixes ten names and none of those four is among them |
| `within \|\|.\|\| <= e` | 2 | an appended SUFFIX, not part of the ket; `parseAssertion` requires the line to close on `}}` |

⚠⚠ **THE `resource` LINE IS DROPPED, NOT TRANSLATED, AND THAT HAS A CONSEQUENCE TO STATE OUT LOUD.**
The PPM resource column already has its checker — `Spec.specPPMCostOK`, which reads
`QppmFile.resource?` and understands those keys.  Feeding it through `SpecBlock` would need a second
vocabulary and a second checker for the same numbers.  So `SpecBlock.resource` comes back **EMPTY**
here, and therefore `QParamMeaning.specCostOK` over one of these blocks is **VACUOUSLY TRUE**.
★ It must never be quoted as a resource result.  This module states the SEMANTIC column only;
resource stays with `specPPMCostOK`, exactly as `GadgetSpec` splits `R_count` from `R_depth`.

✅⚠⚠ **THE `within` BOUND NOW REACHES THE BLOCK — CORRECTED 2026-08-25.**  It was cut and then
DISCARDED (`blockOf` opened `let (sem, _) := …`), so an artifact whose `ensures` said
"within ‖·‖ ≤ ε" produced a `SpecBlock` asserting the EXACT ket — and `Obligation.ppmSpecSat` over
it was **strictly stronger than its own source**.  That is why `¬ ppmSpecSat` for `rzLadder` /
`rungCell` refuted the exact READING and not the artifact's claim.  §4 now parses it into
`Assertion.err`.

⚠⚠ **CARRIED IS NOT CHECKED.**  `Meaning.specTriple`'s two arms are EQUALITIES; an approximate claim
needs a NORM on `DensityMat`, which this layer does not have.  So `err` is PARSED and CARRIED and
not yet consumed — the same split `Obligation.lean` draws for `outcomes`.  Nothing may read a green
row as evidence that an error bound was verified.
⚠ And it must end up REAL-valued: `SynthError.nat_bound_unsound_or_trivial` proves an ℕ reading is
unsound (`0`) or trivial (`≥ 1`), with nothing between. -/

/-- Cut the emitter's `within ||.|| <= e` suffix off a line: the line, and the bound if there was
one. -/
def cutWithin (l : String) : String × Option String :=
  match l.splitOn "within ||.|| <=" with
  | [before, after] => (before.trimAsciiEnd.toString, some after.trimAscii.toString)
  | _               => (l, none)

/-- `·` → `*`.  The one surface difference that reaches these artifacts' semantic lines. -/
def normOps (l : String) : String := l.replace "·" "*"

/-- ★ **THE SEMANTIC LINES OF A `.qppm` SPEC BLOCK**, in the surface `QParamParser` reads, plus the
`within` bounds that were cut.  ⚠ ONE COPY — `scripts/CheckQppmSpecParse.lean` imports this rather
than restating it; two copies of a slicer is how a checker comes to agree with a bug instead of
catching it, which is the reasoning `SourceSpecs.lean` already gives for itself. -/
def semanticLines (lines : List String) : List String × List String :=
  let keep := lines.filter (fun l => !l.trimAscii.toString.startsWith "resource")
  (keep.map (fun l => normOps (cutWithin l).1), keep.filterMap (fun l => (cutWithin l).2))

/-! ## §2 THE ARTIFACT'S OWN ENVIRONMENT -/

/-- Fold the artifact's own `define` lines into the two environments `SExpr.evalF` and
`SProp'.holds` consult.  ⚠ `logicalLines` first: a `define` body may wrap, and `20_Grover`'s
`grvAmp` does. -/
def envOf (f : QppmFile) : Except String (DefEnv × PDefEnv) := do
  let defLines := logicalLines ["define"] f.defines
  let mut raws : List RawDefine := []
  for l in defLines do
    if l.trimAscii.toString.startsWith "define" then raws := raws ++ [← parseDefineHead l]
  collectDefines { amps := f.amps } raws

/-- The parser context the artifact affords: its `amps` names and its propositional `define`s. -/
def pctxOf (f : QppmFile) : Except String PCtx := do
  let (_, pde) ← envOf f
  return { amps := f.amps, pdefs := pde }

/-! ## §3 ⚠⚠ THE SCOPE CHECK — WITHOUT IT THE PARSE IS DECORATION

Every name a parsed block will look up, in three classes that fail three different ways:
`.app`/`.appFun` miss to `0` through `DefEnv`; `.amp` misses through `Ctx.lookupAmp`; `.idx` misses
through `ArrEnv`.  They are collected apart because a merged report would name the wrong fix. -/

structure Names where
  /-- applied `define` names — `f(…)` and `f(…)(x)` -/
  apps : List String := []
  /-- amplitude families — `α(e)` -/
  amps : List String := []
  /-- array-valued parameters — `P[k]` -/
  idxs : List String := []
  deriving Inhabited

def Names.merge (a b : Names) : Names :=
  { apps := a.apps ++ b.apps, amps := a.amps ++ b.amps, idxs := a.idxs ++ b.idxs }

instance : Append Names := ⟨Names.merge⟩

def Names.dedup (n : Names) : Names :=
  { apps := n.apps.eraseDups, amps := n.amps.eraseDups, idxs := n.idxs.eraseDups }

def Names.isEmpty (n : Names) : Bool :=
  n.apps.isEmpty && n.amps.isEmpty && n.idxs.isEmpty

/-- ⚠ EXHAUSTIVE BY CONSTRUCTION — every `SExpr` constructor is listed.  A wildcard arm would make
the walk silently blind to whichever node the corpus actually uses, which is the same class of
defect this walk exists to catch one layer down. -/
partial def namesE : SExpr → Names
  | .var _ | .lit _ | .pi | .iota => {}
  | .neg a | .sqrt a | .log2 a | .exp a | .sin a | .cos a
  | .isqrt a | .ilog2 a | .floorE a => namesE a
  | .add a b | .sub a b | .mul a b | .div a b | .fdiv a b | .mod a b
  | .pow a b | .shr a b | .max a b | .min a b | .xor a b | .omega a b => namesE a ++ namesE b
  | .sum _ bd bo | .prod _ bd bo => namesE bd ++ namesE bo
  | .idx nm i => ({ idxs := [nm] } : Names) ++ namesE i
  | .amp nm i => ({ amps := [nm] } : Names) ++ namesE i
  | .app f as => ({ apps := [f] } : Names) ++ (as.foldl (fun acc a => acc ++ namesE a) {})
  | .appFun f as x =>
      ({ apps := [f] } : Names) ++ (as.foldl (fun acc a => acc ++ namesE a) {}) ++ namesE x
  | .bandRead _ lo hi st => namesE lo ++ namesE hi ++ namesE st
  | .iteCmp _ l r a b => namesE l ++ namesE r ++ namesE a ++ namesE b

def namesBand : Band → Names
  | .range _ lo hi     => namesE lo ++ namesE hi
  | .strided _ lo hi s => namesE lo ++ namesE hi ++ namesE s
  | .one _ e           => namesE e

partial def namesW : Writer → Names
  | .ketE e b     => namesE e ++ namesBand b
  | .ketConst _ b => namesBand b
  | .ketPlus b    => namesBand b
  | .ketMinus b   => namesBand b
  | .tensor l r   => namesW l ++ namesW r

partial def namesK : Ket → Names
  | .w x        => namesW x
  | .smul e k   => namesE e ++ namesK k
  | .sum _ bd k => namesE bd ++ namesK k
  | .add l r    => namesK l ++ namesK r
  | .ampAt nm i => ({ amps := [nm] } : Names) ++ namesE i
  -- `⊗ v < e . k` binds `v`, so — exactly like `.sum` — the BOUND is a free-name site and the
  -- binder itself is not.
  | .tensorIx _ bd k => namesE bd ++ namesK k

partial def namesP : SProp' → Names
  | .tt | .ff  => {}
  | .cmp _ l r => namesE l ++ namesE r
  | .not p     => namesP p
  | .and l r | .or l r | .imp l r | .iff l r => namesP l ++ namesP r
  | .allLt _ bd b | .exLt _ bd b => namesE bd ++ namesP b
  | .allAmp _ b => namesP b

partial def namesO : Outcomes → Names
  | .none           => {}
  | .prCmp b v _ bd => namesBand b ++ namesE v ++ namesE bd
  | .prPred p _ bd  => namesP p ++ namesE bd
  | .and l r        => namesO l ++ namesO r

/-- ★ EVERY COLUMN, including the binder bounds — a name that appears only in a `∀ v < e .` bound is
still a name the evaluator looks up. -/
def namesOfBlock (b : SpecBlock) : Names :=
  Names.dedup (
    (b.binders.foldl (fun acc p => acc ++ (match p.2 with | some e => namesE e | none => {})) {})
    ++ namesP b.requires
    ++ (match b.assumes with | some a => namesK a.ket | none => {})
    ++ (match b.ensures with | some a => namesK a.ket | none => {})
    ++ namesO b.outcomes
    ++ (b.resource.foldl (fun acc p => acc ++ namesE p.2) {}))

/-- The names this block mentions that the artifact supplies no binding for.  **Each one would
denote `0`.**  ⚠ `idxs` are NOT included: `synthEps[k]`/`tSynth[k]` are array-valued PARAMETERS
resolved from an `ArrEnv` supplied by the lane, not from anything the file declares. -/
def unresolved (f : QppmFile) (de : DefEnv) (b : SpecBlock) : Names :=
  let ns := namesOfBlock b
  { apps := ns.apps.filter (fun x => !(de.map Prod.fst).contains x)
  , amps := ns.amps.filter (fun x => !f.amps.contains x)
  , idxs := [] }

/-! ## §4 THE PARSE -/

/-- ★★★ **THE `.qppm`'s OWN `spec <unit>:` BLOCK, AS A `SpecBlock`** — the thing
`QParamMeaning.specTriple` consumes, built from this artifact's lines against this artifact's
`amps`/`define` table, and REFUSED if any name in it would denote `0`. -/
def blockOf (f : QppmFile) (unit : String) : Except String (SpecBlock × DefEnv) := do
  let (de, pde) ← envOf f
  let pc : PCtx := { amps := f.amps, pdefs := pde }
  match f.specs.find? (fun s => s.1 == unit) with
  | none =>
      throw s!"no `spec {unit}:` block (this artifact declares: {f.specs.map Prod.fst})"
  | some (_, lines) =>
      let (sem, bounds) := semanticLines lines
      let b0 ← parseSpecBlock pc unit sem
      -- ★★★★ **ATTACH THE `within ||.|| <= e` BOUND** (2026-08-25).  It used to be cut and DROPPED,
      --   so an artifact saying "within ε" produced a block asserting the EXACT ket and
      --   `ppmSpecSat` over it was STRICTLY STRONGER than its own source.  `Assertion.err` is where
      --   it now lands.
      -- ⚠ `normOps` FIRST: `semanticLines` normalises `·`→`*` on the KEPT line only, not on the
      --   bound it cut, so the bound can still carry the surface `·` that `parseExpr` refuses.
      -- ⚠⚠ A BOUND THAT DOES NOT PARSE IS REFUSED, NOT DROPPED — dropping it is the defect being
      --   repaired.  Measured before wiring this: both corpus bounds (`rzLadder`, `rungCell`) parse,
      --   `synthEps[k+1+2]` included, so the refusal costs no unit its statability.
      let b ← match bounds, b0.ensures with
        | [],  _         => pure b0
        | [e], some post => do
            let eb ← parseExpr pc (normOps e)
            pure { b0 with ensures := some { post with err := some eb } }
        | [_], none      =>
            throw s!"spec `{unit}` carries a `within ||.|| <= …` bound but no `ensures` to attach \
it to — the bound would be silently discarded."
        | _,   _         =>
            throw s!"spec `{unit}` carries {bounds.length} `within ||.|| <= …` bounds; the grammar \
allows one, on the `ensures` line."
      let u := unresolved f de b
      -- ⚠⚠ THE REFUSAL THAT MAKES THE PARSE WORTH HAVING.  See the header: an unresolved call is
      --   not a missing feature, it is a SILENTLY FALSE READING, and it passes every textual gate.
      if !u.isEmpty then
        throw s!"spec `{unit}` mentions names this artifact cannot resolve — each would denote 0 \
at `SExpr.evalF`: defines {u.apps}, amplitude families {u.amps}.  The `.prog` declares them; the \
artifact must carry them (`QppmFile.defines`/`QppmFile.amps`)."
      return (b, de)

/-- Read a `.qppm` from disk and take one unit's block. -/
def blockOfFile (path unit : String) : IO (SpecBlock × DefEnv) := do
  let txt ← IO.FS.readFile path
  match Parser.parseFile txt with
  | .error e => throw <| IO.userError s!"{path}: REFUSED BY ITS OWN READER — {e}"
  | .ok f    =>
      match blockOf f unit with
      | .error e => throw <| IO.userError s!"{path}: {e}"
      | .ok r    => return r

/-! ## §5 ★★★★ `qppm_spec_def` — **THE OBLIGATION, AS A LEAN CONSTANT**

The mechanism is `qparmspec_def`'s, deliberately: read the file at elaboration time, parse it,
reflect the result with `ToExpr`, `addAndCompile` a constant.  Same trust boundary, stated in the
same place — what is trusted is the PARSER and the `ToExpr` reflection, and nothing else.

★ THE PAIR IS EMITTED TOGETHER, AND THAT IS THE POINT.  `qparmspec_def` and `qparmspec_defs` are
two commands, so a consumer can pair one file's block with another file's `define` table and
nothing notices.  Here the block and its `DefEnv` come out of ONE `blockOf` call on ONE artifact,
so the pairing cannot be got wrong. -/

/-- `qppm_spec_def nparH from "FormalRV/Examples/Primer/01_primer.qppm" for "nparH"` declares
`nparH : SpecBlock` and `nparH_defs : DefEnv` as the parse of that artifact's own `spec nparH:`
block and its own `define` table. -/
syntax (name := qppmSpecDef) "qppm_spec_def " ident " from " str " for " str : command

open Lean.Elab.Command in
@[command_elab qppmSpecDef]
def elabQppmSpecDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_spec_def $nm:ident from $path:str for $u:str) => do
      let (b, de) ← liftM (m := IO) (blockOfFile path.getString u.getString)
      liftTermElabM do
        Lean.addAndCompile (.defnDecl {
          name := (← getCurrNamespace) ++ nm.getId, levelParams := []
          type := mkConst ``SpecBlock, value := toExpr b, hints := .abbrev, safety := .safe })
        Lean.addAndCompile (.defnDecl {
          name := (← getCurrNamespace) ++ (nm.getId.appendAfter "_defs"), levelParams := []
          type := mkConst ``DefEnv, value := toExpr de, hints := .abbrev, safety := .safe })
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSpecPPM.SpecParse
