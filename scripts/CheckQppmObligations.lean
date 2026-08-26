/-
  scripts/CheckQppmObligations.lean
  ─────────────────────────────────
  **HOW MANY `.qppm` UNITS ARE NOW A REAL PROOF TASK — AND WHAT BLOCKS THE REST.**

      LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmObligations.lean

  ★★ THIS REPORTS A STATUS, NOT A RESULT.  Nothing here is a theorem.  It answers the two audits
  this lane's standard names, both of which cost minutes and would have caught all three of the
  "reach reported as correctness" failures:

    1. **LIST THE LEAVES YOUR MODEL REFUSES.**  If the interesting ones are on that list, you have
       not proved what you think.  `toCircFresh` refuses five leaves; `ppmSpecSat` DEMANDS the
       lowering succeed, so a unit containing one is a unit whose obligation is FALSE, not open.
    2. **ASK WHAT YOUR GREEN GATE COMPARES.**  A unit is counted a TARGET here only when all four
       hold: the block parses, it has BOTH clauses, every name in it resolves against the
       artifact's own table, and the unit's PPM body lowers.  Any one missing and it is not a
       proof task yet, whatever its `.prog` says.

  ⚠ A UNIT COUNTED HERE IS **STATABLE**, NOT PROVED.  The transport theorem
  (`Obligation.ppmSpecSat_of_denote_eq`) still needs its `hAgree` hypothesis discharged, which is
  the (a)+(b1)+(b2)+(c) factorisation — and (b2) is open at the MULTI-FACTOR axis, i.e. for every
  unit containing a `CX`.  That column is reported separately below for exactly that reason.
-/
import FormalRV.QParamSpecPPM.Obligation
import FormalRV.QParamSpecPPM.SourceSpecs

open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.SpecParse
open FormalRV.QParamSpecPPM.SourceSpecs
open FormalRV.QParamSpec.QParamSpec.Parser
open FormalRV.PPM.Prog (PKind)

def corpus : List String :=
  [ "01_primer", "10_DJ", "20_Grover", "30_MeasAdder", "40_Lookup", "60_GE2021", "70_Gidney2025"
  , "cuccaro", "gidney", "modmult"
  , "ex_DJ", "ex_Grover", "ex_Lookup", "ex_MeasAdder" ]

/-- ★ THE SIMPLE EXERCISES — the owner's instruction is simplest-first, and `60_GE2021` /
`70_Gidney2025` are explicitly LAST.

⚠⚠ AND `01_primer` AND `10_DJ` ARE NOT TWO FILES' WORTH OF WORK.  They declare the SAME 13 unit
names and **12 of the 13 bodies are byte-identical**; only `program` differs (the primer's is a
library stub with no triple, DJ's is the real program spec).  So the handoff's "33 units" across
`01_primer`(12) + `10_DJ`(13) + `20_Grover`(8) counts the twelve shared gadget blocks TWICE.
The distinct count is 12 + 1 + 8 = **21**. -/
def simpleFiles : List String := ["01_primer", "10_DJ", "20_Grover"]

/-! ## §1 THE REFUSED LEAVES, PER UNIT — audit (1) -/

/-- Which of `toCircFresh`'s five refused leaves a body actually contains.  ⚠ `call` is counted
separately because it is STRUCTURAL — `inlineCalls` resolves it — while `ppmRot` is PHYSICAL and
must stay refused: a symbolic-depth rotation has no exact Clifford+T form, so any circuit for it
would be fabricated. -/
structure Refused where
  rot      : Nat := 0
  ppmRot   : Nat := 0
  frameC   : Nat := 0
  cczState : Nat := 0
  call     : Nat := 0
  deriving Inhabited

def Refused.add (a b : Refused) : Refused :=
  { rot := a.rot + b.rot, ppmRot := a.ppmRot + b.ppmRot, frameC := a.frameC + b.frameC
  , cczState := a.cczState + b.cczState, call := a.call + b.call }

instance : Append Refused := ⟨Refused.add⟩

/-- ⚠ WORKLIST, NOT PER-NODE RECURSION.  Per-node recursion overflows the interpreter on
corpus-sized ASTs — `40_Lookup` cannot be walked that way at all.  This is the standing rule. -/
def refusedIn (p : PPMSymN) : Refused := Id.run do
  let mut work : List PPMSymN := [p]
  let mut acc : Refused := {}
  let mut fuel := 2000000
  while fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | x :: rest =>
        work := rest
        match x with
        | .rot _              => acc := acc ++ { rot := 1 }
        | .ppmRot _ _ _ _ _ _ _ => acc := acc ++ { ppmRot := 1 }
        | .frameC _           => acc := acc ++ { frameC := 1 }
        | .prepMagic sp _     => if sp matches .cczState then acc := acc ++ { cczState := 1 }
        | .call _ _ _         => acc := acc ++ { call := 1 }
        | .cond _ b           => work := b :: work
        | .app a b            => work := a :: b :: work
        | .embed _ b          => work := b :: work
        | .ite _ x' y'        => work := x' :: y' :: work
        | .forRange _ _ _ b   => work := b :: work
        | .forRangeH _ _ _ b  => work := b :: work
        | .forRangeDown _ _ b => work := b :: work
        | _                   => pure ()
  return acc

def Refused.isClean (r : Refused) : Bool :=
  r.rot == 0 && r.ppmRot == 0 && r.frameC == 0 && r.cczState == 0

def Refused.render (r : Refused) : String :=
  let parts := (if r.rot > 0 then [s!"rot {r.rot}"] else [])
    ++ (if r.ppmRot > 0 then [s!"ppmRot {r.ppmRot}"] else [])
    ++ (if r.frameC > 0 then [s!"frameC {r.frameC}"] else [])
    ++ (if r.cczState > 0 then [s!"cczState {r.cczState}"] else [])
  if parts.isEmpty then "—" else String.intercalate ", " parts

/-! ## §2 THE MULTI-FACTOR AXIS — what (b2) is still open for

A `measP` whose Pauli product has more than one factor is the `Z⊗X` case: `cxRotsSym` emits it for
every `CX`, and `QuarterRotChannel.lean` proves the channel identity at the single-factor `Z` and
`X` axes only.  §5 of that file derives the general axis and says, in the file, that it is a
SKETCH.  So a unit with a multi-factor measurement is blocked on mathematics; a unit without one is
blocked only on composition, which is ordinary.

⚠⚠ **COUNT THE `q` FACTORS ONLY — THE PARITY ANCILLA IS NOT PART OF THE AXIS.**  A quarter-rotation
gadget for axis `P` measures `P ⊗ Z anc[0]`, so an `H` — a SINGLE-QUBIT rotation — appears as
`measure Z q[base] Z anc[0]`, two factors.  Counting that as "multi-factor" reported all of
`nparH`, `hLayerCollapsed` and even DJ's program as blocked on (b2)'s open case, and they are not:
their axes are single-qubit and (b2) covers `Z` and `X` already.  ★ Caught by checking the number
against the handoff's own claim that `nparH`/`hLayerCollapsed` are single-qubit — a check
disagreeing with a formula does not say which is at fault, and here the CHECK was. -/
def maxFactors (p : PPMSymN) : Nat := Id.run do
  let mut work : List PPMSymN := [p]
  let mut best := 0
  let mut fuel := 2000000
  while fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | x :: rest =>
        work := rest
        match x with
        | .measP fs _         =>
            let n := (fs.filter (fun f => f.reg matches .q)).length
            if n > best then best := n
        | .frameP fs          =>
            let n := (fs.filter (fun f => f.reg matches .q)).length
            if n > best then best := n
        | .cond _ b           => work := b :: work
        | .app a b            => work := a :: b :: work
        | .embed _ b          => work := b :: work
        | .ite _ x' y'        => work := x' :: y' :: work
        | .forRange _ _ _ b   => work := b :: work
        | .forRangeH _ _ _ b  => work := b :: work
        | .forRangeDown _ _ b => work := b :: work
        | _                   => pure ()
  return best

/-! ## §3 THE REPORT -/

structure Status where
  file      : String
  unit      : String
  parses    : Bool
  triple    : Bool
  resolves  : Bool
  lowers    : Bool
  refused   : Refused
  factors   : Nat
  -- ★★ DOES THE `ensures` NAME A BAND?  `specTriple` dispatches on `Assertion.asWriter`: a bare
  --   WRITER gives `satisfiesWriter` (a band claim), anything else gives STATE EQUALITY.
  -- ⚠⚠ THE DISTINCTION IS NOW LOAD-BEARING, NOT COSMETIC.  `CompilerCorrect.
  --   ppmSpecSat_of_resourceLocal` — the meta theorem every artifact is meant to go through —
  --   covers the WRITER arm only, and that is forced: a compilation which leaves a measurement
  --   outcome on a record slot cannot satisfy an equality of the WHOLE density.  So this column
  --   is the reachable set of the exact half, and a unit outside it needs its `ensures` restated
  --   as a band or a partial trace.
  writerArm : Bool
  note      : String

def statusesOf (nm : String) : IO (List Status) := do
  let txt ← IO.FS.readFile (← resolveQppm nm)
  match Parser.parseFile txt with
  | .error e => return [⟨nm, "<file>", false, false, false, false, {}, 0, false, e.take 40 |>.toString⟩]
  | .ok f =>
    let genv : PPMGadgetEnv := f.gadgets.map (fun g => ⟨g.name, g.params, g.body⟩)
    let mut out : List Status := []
    for (unit, _) in f.specs do
      -- the unit's own PPM body: a gadget's, or the program's
      let body : PPMSymN :=
        if unit == "program" then f.prog
        else ((f.gadgets.find? (fun g => g.name == unit)).map PPMGadget.body).getD .nop
      let inlined := inlineCalls genv 64 body
      let refused := refusedIn inlined
      -- ⚠⚠ `toCircFresh` IS ONLY HALF THE ARROW.  `ppmDenote` is `toCircFresh` **then**
      --   `Circ.toBaseCom`, and an earlier version of this script called a unit "statable" on the
      --   first half alone — so its count was an upper bound presented as a measurement.
      --   `Circ.comReady` is the computable predicate for the fragment `toBaseCom` accepts.
      -- ⚠ STILL AN UPPER BOUND, and the residue is named: `toBaseCom` ALSO returns `none` for a
      --   quantum `ctrl` whose body lowers to a measurement, or whose control wire sits inside its
      --   own gates' footprint.  `comReady` does not check either, so `comReady = true` is
      --   NECESSARY and not sufficient.  Reporting it as sufficient would repeat the defect this
      --   comment exists to record.
      let circ? := toCircFresh (.lit 0) (.lit 0) (.lit 0) inlined
      let lowers := match circ? with
                    | some c => c.comReady
                    | none   => false
      let facs := maxFactors inlined
      match blockOf f unit with
      | .error e =>
          -- distinguish "would be vacuous" from "does not parse" — they need different fixes
          let (sem, _) := semanticLines (((f.specs.find? (fun s => s.1 == unit)).map Prod.snd).getD [])
          let parsedAnyway :=
            match (pctxOf f) with
            | .ok pc => (parseSpecBlock pc unit sem).toOption.isSome
            | .error _ => false
          out := out ++ [⟨nm, unit, parsedAnyway, false, false, lowers, refused, facs, false,
                          (e.take 46).toString⟩]
      | .ok (b, _) =>
          let triple := b.assumes.isSome && b.ensures.isSome
          -- ★ WHICH ARM OF `specTriple` THIS BLOCK LANDS IN — see `Status.writerArm`.
          -- ⚠ FULLY QUALIFIED: `asWriter` lives in `…QParamSpec.Meaning`, which this script does
          --   not open (it opens `…QParamSpec`).  The short name resolves in `CompilerCorrect`
          --   only because that module opens `Meaning`.
          let wArm := match b.ensures with
                      | some post =>
                          (FormalRV.QParamSpec.QParamSpec.Meaning.Assertion.asWriter post).isSome
                      | none      => false
          out := out ++ [⟨nm, unit, true, triple, true, lowers, refused, facs, wArm,
                          if triple then "" else "no assumes/ensures — nothing to prove"⟩]
    return out

def main : IO Unit := do
  -- ═══ SELF-TESTS — a walk returning 0 for everything would report a clean corpus ═══
  let fZ : PFactorS := ⟨.lit 0, PKind.z, PReg.q⟩
  let fX : PFactorS := ⟨.lit 1, PKind.x, PReg.q⟩
  let mSite : CSite := ⟨.lit 0, CReg.m⟩
  let pr : PPMSymN := .ppmRot [fZ] (.lit 3) (.lit 0) (.lit 0) (.lit 1) (.lit 0) (.lit 1)
  let looped : PPMSymN := .forRange "i" (.lit 0) (.lit 4) (.cond mSite pr)
  let clean : PPMSymN := .app (.frameP [fZ]) .nop
  let fAnc : PFactorS := ⟨.lit 0, PKind.z, PReg.anc⟩
  let twoFac : PPMSymN := .measP [fZ, fX, fAnc] mSite
  let oneFac : PPMSymN := .measP [fZ, fAnc] mSite
  let checks : List (String × Bool) :=
    [ ("ppmRot seen at top level",        (refusedIn pr).ppmRot == 1)
    , ("ppmRot seen under loop+cond",     (refusedIn looped).ppmRot == 1)
    , ("a clean body reports clean",      (refusedIn clean).isClean)
    , ("frameC detected",                 (refusedIn (.frameC ⟨false, .lit 1, [fZ]⟩)).frameC == 1)
    , ("call counted but not a refusal",  (refusedIn (.call "g" [] default)).call == 1
                                           && (refusedIn (.call "g" [] default)).isClean)
    , ("cczState detected",               (refusedIn (.prepMagic .cczState (.lit 0))).cczState == 1)
    , ("tState is NOT a refusal",         (refusedIn (.prepMagic .tState (.lit 0))).isClean)
    , -- ★ THE ANCILLA CONTROL: an `H` gadget is `measure Z q[b] Z anc[0]` and its axis is ONE.
      ("gadget ancilla is not an axis factor", maxFactors oneFac == 1)
    , ("two-qubit axis = 2 (ancilla still excluded)", maxFactors twoFac == 2)
    , ("an all-ancilla measurement has axis 0", maxFactors (.measP [fAnc] mSite) == 0)
    , ("factors found under a loop",      maxFactors (.forRange "i" (.lit 0) (.lit 2) twoFac) == 2)
    , -- ⚠ the load-bearing negative control: a refusing body must NOT lower
      ("a ppmRot body does not lower",    !(toCircFresh (.lit 0) (.lit 0) (.lit 0) pr).isSome)
    , ("a clean body DOES lower",         (toCircFresh (.lit 0) (.lit 0) (.lit 0) clean).isSome) ]
  for (nm, ok) in checks do
    if !ok then IO.println s!"[self-test] ⚠ FAILED: {nm}"
  if !checks.all Prod.snd then IO.println "⚠ self-test FAILED — not reporting"; return
  IO.println s!"[self-test] leaf-refusal and axis walks see through loops and stay quiet on clean \
bodies: {checks.length}/{checks.length} OK"
  IO.println ""

  let mut all : List Status := []
  for nm in corpus do
    all := all ++ (← statusesOf nm)

  -- ═══ THE SIMPLE EXERCISES, UNIT BY UNIT ═══
  IO.println "═══ THE SIMPLE EXERCISES — the owner's simplest-first target ═══"
  IO.println ""
  IO.println "  parse  triple  names  lowers  axis   unit"
  IO.println "  ─────  ──────  ─────  ──────  ────   ─────────────────────────────────────────"
  let mk (b : Bool) : String := if b then "  ✓  " else "  ✗  "
  let mut statable : List Status := []
  for s in all do
    if simpleFiles.contains s.file then
      let ax := if s.factors > 1 then s!"{s.factors}★" else s!"{s.factors} "
      IO.println s!"  {mk s.parses}  {mk s.triple}  {mk s.resolves}  {mk s.lowers}  {ax}   \
{s.file}/{s.unit}{if s.note.isEmpty then "" else "   ⚠ " ++ s.note}"
      if s.parses && s.triple && s.resolves && s.lowers then statable := statable ++ [s]
  IO.println ""
  -- ⚠ DE-DUPLICATE: `01_primer` and `10_DJ` share twelve byte-identical blocks.
  let distinct := (statable.map (fun s => s.unit)).eraseDups
  let singleAxis := statable.filter (fun s => s.factors <= 1)
  let distinctSingle := (singleAxis.map (fun s => s.unit)).eraseDups
  IO.println s!"STATABLE among the simple exercises: {statable.length} unit-instances, \
{distinct.length} DISTINCT units"
  IO.println s!"  (01_primer and 10_DJ share 12 byte-identical blocks — counting file-by-file \
double-counts them)"
  IO.println ""
  IO.println s!"⚠ OF THOSE, THE ONES (b2) ALREADY COVERS — single-factor rotation axis only: \
{distinctSingle.length}"
  IO.println s!"      {distinctSingle}"
  IO.println s!"  The rest carry a MULTI-FACTOR axis (a `CX` ⇒ `Z⊗X`), where the channel identity \
is numeric-only:"
  IO.println s!"      {((statable.filter (fun s => s.factors > 1)).map (fun s => s.unit)).eraseDups}"
  IO.println ""

  -- ═══ WHOLE CORPUS ═══
  let tot := all.length
  let par := (all.filter (·.parses)).length
  let tri := (all.filter (fun s => s.parses && s.triple)).length
  let res := (all.filter (fun s => s.triple && s.resolves)).length
  let low := (all.filter (fun s => s.triple && s.resolves && s.lowers)).length
  IO.println "═══ WHOLE CORPUS — the funnel ═══"
  IO.println s!"  {tot}  spec blocks in the 14 artifacts"
  IO.println s!"  {par}  parse into a `SpecBlock` (`SpecParse.semanticLines` + `parseSpecBlock`)"
  IO.println s!"  {tri}  carry BOTH an `assumes` and an `ensures`  \
(`specTriple` reads a missing `ensures` as False, not as satisfied)"
  IO.println s!"  {res}  resolve every name against the artifact's own `amps`/`define` table"
  IO.println s!"  {low}  ALSO pass `toCircFresh` AND `Circ.comReady` ⇒ `ppmSpecSat` is STATABLE"
  IO.println   "         ⚠ UPPER BOUND: `comReady` is necessary for `toBaseCom`, not sufficient — it does not check the two `ctrl` refusals."
  -- ★★★ THE REACHABLE SET OF THE EXACT META THEOREM, measured rather than asserted.
  let wr  := (all.filter (fun s => s.triple && s.resolves && s.writerArm)).length
  let wrl := (all.filter (fun s => s.triple && s.resolves && s.lowers && s.writerArm)).length
  IO.println s!"  {wr}  of those state `ensures` as a BAND WRITER — the arm \
`CompilerCorrect.ppmSpecSat_of_resourceLocal` covers"
  IO.println s!"  {wrl}  ⇒ STATABLE **and** in the writer arm: what the EXACT half can reach today"
  IO.println   "         ⚠ the rest state `ensures` as a full KET, which `specTriple` reads as STATE"
  IO.println   "           EQUALITY — and a compilation that writes a record slot cannot satisfy that."
  IO.println   "           Those need the `ensures` restated as a band, or a partial trace."
  IO.println ""
  -- audit (1), stated as the standard demands
  let refusedUnits := all.filter (fun s => s.triple && s.resolves && !s.lowers)
  IO.println s!"⚠ AUDIT (1) — THE LEAVES THE MODEL REFUSES.  {refusedUnits.length} units have a \
full, resolving triple and STILL do not lower:"
  for s in refusedUnits.take 18 do
    IO.println s!"      {s.file}/{s.unit}: {s.refused.render}"
  if refusedUnits.length > 18 then
    IO.println s!"      … and {refusedUnits.length - 18} more"
  IO.println ""
  IO.println "⚠⚠ NOTHING ABOVE IS A PROVED SPEC.  `ppmSpecSat` being STATABLE means the proposition"
  IO.println "   exists and is not vacuous by construction; discharging it needs `hAgree`, which is"
  IO.println "   the (a)+(b1)+(b2)+(c) factorisation, and (b2) is open at the multi-factor axis."
