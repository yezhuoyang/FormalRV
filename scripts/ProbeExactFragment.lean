/-
  scripts/ProbeExactFragment.lean — **HOW BIG IS THE FRAGMENT WHERE FULL CHANNEL EQUALITY HOLDS?**

      LEAN_NUM_THREADS=4 lake env lean --run scripts/ProbeExactFragment.lean

  ★★★ THE QUESTION THIS DECIDES.  `CompilerCorrect.ppmSpecSat_of_channel_eq` — the file calls it
  *"the whole compiler argument, entire"* — assumes FULL channel equality

      ∀ ρ, c_eval Cp ρ = c_eval Cs ρ

  between the compiled program and the source circuit.  That is FALSE for any unit that compiles to
  a measurement gadget: a `quarterRot` consumes a fresh `|Y+⟩` and writes two record slots, so the
  two densities differ on the resource wires no matter how correct the compiler is.

  ⇒ **THE THEOREM IS ONLY NON-VACUOUS ON THE UNITS THAT COMPILE TO PAULI FRAMES ALONE.**  This
  probe measures that set.  If it is empty, the existing transport theorem is vacuous and the exact
  half needs the data-band relation before ANY unit can be discharged; if it is large, there is a
  fragment that can be closed with what is already proved.

  ⚠⚠ A CALL IS TRANSITIVE, AND A WALK THAT DOES NOT FOLLOW IT REPORTS A MEASURING UNIT AS PURE.
  That is this tree's documented `magicCount` defect (`refusals` cannot see a dropped call).  The
  classification below takes the transitive closure over the artifact's own gadget table and
  reports UNRESOLVED calls separately rather than treating them as harmless.
-/
import FormalRV.QParamSpecPPM.DJTransport
import FormalRV.QParamSpecPPM.SourceSpecs
import FormalRV.QParamPPM.File

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.SourceSpecs

/-- What a body contains, for the one distinction that matters here. -/
structure Content where
  frames    : Nat := 0   -- `frameP` — a Pauli frame update, EXACT, touches no resource wire
  measuring : Nat := 0   -- `measP`/`meas`/`cond` — writes a record slot
  prepares  : Nat := 0   -- `prepMagic` — consumes a fresh resource wire
  approx    : Nat := 0   -- `ppmRot`/`rot` — the approximating constructors
  gates     : Nat := 0   -- an UNCOMPILED gate leaf
  framesC   : Nat := 0   -- `frameC` — dropped by the ground lowering
  unresolved : List String := []   -- calls with no gadget in this file
  -- ⚠ `Inhabited` is required, not decorative: `contentOf` is `partial`, and Lean cannot compile a
  --   `partial def` whose return type it cannot show nonempty.
  deriving Repr, Inhabited

def Content.add (a b : Content) : Content :=
  { frames := a.frames + b.frames, measuring := a.measuring + b.measuring
  , prepares := a.prepares + b.prepares, approx := a.approx + b.approx
  , gates := a.gates + b.gates, framesC := a.framesC + b.framesC
  , unresolved := a.unresolved ++ b.unresolved }

/-- ★ PURE-FRAME = the fragment where `c_eval Cp ρ = c_eval Cs ρ` can hold on the nose: no record
is written, no resource wire consumed, nothing approximated. -/
def Content.isPureFrame (c : Content) : Bool :=
  c.measuring == 0 && c.prepares == 0 && c.approx == 0 && c.gates == 0
    && c.framesC == 0 && c.unresolved.isEmpty

/-- ★★ **THE DIRECT CONTENT, PLUS THE NAMES THIS BODY CALLS.**  Calls are NOT followed here.

⚠⚠ AN INLINING WALK IS EXPONENTIAL ON THIS CORPUS, MEASURED.  Following each call by re-walking
the callee's body re-does that body once per call SITE; on `80_CainXu2026` (61 gadgets, 44 loops)
the probe did not terminate in ten minutes.  Direct content + a FIXPOINT over the call graph is
linear, and it is the same idiom `Parser.recBaseTable` already uses for the same reason. -/
def directOf : PPMSymN → Content × List String
  | .frameP _            => ({ frames := 1 }, [])
  | .measP _ _           => ({ measuring := 1 }, [])
  | .meas _ _            => ({ measuring := 1 }, [])
  | .cond _ b            => let (c, k) := directOf b; (Content.add { measuring := 1 } c, k)
  | .prepMagic _ _       => ({ prepares := 1 }, [])
  | .ppmRot _ _ _ _ _ _ _ => ({ approx := 1 }, [])
  | .rot _               => ({ approx := 1 }, [])
  | .gate _              => ({ gates := 1 }, [])
  | .frameC _            => ({ framesC := 1 }, [])
  | .app a b             => let (c₁, k₁) := directOf a; let (c₂, k₂) := directOf b
                            (Content.add c₁ c₂, k₁ ++ k₂)
  | .ite _ a b           => let (c₁, k₁) := directOf a; let (c₂, k₂) := directOf b
                            (Content.add c₁ c₂, k₁ ++ k₂)
  | .embed _ b           => directOf b
  | .forRange _ _ _ b    => directOf b
  | .forRangeH _ _ _ b   => directOf b
  | .forRangeDown _ _ b  => directOf b
  | .call nm _ _         => ({}, [nm])
  | .nop                 => ({}, [])

/-- ★ **IS THIS NAME PURE, TRANSITIVELY?**  Monotone fixpoint: everything starts pure and a name is
demoted when its own body is impure or any callee is demoted / unresolved.  `gs.length + 1` rounds
suffice because each round demotes at least one name until it stabilises.

⚠ AN UNRESOLVED CALLEE DEMOTES.  A name this file does not define cannot be shown pure, and
treating it as harmless is exactly the blind-`call` defect this corpus has shipped before. -/
def purityTable (gs : List PPMGadget) : List (String × Bool) :=
  let direct : List (String × (Content × List String)) :=
    gs.map (fun g => (g.name, directOf g.body))
  let step (tbl : List (String × Bool)) : List (String × Bool) :=
    direct.map (fun (nm, (c, ks)) =>
      (nm, c.isPureFrame && ks.all (fun k =>
             match tbl.find? (fun q => q.1 == k) with
             | some (_, b) => b
             | none        => false)))
  let rec go : Nat → List (String × Bool) → List (String × Bool)
    | 0,      t => t
    | fuel+1, t => let t' := step t; if t' == t then t else go fuel t'
  go (gs.length + 1) (gs.map (fun g => (g.name, true)))

/-- The transitive verdict for one body, against a settled table. -/
def bodyIsPure (tbl : List (String × Bool)) (b : PPMSymN) : Bool :=
  let (c, ks) := directOf b
  c.isPureFrame && ks.all (fun k =>
    match tbl.find? (fun q => q.1 == k) with
    | some (_, v) => v
    | none        => false)

/-- The direct content of a body, for reporting sizes. -/
def contentOf (b : PPMSymN) : Content := (directOf b).1

def report (nm : String) : IO (Nat × Nat) := do
  let p ← resolveQppm nm
  let txt ← IO.FS.readFile p
  match Parser.parseFile txt with
  | .error e => IO.println s!"  ⚠ {nm}: REFUSED — {e.take 80}"; return (0, 0)
  | .ok f =>
    let units : List (String × PPMSymN) :=
      f.gadgets.map (fun g => (g.name, g.body)) ++ [("program", f.prog)]
    let tbl := purityTable f.gadgets
    let mut pure := 0
    let mut tot := 0
    let mut pureNames : List String := []
    for (u, b) in units do
      -- ⚠ SKIP AN EMPTY BODY.  A library's `program` is `.nop`, whose content is `{}` and which is
      --   therefore "pure frame" VACUOUSLY.  Counting it would inflate the fragment with units
      --   that have no content to be correct about.
      let c := contentOf b
      let (_, ks) := directOf b
      let empty := c.frames == 0 && c.measuring == 0 && c.prepares == 0 && c.approx == 0
                     && c.gates == 0 && c.framesC == 0 && ks.isEmpty
      if empty then continue
      tot := tot + 1
      if bodyIsPure tbl b then
        pure := pure + 1
        pureNames := pureNames ++ [s!"{u} ({c.frames} frameP)"]
    IO.println s!"  {nm}: {pure} PURE-FRAME of {tot} non-empty units"
    if !pureNames.isEmpty then
      IO.println s!"      {pureNames.take 6}"
    return (pure, tot)

def main : IO Unit := do
  IO.println "── THE PURE-FRAME FRAGMENT — where `c_eval Cp = c_eval Cs` can hold exactly ──"
  let mut p := 0
  let mut t := 0
  for nm in [ "01_primer", "10_DJ", "20_Grover", "30_MeasAdder", "40_Lookup"
            , "60_GE2021", "70_Gidney2025", "80_CainXu2026"
            , "cuccaro", "gidney", "modmult"
            , "ex_DJ", "ex_Grover", "ex_Lookup", "ex_MeasAdder" ] do
    try
      let (a, b) ← report nm
      p := p + a; t := t + b
    catch e => IO.println s!"  ⚠ {nm}: {e}"
  IO.println s!"\n★ TOTAL: {p} PURE-FRAME units of {t} non-empty units across the corpus."
  if p == 0 then
    IO.println "⚠⚠ ZERO ⇒ `ppmSpecSat_of_channel_eq`'s hypothesis is UNSATISFIABLE on this corpus, \
so the exact half CANNOT be discharged through it — the data-band relation is required first."
  else
    IO.println "★ NON-ZERO ⇒ there is a fragment the EXISTING transport theorem can close today."
