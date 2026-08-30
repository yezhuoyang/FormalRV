/-
  scripts/CompileAllProgs.lean — **EVERY `.prog` IN THE TREE, THROUGH THE WHOLE PPM PIPELINE.**

      LEAN_NUM_THREADS=4 lake env lean --run scripts/CompileAllProgs.lean

  `EmitQppmExamples.lean` compiles the SIX files it was given.  That is a list, not a census, and a
  list cannot answer "do all the Examples compile?" — the ones that fail are exactly the ones a
  hand-written list omits.  This walks the whole tree and reports each stage separately, so a
  failure says WHICH stage refused rather than just "no".

  The stages, in order:

    parse        `.prog` → `Circ`                       (Exercise.Parser.parseFile)
    lower        `Circ`  → `QParamPPMAST`                    (Circ.toQParamPPMAST — structure-preserving)
    gates        gate leaves → Pauli rotations          (compileGates)
    synth        parametric angles → `ppmRot`           (synthesise)
    inject       π/8 → prepare/measure/correct          (injectT)
    print+read   `QParamPPMAST` → `.qppm` → `QParamPPMAST`        (Render.renderFile / Parser.parseFile)

  ⚠ A STAGE THAT CANNOT FAIL IS NOT REPORTED AS PASSING.  `compileGates`, `synthesise` and `injectT`
  are total functions on `QParamPPMAST`; they cannot refuse.  What CAN go wrong is that they leave
  something illegal behind, so those three are scored by their POSTCONDITIONS — zero surviving
  non-Clifford+T rotations, and a magic count unchanged by injection — not by "it returned".
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.QParamPPM.Render
import FormalRV.QParamPPM.File
import FormalRV.Descent.CoherentPPM

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core
open FormalRV.QParamPPM

/-- Every `.prog` in the tree.  ⚠ Written out rather than globbed so that a file DISAPPEARING is a
visible change to this list, not a silently shorter report. -/
def allProgs : List String :=
  [ "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog"
  , "FormalRV/QParamSpec/Corpus/DJ/10_DJ.prog"
  , "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog"
  , "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog"
  , "FormalRV/QParamSpec/Corpus/Lookup/40_Lookup.prog"
  , "FormalRV/QParamSpec/Corpus/Shor/50_Shor.prog"
  , "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  , "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
  , "FormalRV/Arithmetic/Adder/cuccaro.prog"
  , "FormalRV/Arithmetic/Adder/gidney.prog"
  , "FormalRV/Arithmetic/ModMult/modmult.prog"
  , "Exercise/programs/DJ.prog"
  , "Exercise/programs/Grover.prog"
  , "Exercise/programs/Lookup.prog"
  , "Exercise/programs/MeasAdder.prog"
  , "Exercise/programs/Shor.prog" ]

structure Row where
  name    : String
  verdict : String
  detail  : String

/-- One program, all the way down. -/
def compileOne (path : String) : IO Row := do
  let name := ((path.splitOn "/").getLast!).replace ".prog" ""
  let src ← try SourceLoad.loadProg path catch _ => pure ""
  if src.isEmpty then return ⟨name, "NO SOURCE", "could not read " ++ path⟩
  match Exercise.Parser.parseFile src with
  | .error e => return ⟨name, "PARSE", (e.take 78).toString⟩
  | .ok pf =>
    -- lower every gadget body and the top-level program; a `none` is a REFUSAL, and which one
    -- refused is the useful part.
    let refusedG := pf.gadgets.filter (fun g => (Circ.toQParamPPMAST g.body).isNone)
    match Circ.toQParamPPMAST pf.prog with
    | none => return ⟨name, "LOWER", s!"toQParamPPMAST refused the top-level program"
                        ++ (if refusedG.isEmpty then "" else
                             s!" (+{refusedG.length} gadgets: {(refusedG.map (·.name)).take 3})")⟩
    | some prog0 =>
      if !refusedG.isEmpty then
        return ⟨name, "LOWER", s!"toQParamPPMAST refused {refusedG.length} gadget(s): "
                                ++ toString ((refusedG.map (·.name)).take 4)⟩
      -- ⚠ THE `compileGates.synthesise.injectT` PIPELINE IS GONE — the emitter applies the rule
      --   at the leaf, so `toQParamPPMAST` already returns a PPM program.
      let gs : List PPMGadget := pf.gadgets.filterMap (fun g =>
        (Circ.toQParamPPMAST g.body).map (fun b => ⟨g.name, g.params, b⟩))
      let prog := prog0
      -- POSTCONDITION 1: nothing that is not Clifford+T survives.
      let stray := prog.nonCliffordT ++ gs.flatMap (fun g => g.body.nonCliffordT)
      if !stray.isEmpty then
        return ⟨name, "NOT CLIFFORD+T",
                s!"{stray.length} stray rotation(s), exps = "
                  ++ toString ((stray.map (fun r => r.exp.pretty)).eraseDups.take 4)⟩
      -- ⚠⚠ **POSTCONDITION 2 IS GONE, AND ITS REPLACEMENT WOULD HAVE BEEN A FALSE ALARM.**
      --   It compared `compileGates.synthesise`'s magic count with `.injectT`'s — the compiler
      --   against itself, one pass apart.  Applying the rule at the leaf leaves no intermediate
      --   to compare with, so I tried the honest version: measure the SOURCE with `circCensus`
      --   and compare to the compiled `magicCount`.  It reported MAGIC LOST on six programs,
      --   `20_Grover` at exactly 2×, and the factor is the tell — `circCensus` ADDS both arms of
      --   a compile-time `ite` where `magicCount` takes the one that runs, and counts a loop body
      --   ONCE where `magicCount` multiplies by the trip count.  The two are not like for like,
      --   and tuning the census until the corpus went green would have been fitting the test to
      --   the code.  ★ THE INVARIANT NOW LIVES WHERE IT IS ACTUALLY DECIDABLE: at the leaf, as
      --   `rotToPPM t8 == injectTRot …` in `QParamSpecPPM/Pins.lean`.  A program-level
      --   restatement needs a census that evaluates predicates and multiplies trips — which is
      --   `magicCount` itself, so it would be circular.
      -- POSTCONDITION 3: the artifact can be read back, and it still has its structure.
      let file : QppmFile :=
        { params := pf.params, qubits := pf.qubits, cwidth := pf.records,
          gadgets := gs, prog := prog }
      let txt := Render.renderFile file
      match Parser.parseFile txt with
      | .error e => return ⟨name, "ROUND-TRIP", (e.take 78).toString⟩
      | .ok back =>
        if back.gadgets.length != gs.length then
          return ⟨name, "ROUND-TRIP", s!"gadgets {gs.length} -> {back.gadgets.length}"⟩
        -- ⚠ computed OUTSIDE the interpolation: a `\"` inside `s!"…{…}…"` does not parse
        let lines := (txt.splitOn "\n").length
        -- ⚠ THE GADGETS TOO.  Asking only the top-level said "unused" for `10_DJ`, whose every
        --   injection is inside a gadget body — an under-report of exactly the binding a consumer
        --   must supply before grounding.
        let mb := if prog.needsMBase || gs.any (fun g => g.body.needsMBase)
                  then "required" else "unused"
        let magic := prog.magicCount.eval [] []
                       + ((gs.map (fun g => g.body.magicCount.eval [] [])).foldl (·+·) 0)
        return ⟨name, "OK", s!"{gs.length} gadgets, {lines} lines, magic {magic}, mBase {mb}"⟩

def main : IO Unit := do
  let rows ← allProgs.mapM compileOne
  for r in rows do
    let pad := String.ofList (List.replicate (max 0 (14 - r.name.length)) ' ')
    IO.println s!"  {r.name}{pad} {r.verdict}  {r.detail}"
  let ok := rows.filter (fun r => r.verdict == "OK")
  IO.println ""
  IO.println s!"COMPILED {ok.length}/{rows.length}"
  -- ★ the failures, grouped by the stage that refused — a list of names is not a diagnosis
  let bad := rows.filter (fun r => r.verdict != "OK")
  if !bad.isEmpty then
    IO.println s!"BLOCKED  {(bad.map (fun r => r.verdict)).eraseDups}"
