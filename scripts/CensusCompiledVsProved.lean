/-
  **HOW MUCH OF THE CORPUS IS COMPILED, AND HOW MUCH IS PROVED?**

      LEAN_NUM_THREADS=2 lake env lean --run scripts/CensusCompiledVsProved.lean

  ⚠⚠ THESE TWO NUMBERS ARE NOT CLOSE, AND NOTHING ELSE IN THE TREE PRINTS BOTH SIDE BY SIDE.
  `Circ.toQParamPPMAST` is TOTAL on everything the corpus contains — but the only end-to-end
  semantic theorem about it, `QParamPPM.toQParamPPMAST_denote`, is guarded by `Circ.basisSafe`,
  which ADMITS only `skip`, `X`, `measure`, `call` and the classical-control skeleton, and REJECTS
  `CX`, `CCX`, `H`, `Rz` and `ctrl` — every entangling gate and every rotation.

  ⚠⚠⚠ AND `basisSafe` ADMITS `.call`, WHICH BOTH SEMANTICS DENOTE AS THE **IDENTITY**
  (`Circ.denote`'s `.call` arm and `QParamPPMAST.denote`'s `.call` arm).  So a gadget body made of
  calls satisfies the agreement theorem by BOTH SIDES BEING BLIND.  The third column below is
  therefore the honest one: bodies in the fragment that contain a leaf the value column can
  actually see.

  ★ RE-RUN THIS BEFORE QUOTING ANY "the compiler is verified" CLAIM.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.QParamPPM.Denote

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core
open FormalRV.QParamPPM

def allProgs : List String :=
  [ "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog"
  , "FormalRV/QParamSpec/Corpus/DJ/10_DJ.prog"
  , "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog"
  , "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog"
  , "FormalRV/QParamSpec/Corpus/Lookup/40_Lookup.prog"
  , "FormalRV/Audit/Vanilla/50_Shor.prog"
  , "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  , "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
  , "FormalRV/Arithmetic/ModMult/modmult.prog" ]

/-- Does this body contain any leaf the VALUE column can actually see?
⚠ `.call` denotes as the IDENTITY in BOTH `Circ.denote` and `QParamPPMAST.denote`, so a body made
of calls satisfies the agreement theorem by both sides being blind. -/
partial def hasVisibleLeaf : Circ → Bool
  | .X _ => true
  | .measure _ _ => true
  | .seq a b | .ite _ a b => hasVisibleLeaf a || hasVisibleLeaf b
  | .cif _ b | .embed _ b | .ctrl _ b => hasVisibleLeaf b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => hasVisibleLeaf b
  | _ => false

partial def callsOnly : Circ → Bool
  | .call _ _ _ => true
  | .skip => true
  | .seq a b | .ite _ a b => callsOnly a && callsOnly b
  | .cif _ b | .embed _ b | .ctrl _ b => callsOnly b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callsOnly b
  | _ => false

def main : IO Unit := do
  let mut gTot := 0; let mut gComp := 0; let mut gSafe := 0
  let mut gVis := 0; let mut gCalls := 0
  IO.println "  program          gadgets   COMPILE   basisSafe (the semantic theorem's fragment)"
  for path in allProgs do
    let src ← try SourceLoad.loadProg path catch _ => pure ""
    if src.isEmpty then continue
    match Exercise.Parser.parseFile src with
    | .error _ => IO.println s!"  PARSE FAILED {path}"
    | .ok pf =>
      let mut t := 0; let mut c := 0; let mut s := 0; let mut v := 0; let mut co := 0
      for g in pf.gadgets do
        t := t + 1
        if (Circ.toQParamPPMAST g.body).isSome then c := c + 1
        if Circ.basisSafe g.body then
          s := s + 1
          if hasVisibleLeaf g.body then v := v + 1
          if callsOnly g.body then co := co + 1
      gTot := gTot + t; gComp := gComp + c; gSafe := gSafe + s
      gVis := gVis + v; gCalls := gCalls + co
      let nm := ((path.splitOn "/").getLast!).replace ".prog" ""
      IO.println s!"  {nm}: {t} gadgets, {c} compile, {s} basisSafe ({v} with a visible leaf, {co} calls-only)"
  IO.println ""
  IO.println s!"TOTAL gadget bodies in the corpus : {gTot}"
  IO.println s!"  COMPILE (toQParamPPMAST = some) : {gComp}"
  IO.println s!"  basisSafe (covered by the ONLY  "
  IO.println s!"  end-to-end semantic theorem)    : {gSafe}"
  IO.println s!"    ...of those, containing a leaf"
  IO.println s!"    the value column can SEE       : {gVis}"
  IO.println s!"    ...of those, made ONLY of calls"
  IO.println s!"    (both sides denote identity)   : {gCalls}"
