/-
  MEASURE WHAT THE CLIFFORD MERGE ACTUALLY REMOVES.

  ⚠⚠ THIS MEASURED THE PASS **BEFORE** IT WAS WIRED IN, AND BEFORE THE SOUNDNESS FIX.  Its headline
  86-of-624 was obtained with the withdrawn `commutesS` step-over (`PauliAlgebra` §4).  It now passes
  the run's OWN gate-operand distinctness — `Circ.runDistinct`, i.e. `DictBridge.bridge_CX`'s own
  hypothesis — which reproduces the same 86 SOUNDLY.
  ★ `scripts/MeasureRotMergeSoundness.lean` is the three-column version that shows the delta; this
  file is kept for the CEILING analysis, which that one does not do.

  For every gadget body in
  every `.prog`, split the body into MAXIMAL STRAIGHT-LINE RUNS of unitary leaves, take the
  rotation stream of each run, and compare its length before and after the merge.

  ⚠ RUNS, NOT WHOLE BODIES.  The pass may only reorder within a straight-line run — it must not
  move a rotation across a loop header, a conditional, a measurement or a gadget call.  Measuring
  whole bodies would report a number the pass cannot deliver.

  ★ The π/4 count is what turns into gadgets downstream (`quarterRot`: a `|Y+⟩` preparation, two
  measurements and two conditional corrections).  A π/4 that becomes a Pauli becomes a `frameP`,
  which costs nothing at all.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Descent.CoherentPPM
import FormalRV.QParamPPM.RotMerge

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core
open FormalRV.QParamPPM
open FormalRV.QParamPPM.RotMerge
open FormalRV.QParamPPM.PauliAlgebra

/-- The rotation stream of ONE leaf, or `none` if the leaf is not a unitary the compiler expands. -/
-- ⚠ THE LEAF TABLE IS THE SHIPPED `Circ.runRots`, NOT A COPY.  A second copy of the run/barrier
--   split is how a measurement comes to agree with a bug.
abbrev leafRots : Circ → Option (List RotSym) := Circ.runRots

/-- Every gate-operand distinctness a body declares — the witness the merge is entitled to. -/
partial def bodyDistinct : Circ → PauliAlgebra.DistinctWires
  | .seq a b | .ite _ a b => bodyDistinct a ++ bodyDistinct b
  | .cif _ b | .embed _ b | .ctrl _ b => bodyDistinct b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => bodyDistinct b
  | c => Circ.runDistinct c

/-- Flatten a `seq` spine; everything else is one item. -/
partial def spine : Circ → List Circ
  | .seq a b => spine a ++ spine b
  | c => [c]

/-- Every maximal straight-line run of unitary leaves, anywhere in the body — including inside
loop and conditional bodies, each of which starts a FRESH run. -/
partial def runsOf (c : Circ) : List (List RotSym) :=
  let items := spine c
  let rec go (acc : List RotSym) (cur : List Circ) : List (List RotSym) :=
    match cur with
    | [] => if acc.isEmpty then [] else [acc]
    | i :: rest =>
        match leafRots i with
        | some rs => go (acc ++ rs) rest
        | none =>
            let closed := if acc.isEmpty then [] else [acc]
            let inner : List (List RotSym) :=
              match i with
              | .cif _ b | .embed _ b | .ctrl _ b => runsOf b
              | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => runsOf b
              | .ite _ a b => runsOf a ++ runsOf b
              | _ => []
            closed ++ inner ++ go [] rest
  go [] items

/-- **THE CEILING.**  Every rotation in the body as ONE run, structure boundaries ignored.

⚠ THIS IS NOT ACHIEVABLE — it is an UPPER BOUND on what crossing loop and conditional boundaries
could ever unlock, and it deliberately over-counts: it concatenates a loop body ONCE (a symbolic
bound cannot be unrolled), and it lets a rotation merge across a `when` whose branch may not run.
Its only purpose is to price the surface change BEFORE making it. -/
partial def flatRots : Circ → List RotSym
  | .seq a b => flatRots a ++ flatRots b
  | .cif _ b | .embed _ b | .ctrl _ b => flatRots b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => flatRots b
  | .ite _ a b => flatRots a ++ flatRots b
  | c => (leafRots c).getD []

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

/-- π/4 rotations in a stream. -/
def q4count (rs : List RotSym) : Nat :=
  (rs.filter (fun r => closedE r.exp && r.exp.eval [] [] == 2)).length

/-- Pauli (free) rotations in a stream. -/
def paulis (rs : List RotSym) : Nat :=
  (rs.filter (fun r => closedE r.exp && r.exp.eval [] [] == 1)).length

def main : IO Unit := do
  let mut tb := 0; let mut ta := 0; let mut tf := 0; let mut pb := 0; let mut pa := 0; let mut runs := 0
  for path in allProgs do
    let src ← try SourceLoad.loadProg path catch _ => pure ""
    if src.isEmpty then continue
    match Exercise.Parser.parseFile src with
    | .error _ => IO.println s!"  PARSE FAILED  {path}"
    | .ok pf =>
      let mut b := 0; let mut a := 0; let mut fa := 0
      for g in pf.gadgets do
        for run in runsOf g.body do
          runs := runs + 1
          let m := mergeCliffords (bodyDistinct g.body) run
          b := b + q4count run;  a := a + q4count m
          pb := pb + paulis run; pa := pa + paulis m
        -- the ceiling, on the same body with boundaries removed
        fa := fa + q4count (mergeCliffords (bodyDistinct g.body) (flatRots g.body))
      tb := tb + b; ta := ta + a; tf := tf + fa
      let nm := ((path.splitOn "/").getLast!).replace ".prog" ""
      IO.println s!"  {nm}: pi/4 {b} -> {a}   (ceiling {fa})"
  IO.println ""
  IO.println s!"straight-line runs examined : {runs}"
  IO.println s!"pi/4 rotations  BEFORE      : {tb}"
  IO.println s!"pi/4 rotations  AFTER       : {ta}"
  IO.println s!"pi/4 REMOVED                : {tb - ta}"
  IO.println s!"free Pauli frames  {pb} -> {pa}"
  IO.println ""
  IO.println s!"CEILING if every structure boundary were crossable : {tf}"
  IO.println s!"  extra pi/4 that boundary-crossing could remove   : {ta - tf}"
