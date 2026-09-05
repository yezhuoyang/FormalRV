/-
  **WHAT DOES THE SOUND STEP-OVER TEST COST, AND WHAT BUYS IT BACK?**

  `RotMerge.findPartner` used to step over a rotation whenever `PauliAlgebra.commutesS` said `true`.
  That `Bool` answers `true` for two syntactically distinct SYMBOLIC wire expressions — including
  when they denote the SAME wire, where the truth is that they ANTICOMMUTE.  `PauliAlgebra` §4
  carries the withdrawal in full; the short version is that `factorAnti` requires `a.qubit ==
  b.qubit` before it counts an anticommuting position, so splitting one wire into two REMOVES a
  position and the answer errs toward "commutes" — the direction `findPartner` spends on
  AUTHORISING a reorder.

  ⚠ THIS SCRIPT MEASURES THE PRICE OF REFUSING TO GUESS, on the same 9 `.prog` files and the same
  maximal-straight-line-run split `scripts/MeasureRotMerge.lean` uses, so the numbers are directly
  comparable with the 86-of-624 figure recorded in `c73eba8c`.

  ★ THREE COLUMNS, SIDE BY SIDE.  The old rule is re-implemented here (it no longer exists in the
  tree) precisely so the delta is OBSERVED rather than asserted:

      OLD              `commutesS`      — a Bool, and it guesses
      SOUND            `commutesDExact []`   — three-valued, refuses what it cannot decide
      SOUND+DISTINCT   `commutesDExact D`    — plus the run's OWN gate operand distinctness

  ★★ THE THIRD COLUMN IS THE SHIPPED EMITTER'S.  `D` is built with `Circ.runDistinct`, which states
  exactly `opsOK` — the hypothesis `DictBridge.bridge_CX` already takes and
  `bridge_CX_needs_distinct` shows the gate rule is FALSE without.  So it adds nothing the compiler
  did not already assume.

  ⚠ THE LEAF TABLE AND THE WITNESS ARE THE SHIPPED ONES (`Circ.runRots`, `Circ.runDistinct`), not
  copies — a second copy of the run/barrier split is how a measurement comes to agree with a bug.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Descent.CoherentPPM
import FormalRV.QParamPPM.RotMerge

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core
open FormalRV.QParamPPM
open FormalRV.QParamPPM.PauliAlgebra
open FormalRV.QParamPPM.RotMerge

/-! ## §1. THE WITHDRAWN RULE, RE-IMPLEMENTED.

⚠ `commutesS` where the shipped one now says `commutesDExact`.  Everything else is byte-for-byte the
shipped pass, including the fuel. -/

def findPartnerOld (r : RotSym) : List RotSym → Option (Bool × List RotSym)
  | [] => none
  | s :: t =>
      if s.axis == r.axis && s.exp == r.exp then some (s.neg, t)
      else if commutesS s.axis r.axis then
        (findPartnerOld r t).map (fun p => (p.1, s :: p.2))
      else none

def mergeAuxOld (d : Nat) : Nat → List RotSym → List RotSym
  | 0, rs => rs
  | _ + 1, [] => []
  | fuel + 1, r :: t =>
      if mergeableAt d r then
        match findPartnerOld r t with
        | some (n, t') =>
            if n == r.neg then
              (⟨r.neg, .lit (d - 1), r.axis⟩ : RotSym) :: mergeAuxOld d fuel t'
            else mergeAuxOld d fuel t'
        | none => r :: mergeAuxOld d fuel t
      else r :: mergeAuxOld d fuel t

def mergeCliffordsOld (rs : List RotSym) : List RotSym :=
  let p2 := mergeAuxOld 2 rs.length rs
  mergeAuxOld 1 p2.length p2

/-! ## §2. THE RUN SPLIT — the shipped leaf table, `MeasureRotMerge.lean`'s run walk. -/

partial def spine : Circ → List Circ
  | .seq a b => spine a ++ spine b
  | c => [c]

/-- Each maximal straight-line run, WITH the operand distinctness its own gate leaves declare. -/
partial def runsOf (c : Circ) : List (List RotSym × DistinctWires) :=
  let items := spine c
  let rec go (acc : List RotSym) (accD : DistinctWires) (cur : List Circ) :
      List (List RotSym × DistinctWires) :=
    match cur with
    | [] => if acc.isEmpty then [] else [(acc, accD)]
    | i :: rest =>
        match Circ.runRots i with
        | some rs => go (acc ++ rs) (accD ++ Circ.runDistinct i) rest
        | none =>
            let closed := if acc.isEmpty then [] else [(acc, accD)]
            let inner : List (List RotSym × DistinctWires) :=
              match i with
              | .cif _ b | .embed _ b | .ctrl _ b => runsOf b
              | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => runsOf b
              | .ite _ a b => runsOf a ++ runsOf b
              | _ => []
            closed ++ inner ++ go [] [] rest
  go [] [] items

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

def q4count (rs : List RotSym) : Nat :=
  (rs.filter (fun r => closedE r.exp && r.exp.eval [] [] == 2)).length

def paulis (rs : List RotSym) : Nat :=
  (rs.filter (fun r => closedE r.exp && r.exp.eval [] [] == 1)).length

/-- ⚠ THE T-TYPE COUNT MUST BE IDENTICAL IN ALL THREE COLUMNS — the merge is at depths 1 and 2, and
the corpus's Toffoli figures are pinned against three published papers. -/
def tcount (rs : List RotSym) : Nat :=
  (rs.filter (fun r => closedE r.exp && r.exp.eval [] [] == 3)).length

/-- Ordered axis pairs in a run on which the withdrawn rule GUESSED — it said "commutes" where the
three-valued rule (with the run's own witness) cannot decide. -/
def guessedPairs (rs : List RotSym) (d : DistinctWires) : Nat :=
  let axes := rs.map (·.axis)
  axes.foldl (fun acc a =>
    acc + (axes.filter (fun b => commutesS a b && !(commutesDExact d a b))).length) 0

def main : IO Unit := do
  let mut tb := 0; let mut taOld := 0; let mut taNew := 0; let mut taD := 0
  let mut pb := 0; let mut pOld := 0; let mut pNew := 0; let mut pD := 0
  let mut tOld := 0; let mut tNew := 0; let mut tD := 0; let mut tBefore := 0
  let mut runs := 0; let mut diffSound := 0; let mut diffDistinct := 0; let mut guessed := 0
  IO.println "  program        pi/4  before -> OLD(unsound) -> SOUND -> SOUND+DISTINCT"
  for path in allProgs do
    let src ← try SourceLoad.loadProg path catch _ => pure ""
    if src.isEmpty then IO.println s!"  LOAD FAILED  {path}"; continue
    match Exercise.Parser.parseFile src with
    | .error e => IO.println s!"  PARSE FAILED  {path}: {e}"
    | .ok pf =>
      let mut b := 0; let mut aO := 0; let mut aN := 0; let mut aD := 0; let mut dd := 0
      for g in pf.gadgets do
        for (run, dw) in runsOf g.body do
          runs := runs + 1
          let mo := mergeCliffordsOld run
          let mn := mergeCliffords [] run
          let md := mergeCliffords dw run
          if mo != mn then diffSound := diffSound + 1; dd := dd + 1
          if mo != md then diffDistinct := diffDistinct + 1
          guessed := guessed + guessedPairs run dw
          b := b + q4count run; aO := aO + q4count mo
          aN := aN + q4count mn;  aD := aD + q4count md
          pb := pb + paulis run;  pOld := pOld + paulis mo
          pNew := pNew + paulis mn; pD := pD + paulis md
          tBefore := tBefore + tcount run; tOld := tOld + tcount mo
          tNew := tNew + tcount mn; tD := tD + tcount md
      tb := tb + b; taOld := taOld + aO; taNew := taNew + aN; taD := taD + aD
      let nm := ((path.splitOn "/").getLast!).replace ".prog" ""
      IO.println s!"  {nm}: {b} -> {aO} -> {aN} -> {aD}   ({dd} runs differ)"
  IO.println ""
  IO.println s!"straight-line runs examined         : {runs}"
  IO.println s!"runs OLD vs SOUND differ            : {diffSound}"
  IO.println s!"runs OLD vs SOUND+DISTINCT differ   : {diffDistinct}   <- 0 means every merge the"
  IO.println s!"                                                          old rule made is justified"
  IO.println s!"                                                          by a SINGLE GATE's operands"
  IO.println s!"axis pairs the OLD rule GUESSED     : {guessed}"
  IO.println s!"pi/4 BEFORE                         : {tb}"
  IO.println s!"pi/4 AFTER, OLD (unsound)           : {taOld}   (removed {tb - taOld})"
  IO.println s!"pi/4 AFTER, SOUND (syntax only)     : {taNew}   (removed {tb - taNew})"
  IO.println s!"pi/4 AFTER, SOUND + DISTINCT        : {taD}   (removed {tb - taD})"
  IO.println s!"price of refusing to guess          : {taNew - taOld}"
  IO.println s!"bought back by gate-own distinctness: {taNew - taD}"
  IO.println s!"free Pauli frames  {pb} -> old {pOld} / sound {pNew} / +distinct {pD}"
  IO.println ""
  IO.println s!"T-TYPE (pi/8) rotations  before {tBefore} -> old {tOld} / sound {tNew} / +distinct {tD}"
  if tBefore == tOld && tOld == tNew && tNew == tD then
    IO.println "  ok  THE T-COUNT IS INVARIANT IN EVERY COLUMN -- no published Toffoli figure moves."
  else
    IO.println "  ** T-COUNT MOVED -- the merge reached depth 3.  STOP: three papers are pinned here."
