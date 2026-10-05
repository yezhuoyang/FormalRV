/-
  scripts/lean_checks/CheckMSlotSingleAssignment.lean — **IS THE PPM OUTCOME REGISTER SINGLE-ASSIGNMENT?**

      LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/CheckMSlotSingleAssignment.lean

  ⚠⚠⚠ THE OWNER'S CONVENTION (2026-08-24): classical bit indices are consecutive, LOCAL to the unit,
  start at 0, and **are NEVER REUSED** — single assignment.  PPM carries its own second such
  register (`m`).  Rule 3 is not stylistic: `Circ.toBaseCom`'s `.measure` arm implements a record
  write as an **X on the record wire**, i.e. an XOR into a slot presumed to start at `|0>`, so its
  own docstring states the precondition —

      "(ii) A SLOT IS WRITTEN AT MOST ONCE.  A second `measure _ -> c[k]` would XOR the second
       outcome onto the first and destroy both."

  ★ SO THIS SCRIPT ASKS THE ONE QUESTION THAT DECIDES WHETHER ANY SEMANTIC THEOREM OVER THE PPM
  CORPUS CAN BE TRUE: how many times is each `m` slot written, at a real parameter point?

  ⚠ `injectTRot` and `quarterRot` both write LITERAL slots — `m[0]`, `m[1]`, and for a T-injection
  `m[2..5]`.  Every instance in a program therefore targets the same slots, and every trip of an
  enclosing loop targets them again.  That is the same defect shape `Parser.checkFile` already
  refuses on the `c` register as `Err.recOriginsCollide` and `Err.recOriginLoopInvariant` — but
  nothing checks the `m` register, which is why it has gone unnoticed.
-/
import FormalRV.QParamSpecPPM.Surface.Spec
import FormalRV.QParamPPM.File
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.SourceSpecs

/-- ⚠ `mBase` is bound HIGH so an `m` slot cannot be confused with a `c` record: both evaluate into
one flat classical index space, and at `mBase = 0` they would alias and this measurement would be
meaningless. -/
def aenvHi : ArrEnv := [("mBase", fun _ => 100000)]

def envFor : VarEnv := [("n", 3), ("a", 5), ("dim", 8), ("k", 2), ("w", 2), ("m", 2)]

/-- Every classical index written by a measurement, in program order, `cond` bodies included. -/
partial def writes (acc : List Nat) : List Event → List Nat
  | []      => acc
  | e :: es =>
      match e with
      | .measP _ c => writes (c :: acc) es
      | .meas _ c  => writes (c :: acc) es
      | .cond _ b  => writes acc (b ++ es)
      | _          => writes acc es

def pad (s : String) (w : Nat) : String := s ++ String.ofList (List.replicate (w - s.length) ' ')

/-- Count duplicates: (total writes, distinct slots, worst multiplicity). -/
def census (ws : List Nat) : Nat × Nat × Nat :=
  let distinct := ws.eraseDups
  let worst := distinct.foldl (fun acc s => max acc (ws.countP (· == s))) 0
  (ws.length, distinct.length, worst)

def probe (nm : String) : IO (Nat × Nat) := do
  -- ⚠⚠ HARDCODED `PPM/Examples/` + `catch _ => pure ""` = A UNIT THAT SILENTLY SCORES NOTHING.
  --   The papers live under `Audit/<Paper>/` (`dstOf`); this addressed the old directory, so every
  --   paper row in this report was either an abandoned orphan or an empty string.
  let txt ← try FormalRV.ProgramSource.readText (← resolveQppm nm) catch _ => pure ""
  if txt.isEmpty then IO.println s!"  {pad nm 16} ⚠ UNREADABLE"; return (0, 0)
  match Parser.parseFile txt with
  | .error e => IO.println s!"  {pad nm 16} ⚠ REFUSED — {e.take 50}"; return (0, 0)
  | .ok f =>
    let evs := QParamPPMAST.eventsIn f.gadgets envFor aenvHi 0 f.prog
    let ws := writes [] evs
    let mws := ws.filter (· ≥ 100000)          -- the `m` register only
    let cws := ws.filter (· < 100000)          -- the source program's records
    let (mTot, mDis, mWorst) := census mws
    let (cTot, cDis, cWorst) := census cws
    let verdict := if mTot == mDis then "OK" else "⚠ REUSED"
    IO.println s!"  {pad nm 16} m: {pad s!"{mTot} writes" 12}{pad s!"{mDis} slots" 11}\
worst ×{pad (toString mWorst) 5}{pad verdict 10}| c: {cTot} writes, {cDis} slots, worst ×{cWorst}"
    return (mTot, mDis)

def main : IO Unit := do
  -- ⚠⚠ SELF-TEST.  A `writes` that returned [] would report every file as perfectly
  --   single-assignment.  It is shown counting, and counting THROUGH a `cond` body — where the
  --   T-injection's nested S-correction puts its two measurements.
  let probe1 : List Event := [.measP [⟨0, .z⟩] 7, .cond 0 [.measP [⟨1, .z⟩] 7], .frameP [⟨2, .z⟩]]
  let w := writes [] probe1
  if w.length != 2 then
    IO.println s!"[self-test] ⚠ FAILED — saw {w.length} writes, want 2"; return
  let (t, d, wo) := census w
  if t != 2 || d != 1 || wo != 2 then
    IO.println s!"[self-test] ⚠ FAILED — census {t}/{d}/×{wo}, want 2/1/×2"; return
  IO.println "[self-test] `writes` counts through `cond`, and `census` sees a slot written twice: OK"
  IO.println ""
  IO.println "⚠ `mBase` bound to 100000 so an `m` slot cannot alias a `c` record — at mBase = 0"
  IO.println "  the two registers share one index space and this measurement would be meaningless."
  IO.println ""
  let mut tot := 0
  let mut dis := 0
  -- ⚠ WAS A HAND-WRITTEN SUBSET; `corpusUnits` is the one list every gate reads.
  for nm in corpusUnits do
    let (a, b) ← probe nm
    tot := tot + a; dis := dis + b
  IO.println ""
  IO.println s!"TOTAL over the files that lower: {tot} `m` writes into {dis} distinct slots."
  IO.println ""
  IO.println "⇒ WHAT THIS MEANS, IF `worst ×N` IS ABOVE 1:"
  IO.println "  * `Circ.toBaseCom` writes a record as an XOR into a slot presumed |0>, so the"
  IO.println "    SECOND write to a slot CANCELS the first.  Every `when m[k]` after it then reads"
  IO.println "    a parity of outcomes rather than an outcome."
  IO.println "  * The owner's convention (single assignment) says the CODE is wrong where it"
  IO.println "    disagrees — this is not a proof-side hypothesis to add."
  IO.println "  * `Parser.checkFile` refuses exactly this on the `c` register"
  IO.println "    (`Err.recOriginsCollide`, `Err.recOriginLoopInvariant`).  NOTHING checks `m`."
  IO.println "  ⚠ AND IT IS NOT NEW: `injectTRot` has always written literal m[0], m[1].  The π/4"
  IO.println "    repair MULTIPLIED it — a Clifford now writes two slots where it used to write"
  IO.println "    none — so the count above is far larger than it was, on the same defect."
