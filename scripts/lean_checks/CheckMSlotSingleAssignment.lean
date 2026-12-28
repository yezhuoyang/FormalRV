/-
Count how often a `.qppm` program writes each slot of its outcome register `m`.

Reads the `.qppm` program of every unit in `corpusUnits`, lowers its main program to events with
`eventsIn` at the parameter point `envFor`, and prints the number of writes, the number of distinct
slots and the largest number of writes to one slot, for `m` and for the source records `c`.

Reuse of `m` slots is expected in these programs, because `injectTRot` and `quarterRot` write
literal slots. `Circ.toBaseCom` implements a record write as an XOR, so a circuit needs one slot per
write. `toCircFresh` provides that, and `CheckFreshSlotsDisjoint.lean` checks its result.

The counts hold for one parameter point. `eventsIn` gives no event for `.parityC`, `.condNot`,
`.ppmRot`, `.prepMagic` and `.prepAutoCcz`, so writes inside a `.condNot` are not counted.

Run: lake env lean --run scripts/lean_checks/CheckMSlotSingleAssignment.lean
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

/-- `mBase` lies far above the source records. `eventsIn` puts `m` and `c` into one index space, and
at `mBase = 0` an `m` slot and a `c` record could have the same index. -/
def aenvHi : ArrEnv := [("mBase", fun _ => 100000)]

def envFor : VarEnv := [("n", 3), ("a", 5), ("dim", 8), ("k", 2), ("w", 2), ("m", 2)]

/-- Every classical index that a measurement writes, with those in `cond` bodies. -/
partial def writes (acc : List Nat) : List Event → List Nat
  | []      => acc
  | e :: es =>
      match e with
      | .measP _ c => writes (c :: acc) es
      | .meas _ c  => writes (c :: acc) es
      | .cond _ b  => writes acc (b ++ es)
      | _          => writes acc es

def pad (s : String) (w : Nat) : String := s ++ String.ofList (List.replicate (w - s.length) ' ')

/-- (writes, distinct slots, largest number of writes to one slot) -/
def census (ws : List Nat) : Nat × Nat × Nat :=
  let distinct := ws.eraseDups
  let worst := distinct.foldl (fun acc s => max acc (ws.countP (· == s))) 0
  (ws.length, distinct.length, worst)

def probe (nm : String) : IO (Nat × Nat) := do
  -- `resolveQppm` finds the programs under `FormalRV/Examples` and under `FormalRV/Audit`.
  let txt ← try FormalRV.ProgramSource.readText (← resolveQppm nm) catch _ => pure ""
  if txt.isEmpty then IO.println s!"  {pad nm 16} ⚠ UNREADABLE"; return (0, 0)
  match Parser.parseFile txt with
  | .error e => IO.println s!"  {pad nm 16} ⚠ REFUSED — {e.take 50}"; return (0, 0)
  | .ok f =>
    let evs := QParamPPMAST.eventsIn f.gadgets envFor aenvHi 0 f.prog
    let ws := writes [] evs
    let mws := ws.filter (· ≥ 100000)          -- the `m` register
    let cws := ws.filter (· < 100000)          -- the source records `c`
    let (mTot, mDis, mWorst) := census mws
    let (cTot, cDis, cWorst) := census cws
    let verdict := if mTot == mDis then "OK" else "⚠ REUSED"
    IO.println s!"  {pad nm 16} m: {pad s!"{mTot} writes" 12}{pad s!"{mDis} slots" 11}\
worst ×{pad (toString mWorst) 5}{pad verdict 10}| c: {cTot} writes, {cDis} slots, worst ×{cWorst}"
    return (mTot, mDis)

def main : IO Unit := do
  -- Self-test: `writes` must count a write inside a `cond` body, where a T-injection has the
  -- measurements of its S-correction, and `census` must see that a slot is written twice.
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
  IO.println "  * `injectTRot` and `quarterRot` write literal slots (m[0], m[1], and m[2..5] for a"
  IO.println "    T-injection), so every instance and every loop trip targets the same slots; the"
  IO.println "    count above includes each of those writes."
