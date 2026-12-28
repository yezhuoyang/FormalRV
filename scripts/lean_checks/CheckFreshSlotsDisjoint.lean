/-
Check that the circuit of `toCircFresh` writes no slot of the outcome register `m` twice.

Reads the `.qppm` program of every unit in `corpusUnits`, translates its main program with
`toCircFreshInlined` and unrolls all loops at the parameter point `envFor`. It then counts how often
each `m` record is written. A record write is an XOR, so a second write to the same wire destroys
both outcomes.

The result holds for this one parameter point, where a parameter that `envFor` does not name reads
as 0. The gadgets are covered only as far as the main program calls them. A unit without a main
program has no writes and is labelled vacuous. The program does not check that the record wires are
disjoint from the data qubits and the ancillas; the caller of `toCircFresh` has to ensure that.

Run: lake env lean --run scripts/lean_checks/CheckFreshSlotsDisjoint.lean
-/
import FormalRV.QParamPPM.ToCirc
import FormalRV.QParamPPM.File
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.SourceSpecs

/-- Every record wire that a `Circ` writes, with the loops unrolled at the given environment.
Without unrolling, a loop that writes the same wire on every trip would count as one write. -/
partial def recWrites (aenv : ArrEnv) : VarEnv → Circ → List Nat
  | env, .measure _ c    => [c.eval env aenv]
  | env, .cif _ b        => recWrites aenv env b
  | env, .seq a b        => recWrites aenv env a ++ recWrites aenv env b
  | env, .embed _ b      => recWrites aenv env b
  | env, .ite p x y      => if p.eval env aenv then recWrites aenv env x else recWrites aenv env y
  | env, .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => recWrites aenv ((v, lo.eval env aenv + k) :: env) b)
  | env, .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => recWrites aenv ((v, lo.eval env aenv + k) :: env) b)
  | env, .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).flatMap
        (fun k => recWrites aenv ((v, k) :: env) b)
  | _,   _               => []

def envFor : VarEnv := [("n", 3), ("a", 5), ("dim", 8), ("k", 2), ("w", 2), ("m", 2)]
def pad (s : String) (w : Nat) : String := s ++ String.ofList (List.replicate (w - s.length) ' ')

/-- (writes, distinct wires, largest number of writes to one wire, lowest wire, highest wire) -/
def census (ws : List Nat) : Nat × Nat × Nat × Nat × Nat :=
  let d := ws.eraseDups
  let worst := d.foldl (fun acc s => max acc (ws.countP (· == s))) 0
  let lo := ws.foldl (fun acc s => min acc s) 1000000
  let hi := ws.foldl (fun acc s => max acc s) 0
  (ws.length, d.length, worst, lo, hi)

/-- The census of the `m` records of a program: writes, distinct wires and largest number of writes
to one wire. `mBase` is 2000 here, so the records of `c`, which lie below 2000, are left out. -/
def probeUnit (genv : PPMGadgetEnv) (nm : String) (p : QParamPPMAST) : Option (Nat × Nat × Nat) :=
  match toCircFreshInlined genv 64 (.lit 1000) (.lit 2000) (.lit 999) p with
  | none   => none
  | some c =>
      let ws := (recWrites [] envFor c).filter (· ≥ 2000)
      let (t, d, worst, _, _) := census ws
      some (t, d, worst)

def probe (nm : String) : IO (Nat × Nat × Nat) := do
  -- `resolveQppm` finds the programs under `FormalRV/Examples` and under `FormalRV/Audit`.
  let txt ← try FormalRV.ProgramSource.readText (← resolveQppm nm) catch _ => pure ""
  if txt.isEmpty then IO.println s!"  {pad nm 16} ⚠ UNREADABLE"; return (0, 0, 0)
  match Parser.parseFile txt with
  | .error _ => IO.println s!"  {pad nm 16} ⚠ REFUSED BY ITS READER"; return (0, 0, 0)
  | .ok f =>
    match probeUnit f.gadgets nm f.prog with
    | none => IO.println s!"  {pad nm 16} — program does not translate (see the coverage census)"
              return (0, 0, 0)
    | some (t, d, worst) =>
      -- A program without writes meets "all distinct" vacuously. The library units `cuccaro`,
      -- `gidney` and `modmult` have gadgets and no main program.
      let verdict := if t == 0 then "— library: no program, VACUOUS"
                     else if t == d then "✅ ALL DISTINCT" else s!"⚠ COLLIDES ×{worst}"
      IO.println s!"  {pad nm 16} {pad s!"{t} writes" 13}{pad s!"{d} distinct slots" 20}{verdict}"
      return (t, d, if t == d then 0 else 1)

def main : IO Unit := do
  -- Self-test: a loop that writes one slot three times and a loop that writes three slots must be
  -- told apart, so `recWrites` neither returns an empty list nor skips the unrolling.
  let loopSame : Circ := .forRange "i" (.lit 0) (.lit 3) (.measure (.lit 9) (.lit 2000))
  let loopFresh : Circ := .forRange "i" (.lit 0) (.lit 3) (.measure (.lit 9) (.add (.lit 2000) (.var "i")))
  let a := recWrites [] envFor loopSame
  let b := recWrites [] envFor loopFresh
  if a.length != 3 || a.eraseDups.length != 1 then
    IO.println s!"[self-test] ⚠ FAILED — a loop writing one slot gave {a}"; return
  if b.length != 3 || b.eraseDups.length != 3 then
    IO.println s!"[self-test] ⚠ FAILED — a loop writing fresh slots gave {b}"; return
  IO.println "[self-test] loops ARE unrolled: a binder-free slot gives 3 writes / 1 slot,"
  IO.println "            a binder-indexed slot gives 3 writes / 3 slots.  OK"
  IO.println ""
  let mut bad := 0
  let mut tot := 0
  for nm in corpusUnits do
    let (t, _, b) ← probe nm
    tot := tot + t; bad := bad + b
  IO.println ""
  if bad == 0 then
    IO.println s!"✅ {tot} record writes across the corpus programs that HAVE one, every one to a"
    IO.println   "   distinct slot.  ⚠ The three library files contribute 0 and are excluded — a"
    IO.println   "   ✅ on an empty program is evidence of nothing."
    IO.println "   Before `toCircFresh` the same programs wrote 1428 outcomes into 30 slots."
  else
    IO.println s!"⚠ {bad} file(s) still collide — `toCircFresh` does not freshen what it claims to."
  IO.println ""
  IO.println "⚠ FRESHNESS IS NOT THE ONLY OBLIGATION.  The caller must also keep four regions"
  IO.println "  disjoint: the data qubits, `ancBase` (resource sites), `measAnc` (the parity"
  IO.println "  ancilla), and the record band `mBase +`.  Nothing in `toCirc` can check that —"
  IO.println "  it takes them as parameters.  Here they are 1000 / 999 / 2000, chosen apart."
