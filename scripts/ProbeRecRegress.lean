/-
  scripts/ProbeRecRegress.lean — FULL-CORPUS REGRESSION FLOOR for the classical-register clause.

  Prints, per file: the `parseFile` verdict, the `checkFile` verdict, the gadget count, the
  program count, and a HASH of the fully-resolved `ProgFile` term.  The hash is what makes
  "parses to the SAME term" checkable: `repr` of the resolved file covers every gadget body,
  every program body, every spec and every define.

  ⚠ Run BEFORE the edit, save the output, run AFTER, diff.  `git stash` is not safe in this
  worktree — other sessions share it.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.Shor.Program.GateLang
open Exercise.Parser
open FormalRV.QParamSpec.Core (normE)

namespace ProbeRecRegress

/-- ⚠ THE PATHS IN THE BRIEF WERE STALE FOR TWO ENTRIES.  `cuccaro.prog` lives under
    `Cuccaro/`, `gidney.prog` under `RippleCarryAdder/` — `git ls-files "*.prog"`, not memory. -/
def files : List String :=
  [ "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog"
  , "FormalRV/QParamSpec/Corpus/DJ/10_DJ.prog"
  , "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog"
  , "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog"
  , "FormalRV/QParamSpec/Corpus/Lookup/40_Lookup.prog"
  , "FormalRV/QParamSpec/Corpus/Shor/50_Shor.prog"
  , "FormalRV/Arithmetic/Cuccaro/cuccaro.prog"
  , "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog"
  , "FormalRV/Arithmetic/ModMult/modmult.prog"
  , "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog"
  -- ★ two more that parse today and are NOT in the brief's eight — a regression floor is worth
  --   more the wider it is.
  , "FormalRV/Arithmetic/ObliviousRunwayAdder/runway.prog"
  , "Exercise/programs/Shor.prog"
  -- ★ THE TWO PAPER FILES.  They do NOT parse today; they are listed so the report shows
  --   whether the change moved them, and a REGRESSION on them is impossible by construction.
  , "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  , "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
  ]

def report (path : String) : IO Unit := do
  -- ⚠ `loadProg`, NOT `IO.FS.readFile`: half the corpus opens with `use ../…`, and a bare read
  --   makes every one of them a fake "parseFile REFUSED".
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg path
  match parseFile src with
  | .error e => IO.println s!"{path} | parseFile REFUSED | {e}"
  | .ok f0 =>
      let f := resolveRecArgs f0
      let h := (toString (repr f)).hash
      match checkFile f with
      | .error e =>
          IO.println s!"{path} | REFUSED | g={f.gadgets.length} p={f.programs.length} \
                        s={f.specs.length} hash={h} | {e.pretty}"
      | .ok r =>
          IO.println s!"{path} | ACCEPTED | g={f.gadgets.length} p={f.programs.length} \
                        s={f.specs.length} hash={h} | dec={r.decided} obl={r.obligations.length} \
                        placed={r.placed} atId={r.atIdentity} blocks={r.blocks}"

/-! ## §2 ★★★★★★ THE DIFFERENTIAL — OLD CLAUSE (1b) vs NEW, ON EVERY UNIT OF EVERY FILE.

⚠⚠ A FILE-LEVEL `checkFile` DIFF IS NOT ENOUGH, and believing it would be the
`verify-on-every-rail-the-edit-touches` defect again: `checkFile` throws on the FIRST refusal, so
the file verdict depends on clause (1b) only for the units it reaches.  A change that silently
flipped (1b) on a unit BEHIND an earlier refusal would show a byte-identical file report.

So the pre-change traversal is transcribed here VERBATIM (from `git show HEAD:…Parser.lean`,
lines 1782-1795) and both are run on every unit.  Every disagreement is printed with its
direction.  The acceptance rule: on a file that parses TODAY, `OLD refuses` ⇒ `NEW refuses`, at the
same slot — anything else is a regression, not a discovery. -/

/-- The clause-(1b) read walk EXACTLY as it stood before this change.  ⚠ Do not "improve" it —
    its whole value is being a frozen copy of the thing being replaced. -/
partial def firstUnwrittenReadOLD (wr : List GExpr) : Circ → Option GExpr
  | .measure _ _ => none
  | .cif c b => if wr.contains c then firstUnwrittenReadOLD wr b else some c
  | .seq a b =>
      match firstUnwrittenReadOLD wr a with
      | some e => some e
      | none   => firstUnwrittenReadOLD (wr ++ recWrites a) b
  | .ite _ a b =>
      match firstUnwrittenReadOLD wr a with
      | some e => some e
      | none   => firstUnwrittenReadOLD wr b
  | .ctrl _ b | .embed _ b => firstUnwrittenReadOLD wr b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b =>
      firstUnwrittenReadOLD (wr ++ recWrites b) b
  | _ => none

def verd : Option GExpr → String
  | none   => "ok"
  | some e => s!"REFUSED c[{e.pretty}]"

def differential (path : String) : IO (Nat × Nat) := do
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg path
  match parseFile src with
  | .error _ => return (0, 0)
  | .ok f0 =>
      let f := resolveRecArgs f0
      let rb := recBaseTable f.gadgets
      let ct := calleeTable f.gadgets rb
      let isCons := consumerTable ct rb f.gadgets
      let units : List (String × Circ × RecWritten) :=
        (f.gadgets.map (fun d => (d.name, d.body, consumerSeed ct rb d)))
        ++ f.programs.map (fun d => (d.name, d.body, ({} : RecWritten)))
      let mut diffs := 0
      for (nm, body, seed) in units do
        let o := firstUnwrittenReadOLD [] body
        let n := firstUnwrittenReadX ct isCons seed body
        if verd o != verd n then
          diffs := diffs + 1
          let cons := if (isCons.find? (fun q => q.1 == nm)).isSome then "  [CONSUMER]" else ""
          IO.println s!"    Δ {nm}{cons}: OLD {verd o}  →  NEW {verd n}"
      return (units.length, diffs)

end ProbeRecRegress

def main : IO Unit := do
  IO.println "═══════ §1 FULL-FILE REGRESSION (parse verdict + resolved-term hash) ═══════"
  for p in ProbeRecRegress.files do
    try ProbeRecRegress.report p
    catch e => IO.println s!"{p} | EXCEPTION | {e}"
  IO.println "\n═══════ §2 PER-UNIT DIFFERENTIAL — OLD clause (1b) vs NEW ═══════"
  for p in ProbeRecRegress.files do
    try
      let (n, d) ← ProbeRecRegress.differential p
      IO.println s!"  {p}: {n} units, {d} differ"
    catch e => IO.println s!"  {p} | EXCEPTION | {e}"
