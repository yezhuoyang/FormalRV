/-
  scripts/ProbeOneGadgetEndToEnd.lean — **CAN ONE UNIT'S `hLower` BE DISCHARGED BY `rfl`?**

      LEAN_NUM_THREADS=4 lake env lean --run scripts/ProbeOneGadgetEndToEnd.lean

  `CompilerCorrect.ppmSpecSat_of_resourceLocal` needs, per unit:

      ppmDenote … p = some Cp   ∧   src.toBaseCom … = some Cs   ∧   ∀ ρ, c_eval Cp ρ = J (c_eval Cs ρ)

  ★ FOR A PURE-FRAME UNIT `J` IS THE IDENTITY (nothing is measured, no resource wire consumed), so
  the third conjunct is `c_eval Cp = c_eval Cs` — and if `toCircFresh` returns a circuit EQUAL to
  the `.prog` gadget's own body, the whole thing collapses to `rfl` and the unit is discharged
  end to end with no new physics.

  ⇒ THIS PROBE ASKS EXACTLY THAT, BEFORE ANY LEAN IS WRITTEN: for each pure-frame unit, is
  `toCircFresh (the .qppm body)` equal to `the .prog body`?  A `false` here means the milestone
  needs the channel argument after all; a `true` means it needs only `rfl`.
-/
import FormalRV.QParamSpecPPM.DJTransport
import FormalRV.QParamSpecPPM.SourceSpecs
import FormalRV.QParamPPM.File
import FormalRV.QParamPPM.ToCirc

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.SourceSpecs

/-- The pure-frame units `ProbeExactFragment` found, with the file each lives in. -/
def targets : List (String × String) :=
  [ ("cuccaro",       "ccPrepareConstRead")
  , ("modmult",       "ccPrepareConstRead")
  , ("60_GE2021",     "cPrepConst")
  , ("60_GE2021",     "holdCtrl")
  , ("70_Gidney2025", "prepConst")
  , ("80_CainXu2026", "qclaNotB")
  , ("80_CainXu2026", "cPrepConst") ]

def check (nm unit : String) : IO Unit := do
  let progPath ← resolveProg nm
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg progPath
  let qppmTxt ← IO.FS.readFile (← resolveQppm nm)
  match Exercise.Parser.parseFile src, Parser.parseFile qppmTxt with
  | .error e, _ => IO.println s!"  ⚠ {nm}/{unit}: .prog REFUSED — {e.take 60}"
  | _, .error e => IO.println s!"  ⚠ {nm}/{unit}: .qppm REFUSED — {e.take 60}"
  | .ok pf, .ok qf =>
    match pf.gadgets.find? (fun g => g.name == unit), qf.gadgets.find? (fun g => g.name == unit) with
    | none, _ => IO.println s!"  ⚠ {nm}/{unit}: no such gadget in the .prog"
    | _, none => IO.println s!"  ⚠ {nm}/{unit}: no such gadget in the .qppm"
    | some pg, some qg =>
      match toCircFresh (.lit 0) (.lit 0) (.lit 0) qg.body with
      | none => IO.println s!"  ✗ {nm}/{unit}: `toCircFresh` REFUSED the compiled body"
      | some c =>
        -- ⚠ COMPARE UNDER `nSeq`, the right-nested normal form the parser and the compiler are
        --   already compared under elsewhere: `Circ.seq` association is the one difference no
        --   printer/parser pair can recover, and it is NOT a semantic difference.
        let a := Exercise.Parser.nSeq c
        let b := Exercise.Parser.nSeq pg.body
        if a == b then
          IO.println s!"  ✅ {nm}/{unit}: toCircFresh(.qppm body) == .prog body  ⇒ `hLower` is `rfl`"
        else
          -- ★ THE PREFIXES ARE LONG AND IDENTICAL, so print a WINDOW AT THE FIRST DIVERGENCE
          --   rather than the head of each term — the head says nothing.
          let sa := (toString (repr a)).replace "FormalRV.Shor.Program.GateLang." ""
          let sb := (toString (repr b)).replace "FormalRV.Shor.Program.GateLang." ""
          let la := sa.toList
          let lb := sb.toList
          let rec firstDiff (i : Nat) : List Char → List Char → Nat
            | x :: xs, y :: ys => if x == y then firstDiff (i+1) xs ys else i
            | _, _ => i
          let d := firstDiff 0 la lb
          let lo := if d > 60 then d - 60 else 0
          IO.println s!"  ✗ {nm}/{unit}: circuits DIFFER at char {d}"
          IO.println s!"      .qppm …{String.mk ((la.drop lo).take 170)}"
          IO.println s!"      .prog …{String.mk ((lb.drop lo).take 170)}"

def main : IO Unit := do
  IO.println "── IS `hLower` AN `rfl` FOR A PURE-FRAME UNIT? ──"
  for (nm, unit) in targets do
    try check nm unit
    catch e => IO.println s!"  ⚠ {nm}/{unit}: {e}"
