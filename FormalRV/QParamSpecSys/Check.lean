/-
  FormalRV.QParamSpecSys.Check
  ────────────────────────────
  **`#sys_resource "…/f.sysprog"` — RUN THE SYSTEM-LEVEL OBLIGATION AT BUILD TIME.**

  Why a command rather than a `#guard` over a bound term: `sys_def` reflects a listing through
  `ToExpr`, and the two largest shipped listings (`60_GE2021`, 9,350 instructions;
  `70_Gidney2025`, 5,170) overflow the elaborator's stack as terms.  They are exactly the listings
  whose resource figures matter most.  This command streams instead — it parses, counts, checks and
  stores nothing — so the obligation runs on the whole corpus rather than on the part that fits.

  ⚠ IT REFUSES.  A declared key that disagrees with the count is an elaboration error, not a
  warning.  `Pins.lean` carries the negative control proving that.

  ⚠⚠ IT ALSO REPORTS THE WITNESSES.  A listing can satisfy every invariant by exercising none of
  them, and on the shipped corpus most of them do exactly that.  The log line prints
  `magic/adaptive/bands/loops` beside the verdict so a green build cannot be read as a strong claim
  when it is a vacuous one.
-/
import FormalRV.QParamSpecSys.Spec
import Lean.Elab.Command

namespace FormalRV.QParamSpecSys

open Lean Lean.Elab FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser

/-- `#sys_resource "…/f.sysprog"` — parse it, count it, and hold its `resource` line to the count.
Reports the counted line so a listing's declaration can be DERIVED from its own parse.

⚠ A PARAMETRIC LISTING CANNOT BE PRICED WITHOUT A PARAMETER POINT, and pretending otherwise is
how `for r in 0 ..< R` came to be scored at `span = 0`.  The optional `with R=3, …` clause supplies
one EXPLICITLY; without it every variable is 0 and `hasFreeIndex` refuses the file outright. -/
syntax (name := sysResource) "#sys_resource " str (" with " ident " = " num)? : command

open Lean.Elab.Command in
@[command_elab sysResource]
def elabSysResource : CommandElab := fun stx => do
  match stx with
  | `(#sys_resource $path:str $[with $v:ident = $n:num]?) => do
      let p := path.getString
      -- ★ THE PARAMETER POINT, from the command itself.
      let binds : List (String × Nat) :=
        match v, n with
        | some vi, some ni => [(vi.getId.toString, ni.getNat)]
        | _, _ => []
      let env : String → Nat := fun s => (binds.find? (fun q => q.1 == s)).map Prod.snd |>.getD 0
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      match Parser.parseFile src with
      | .error e => throwError s!"#sys_resource: {p} REFUSED — {e}"
      | .ok f =>
        let v := verdictOf f env
        let rs := parseResource src
        -- ⚠ THE CONTROL FOR `litEnv`.  Every number below is computed with every variable at 0; if
        --   the listing carried a free index that would be silently wrong, so it is checked.
        if hasFreeIndex f.body && binds.isEmpty then
          throwError s!"#sys_resource: {p} contains a FREE INDEX — `litEnv` would misprice it"
        -- (1) The declared keys must match the count.
        if !specSysCostOK f.body rs then
          let bad := (countedKeys f.body).filterMap (fun kv =>
            match declared rs kv.1 with
            | some dv => if dv == kv.2 then none else some s!"{kv.1}: declared {dv}, counted {kv.2}"
            | none => none)
          throwError s!"#sys_resource: {p} MISSTATES its resource — {String.intercalate "; " bad}"
        -- (2) The system invariants.
        if !v.monotone then throwError s!"#sys_resource: {p} start times run BACKWARDS"
        if !v.serial then throwError s!"#sys_resource: {p} has OVERLAPPING consecutive windows"
        -- ⚠ ON A SERIAL LISTING THIS IS IMPLIED BY `serial` AND SO IS NOT INDEPENDENTLY EXERCISED:
        --   if no two consecutive windows overlap at all, no two can share a site.  It is checked
        --   anyway because it is the invariant that survives when the listing stops being serial,
        --   which is the whole point of the parallel-PPM work.
        if !v.exclusive then throwError s!"#sys_resource: {p} holds one SITE in two windows at once"
        if !v.magicOK then
          throwError s!"#sys_resource: {p} draws {v.cost.magic} magic states, supply allows fewer"
        if !v.reaction then throwError s!"#sys_resource: {p} violates the REACTION budget"
        else
          let keys := resourceKeysPresent rs
          let declaredNote :=
            if keys.isEmpty then "⚠ DECLARES NOTHING (vacuous)"
            else s!"{keys.length}/{keyNames.length} keys checked"
          -- ⚠⚠ THE CROSS-LAYER DIVERGENCE, SURFACED RATHER THAN ABSORBED.  The header records what
          --   the PPM program the listing was compiled from needed.  When the listing schedules
          --   fewer magic states than that, `magic: 0` is a true statement about an INCOMPLETE
          --   schedule, and `magicSupplyOK` is satisfied by having nothing to supply.
          let magicNote :=
            match f.header.claimedMagic with
            | some c =>
              if c == v.cost.magic then s!"magic: header {c} = scheduled {v.cost.magic} ✓"
              else s!"⚠⚠ MAGIC UNSCHEDULED: header claims {c}, listing schedules \
                     {v.cost.magic} — magicSupplyOK is VACUOUS here"
            | none => "⚠ header states no magic claim"
          -- ★★ THE LEVEL, REPORTED ON EVERY BUILD.  A listing under `System/` that is entirely
          --   logical is a LATTICE-SURGERY schedule, not a physical one, and saying so on the
          --   build line is the difference between a known gap and a mislabelled artifact.
          let levelNote :=
            if fullyPhysical f.body then
              s!"★ LEVEL: physical ({physicalOps f.body} ops)"
            else if physicalOps f.body == 0 then
              s!"⚠⚠ LEVEL: LOGICAL — {logicalOps f.body} ops name CODE PATCHES, not physical qubits.                  Lattice surgery and syndrome extraction are NOT lowered; `gate2q: {v.cost.gate2q}`"
            else
              s!"⚠ LEVEL: MIXED — {logicalOps f.body} logical, {physicalOps f.body} physical"
          logInfo s!"✓ {p}\n    {renderResource f.body}\n    span={v.span}cy  {declaredNote}\n    \
            witnesses: magic={v.witness.magicDraws} adaptive={v.witness.adaptiveOps} \
            bands={v.witness.bandDecls} loops={v.witness.loops}  \
            (⚠ a 0 here means the matching invariant checked nothing)\n    {magicNote}\n    {levelNote}"
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSpecSys
