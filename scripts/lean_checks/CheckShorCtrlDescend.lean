/-
  ⚠⚠⚠ **THE `Shor` CONTROL-DESCENT ROUTE DOES NOT REACH A COMPILABLE PROGRAM — AND THE SHIPPED
  `#guard` CANNOT SEE IT.**

      LEAN_NUM_THREADS=2 lake env lean --run scripts/lean_checks/CheckShorCtrlDescend.lean

  `FormalRV/Audit/Vanilla/CtrlDescend.lean:71` pins

      #guard (Circ.toQParamPPMAST shProgCtrlFree).isSome = true

  and that guard is GREEN.  It is green for a program that **calls a gadget which does not exist**.
  `Circ.toQParamPPMAST` compiles `.call` by NAME PASS-THROUGH and never looks the callee up
  (`Circ → Option QParamPPMAST`: there is no gadget environment in the signature), so a dangling
  call is invisible to it.  `elimCtrlG` rewrites the controlled call to its twin `!ctl!modMulMCP`,
  and nothing ever creates that twin.

  ★ THE ROOT CAUSE IS A PREFIX BUG IN `CtrlGadget.ctlClose` (`:220-229`).  It closes the environment
  under twinning by pushing `calledNames t.body` onto its worklist — but `t` is ALREADY a twin, so
  those names already carry the `!ctl!` prefix.  The next iteration looks up `!ctl!!ctl!leaf`, then
  `!ctl!leaf`, finds neither, and returns `none`.  So `ctlClose` can only ever close over a gadget
  whose body contains NO call, which `modMulMCP` is not.

  ⚠ AND `CtrlDescend.lean` NEVER CALLS `ctlClose` AT ALL, so nothing in the tree even attempts the
  closure.  Neither `scripts/lean_checks/CompileAllProgs.lean` nor `scripts/emitters/EmitQppmExamples.lean` wires the
  pre-pass in; there is no `Shor.qppm` on disk.

  ★ THIS FILE IS THE MISSING CONTROL.  The guard that should sit beside the `isSome` one is
  "every gadget the result CALLS is DEFINED".  Until `ctlClose`'s prefix bug is fixed, this script
  must report `CALLED BUT NOT DEFINED : [!ctl!modMulMCP]`; when it reports `[]`, the route works.
-/
import FormalRV.Audit.Textbook.Semantic.Composition.CtrlDescend
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core
open FormalRV.Descent.CtrlGadget
open FormalRV.Audit.Vanilla.CtrlDescend

partial def callsOf : Circ → List String
  | .call n _ _ => [n]
  | .seq a b | .ite _ a b => callsOf a ++ callsOf b
  | .cif _ b | .embed _ b | .ctrl _ b => callsOf b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callsOf b
  | _ => []

def main : IO Unit := do
  -- (1) what does the control-free program CALL?
  let cs := (callsOf shProgCtrlFree).eraseDups
  IO.println s!"calls of shProgCtrlFree : {cs}"
  -- (2) which of those gadgets EXIST in the parsed Shor environment?
  let src ← SourceLoad.loadProg "FormalRV/Examples/Shor/Shor.prog"
  match Exercise.Parser.parseFile src with
  | .error e => IO.println s!"PARSE FAILED {e}"
  | .ok pf =>
    let names := pf.gadgets.map (·.name)
    IO.println s!"gadgets defined in Shor : {names.length}"
    -- ★ THE CLOSURE IS PART OF THE ANSWER.  A twin is not IN the `.prog` and never will be; the
    --   question is whether `ctlClose` can SUPPLY it.  Checking `cs` against the source names
    --   alone asks whether the compiler already wrote the twin into the user's file.
    let genv0 : GadgetEnv := pf.gadgets.map (fun g => ⟨g.name, g.params, g.body, ""⟩)
    let closed := (ctlClose shSlots genv0 64 ["modMulMCP"]).getD []
    let known := names ++ closed.map (·.name)
    let missing := cs.filter (fun n => !(known.contains n))
    IO.println s!"gadgets after ctlClose     : {closed.length}"
    IO.println s!"CALLED BUT NOT DEFINED     : {missing}"
    -- (3) the guard that is green
    IO.println s!"toQParamPPMAST accepts it  : {(FormalRV.QParamPPM.Circ.toQParamPPMAST shProgCtrlFree).isSome}"
    IO.println ""
    -- (4) can the shipped closure builder supply the missing twin?
    let genv : GadgetEnv := pf.gadgets.map (fun g => ⟨g.name, g.params, g.body, ""⟩)
    let nm : List String := ["modMulMCP"]
    for f in [8, 64, 1000] do
      IO.println s!"ctlClose .. fuel={f} [modMulMCP] : {(ctlClose shSlots genv f nm).isSome}"
    IO.println ""
    if missing.isEmpty then
      IO.println "==> THE ROUTE WORKS: every gadget the control-free program calls is supplied,"
      IO.println "    the twins came from `ctlClose`, and the calls and the loop are still there."
    else
      IO.println s!"==> STILL BROKEN: {missing} is called and nobody defines it."
