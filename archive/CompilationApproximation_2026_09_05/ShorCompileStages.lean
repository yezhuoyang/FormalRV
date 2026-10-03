import FormalRV.Audit.Vanilla.Semantic.Composition.CtrlDescend
import FormalRV.QParamSpecPPM.ProductionCompile
import FormalRV.QParamSpecPPM.CompileDiagnostics

/-! **`Shor.prog` passes every compiler stage the production frontend depends on.**

`ProductionFrontend.build` begins with `ProductionCompile.compileAt`, which is three passes:
`Circ.toPPMPending`, `Synthesis.resolve`, then `ScopedCalls.inlineAt`. Measured on the
ctrl-eliminated program, against a gadget environment resolved under the same policy:

| stage | ctrl-eliminated `Shor.prog` |
|---|---|
| 1 `Circ.toPPMPending` | accepts |
| 2 `Synthesis.resolve` (truncating policy) | accepts |
| 3 `ScopedCalls.inlineAt` | accepts, at fuel > 64 |

So the compiler is **not** a blocker for Shor. What remains is the producer: drafting the program
and discharging the obligations that draft generates.

## ⚠⚠ THE TRAP, and it cost me a wrong conclusion

`Synthesis.resolve` must be applied to the PROGRAM *and* `Synthesis.resolveGadgets` to the
ENVIRONMENT. Resolve only the program and stage 3 refuses — not for want of fuel, and not because
of anything in the program itself, but because `qftInv`'s body keeps three `ppmRot` nodes and
`ScopedCalls.inlineAt`'s last arm is `| .gate _ | .rot _ | .frameC _ | .ppmRot .. => none`. The
refusal then surfaces only when the scoper inlines, so a census of the program shows nothing.

⚠ I first read that refusal as a blocker in the scoper and wrote it up as one. It is not. A
`ppmRot` is a *synthesis request*: `Synthesis.resolve`'s first arm hands it to the policy, and
`truncate` replaces it with `.nop`. An environment that never saw the policy is simply an
inconsistent input, and a real `Context` does not have one — its `pgs` comes from the saved
`.qppm`, which the emitter already resolved.

★ Both halves are guarded below, so the trap stays visible rather than becoming folklore. -/

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompileStages

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shProgCtrlFree shGadgetsCtl)

/-- The target gadget environment, before any synthesis policy is applied. -/
def rawGs : PPMGadgetEnv :=
  shGadgetsCtl.filterMap fun g ↦
    (Circ.toQParamPPMAST g.body).map (fun body ↦ ⟨g.name, g.params, body⟩)

/-! ⚠ Anti-vacuity for the environment: nothing was dropped on the way in, and the twin the
ctrl-elimination introduced is present. A `filterMap` that silently lost gadgets would make every
measurement below meaningless. -/

#guard shGadgetsCtl.length = 46
#guard rawGs.length = 46
#guard (rawGs.find? (fun d ↦ d.name == "!ctl!modMulMCP")).isSome = true

/-! ## Stages 1 and 2 -/

#guard (Circ.toPPMPending .empty shProgCtrlFree).isSome = true
#guard (Circ.toQParamPPMAST shProgCtrlFree).isSome = true

/-- The emitted target, with whatever run was still open flushed. -/
def emitted : QParamPPMAST := (Circ.toQParamPPMAST shProgCtrlFree).getD .nop

#guard (Synthesis.resolve Synthesis.truncate emitted).isSome = true
#guard (Synthesis.resolveGadgets Synthesis.truncate rawGs).isSome = true

/-- The resolved program, and the environment resolved under the same policy. -/
def resolved : QParamPPMAST := (Synthesis.resolve Synthesis.truncate emitted).getD .nop

def resolvedGs : PPMGadgetEnv := (Synthesis.resolveGadgets Synthesis.truncate rawGs).getD []

#guard resolvedGs.length = 46

/-! ## ★★★ Stage 3 accepts -/

#guard (ScopedCalls.inlineAt resolvedGs 512 (.lit 0) [] resolved).isSome = true

/-! ⚠ **BUT NOT AT THE FUEL THE SMALL EXAMPLES USE.** Every `Context` in this lane so far sets
`tf := 64`, and that is not enough for Shor: its call tree is deeper. -/

#guard (ScopedCalls.inlineAt resolvedGs 64 (.lit 0) [] resolved).isSome = false
#guard (ScopedCalls.inlineAt resolvedGs 128 (.lit 0) [] resolved).isSome = true

/-! ⇒ A Shor `Context` needs `tf` somewhere in `(64, 128]`, not the `64` every example in this
lane uses. That is a one-field change, but a silent one: at `64` the frontend returns `none` and
nothing says why. -/

/-! ## ⚠ The trap, pinned

Occurrences of the five node kinds `ScopedCalls.inlineAt` refuses:
`(gate, rot, ppmRot, frameC, cczMagic)`. -/
def census : QParamPPMAST → Nat × Nat × Nat × Nat × Nat
  | .gate _ => (1, 0, 0, 0, 0)
  | .rot _ => (0, 1, 0, 0, 0)
  | .ppmRot .. => (0, 0, 1, 0, 0)
  | .frameC _ => (0, 0, 0, 1, 0)
  | .prepMagic sp _ => (0, 0, 0, 0, match sp with | .cczState => 1 | _ => 0)
  | .nop | .meas _ _ | .measP _ _ | .frameP _ | .call .. | .parityC .. => (0, 0, 0, 0, 0)
  | .cond _ b | .embed _ b | .forRangeDown _ _ b => census b
  | .forRange _ _ _ b | .forRangeH _ _ _ b => census b
  | .app a b | .ite _ a b =>
    let (g1, r1, p1, f1, m1) := census a
    let (g2, r2, p2, f2, m2) := census b
    (g1 + g2, r1 + r2, p1 + p2, f1 + f2, m1 + m2)

/-! ★ Exactly one gadget carries synthesis requests, and the policy removes them. `qftInv` is an
inverse QFT over a symbolic register, so its controlled phases are rotations by `pi/2^k` at
symbolic `k` — which is what a `ppmRot` is for. -/

#guard (rawGs.filterMap (fun d ↦
  if census d.body == (0, 0, 0, 0, 0) then none else some d.name)) = ["qftInv"]

#guard ((rawGs.find? (fun d ↦ d.name == "qftInv")).map (fun d ↦ census d.body))
  = some (0, 0, 3, 0, 0)

#guard (resolvedGs.filterMap (fun d ↦
  if census d.body == (0, 0, 0, 0, 0) then none else some d.name)) = []

/-! ⚠⚠ **AND THE FOOTGUN ITSELF**: resolve the program but not the environment, and stage 3
refuses — at any fuel. Anyone assembling a `Context` by hand can hit this, and the refusal points
at the scoper rather than at the missing call. -/

#guard (ScopedCalls.inlineAt rawGs 512 (.lit 0) [] resolved).isSome = false
#guard (ScopedCalls.inlineAt rawGs 64 (.lit 0) [] resolved).isSome = false

/-! ⚠ And the program's own census is all zeros either way, so censusing the program never
reveals the cause. That is what made the wrong reading easy. -/

#guard census resolved = (0, 0, 0, 0, 0)
#guard census emitted = (0, 0, 0, 0, 0)

/-! ## ★★★★ And `compileAt` itself accepts Shor

`ProductionCompile.compileAt` reads only `policy`, `pgs` and `tf` from the context, so the numeric
layout fields below do not affect this result; they are filled in consistently with the smallest
setting `Shor.prog`'s own `requires` admits, so the context is a real one rather than a shape.

★ This is the first line of `ProductionFrontend.build`. Its success means the remaining work for
whole-program Shor is entirely in the producer: drafting, then discharging the obligations the
draft generates. -/

def ctx : ProductionDraft.Context :=
  ⟨shGadgetsCtl, rawGs, resolvedGs, Synthesis.truncate, 128, [],
   27, 19, 26, .lit 19, .lit 19, .lit 26⟩

#guard (ProductionCompile.compileAt ctx (.lit 0) shProgCtrlFree).isSome = true

/-! ⚠ And it fails at the fuel the small examples use, for the same reason stage 3 does. -/

def ctxLowFuel : ProductionDraft.Context := { ctx with tf := 64 }

#guard (ProductionCompile.compileAt ctxLowFuel (.lit 0) shProgCtrlFree).isSome = false

/-! ⚠ …and with an unresolved target environment, for the other reason. -/

def ctxRawEnv : ProductionDraft.Context := { ctx with pgs := rawGs }

#guard (ProductionCompile.compileAt ctxRawEnv (.lit 0) shProgCtrlFree).isSome = false

/-! ## ★ The diagnostics, on the two real mistakes

`QParamSpecPPM/CompileDiagnostics.lean` turns a silent `none` into a sentence. ⚠ A diagnostic
nobody has run against a real failure is untested, so it is exercised here on the two contexts
that actually caught me out, and on the good one. -/

#guard (CompileDiagnostics.diagnose? ctx (.lit 0) shProgCtrlFree).isNone = true
#guard (CompileDiagnostics.diagnose? ctxLowFuel (.lit 0) shProgCtrlFree).isNone = false
#guard (CompileDiagnostics.diagnose? ctxRawEnv (.lit 0) shProgCtrlFree).isNone = false

#eval CompileDiagnostics.diagnose ctx (.lit 0) shProgCtrlFree
#eval CompileDiagnostics.diagnose ctxLowFuel (.lit 0) shProgCtrlFree
#eval CompileDiagnostics.diagnose ctxRawEnv (.lit 0) shProgCtrlFree

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompileStages
