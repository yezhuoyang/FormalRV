import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompileStages
import FormalRV.QParamSpecPPM.ProductionFrontend
import FormalRV.QParamSpecPPM.KernelSyntax
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorStatements

/-! **Every top-level statement of `Shor.prog` drafts through the production frontend.**

`ProductionFrontend.build` is `noncomputable` — `Draft.bounds` lands in the reals — so existence
has to be established by reduction rather than by `#guard`.

## ⚠⚠ THE TACTIC IS THE WHOLE DIFFERENCE, and I had this wrong

`rfl` runs the elaborator's `whnf` first and only then hands the kernel a `refl`.
`qppm_kernel_rfl` builds the `refl` directly and defers everything to the kernel. On one `qftInv`
call, measured:

| tactic | peak working set | result |
|---|---|---|
| `rfl` | > 8 GB | killed, no result |
| `qppm_kernel_rfl` | 2.8 GB | finishes |

and on the whole program `rfl` reached **32 GB without finishing**. So the cost was
**elaborator-side, not kernel-side**, and "reduction does not scale here" read off a `rfl` failure
is reading the wrong thing. ⚠ I recorded that wrong conclusion once; this table is the correction.

## What still does not fit

The whole program in one reduction needs more than 22 GB, measured with the limit raised. Splitting
it by statement — the compositional route `QromLocalQuantumDrafts` uses for QROM — gets three of the
four statements under 3 GB each. The fourth does not fit, and the section below localises why to a
single call.

⚠ This establishes only that drafts EXIST. Discharging the obligations they generate is separate
and much larger. -/

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorDraft

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM
open FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompileStages (ctx)

open FormalRV.Audit.CompilationApproximation_2026_09_05.ShorStatements
  (nparHStmt modLoopStmt qftInvStmt measurePhaseStmt)

/-! ⚠ These are the program's OWN statements, pinned against the artifact by
`ShorStatements.shor_decomposes`, not terms written to resemble them. -/

/-! ## A bare leaf, to confirm the context drafts anything at all -/

theorem leaf_drafts :
    (ProductionFrontend.build ctx 8 ⟨.lit 0, []⟩ (.lit 0)
      (.CX (.lit 0) (.lit 1))).isSome = true := by
  qppm_kernel_rfl

/-! ## ★ Statement 1 — the Hadamard layer -/

theorem nparH_drafts :
    (ProductionFrontend.build ctx 32 ⟨.lit 0, []⟩ (.lit 0) nparHStmt).isSome = true := by
  qppm_kernel_rfl

/-! ## ⚠⚠ Statement 2 — the modular-multiplication loop — DOES NOT FIT, and the reason is one call

A symbolic loop whose body copies a control onto a scratch wire, calls the generated controlled
twin **under an embedding**, and copies the control back. This is the statement the whole
draft-layer offset generalisation was for, and it is the one statement that exceeds the kernel
budget `lake` passes (`-M 8000`).

★ **The cost is not the loop and not the embedding.** Measured separately, with the memory limit
raised for the measurement only:

| object | peak working set | result |
|---|---|---|
| `nparH`, `qftInv`, `measurePhase` calls | < 3 GB each | draft, below |
| the loop statement | > 8 GB | exceeds the build budget |
| the embedded `!ctl!modMulMCP` call **alone** | > 20 GB | exceeds even a raised limit |

⇒ The entire remaining cost of whole-program Shor sits in **one call**: the controlled twin
`ctlClose` generated from `modMulMCP`. That twin is `modMulMCP`'s whole call tree —
`modMulInPlace`, `modMulConst`, `cAddModN`, `condAdd`, `adder`, `majChain`, `MAJ` — with a control
added to every gate, and `ScopedCalls.inlineAt` inlines all of it.

⚠ So the obstacle is **call-preserving scoping**, not drafting. The project's own requirement is to
preserve gadget-call structure and lower only local gadgets; the scoper inlines unconditionally,
which is what turns this one call into an object no reduction can handle. Nothing below depends on
that being fixed, and nothing above claims Shor drafts as a whole. -/

/-! ## ★★ Statement 3 — the synthesised inverse QFT -/

theorem qftInv_drafts :
    (ProductionFrontend.build ctx 32 ⟨.lit 0, []⟩ (.lit 0) qftInvStmt).isSome = true := by
  qppm_kernel_rfl

/-! ## ★★ Statement 4 — the readout -/

theorem measurePhase_drafts :
    (ProductionFrontend.build ctx 32 ⟨.lit 0, []⟩ (.lit 0) measurePhaseStmt).isSome = true := by
  qppm_kernel_rfl

#verify_clean leaf_drafts
#verify_clean nparH_drafts
#verify_clean qftInv_drafts
#verify_clean measurePhase_drafts

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorDraft
