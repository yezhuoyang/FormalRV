import FormalRV.Audit.Vanilla.Semantic.Composition.CtrlDescend
import FormalRV.QParamSpecPPM.KernelSyntax

/-! **The four top-level statements of the ctrl-eliminated `Shor.prog`, named.**

Drafting the whole program in one reduction needs more than 22 GB, measured. Drafting each
statement separately costs under 3 GB. So the route to a whole-program draft is compositional —
but `ProductionDraft.seq` is indexed by the source it drafts, so composing requires the program's
actual `.seq` nesting and each statement as a **small explicit term**, not as a projection that
re-reduces `elimCtrlG` every time it is unfolded.

This file supplies both: the four statements written out, and one `rfl` pin saying they are the
program. Everything downstream then works on small terms.

⚠ Nothing here is a claim about the program's meaning. It is a decomposition, checked by the
kernel against the actual parsed and ctrl-eliminated artifact. -/

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorStatements

open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Vanilla.CtrlDescend (shProgCtrlFree)

/-- The identity placement every `Shor.prog` call carries. -/
def idm : MapExpr := .gen (.var "#i")

/-- The scratch wire `elimCtrlG` introduced for the removed control. -/
def ancWire : GExpr := .add (.var "m") (.add (.mul (.lit 4) (.var "bits")) (.lit 5))

/-- `a ^ (2 ^ (m - 1 - j)) mod N`, the trip's multiplier. -/
def tripConst (base : String) : GExpr :=
  .mod (.pow (.var base) (.pow (.lit 2) (.sub (.sub (.var "m") (.lit 1)) (.var "j")))) (.var "N")

/-! ## Statement 1 — the Hadamard layer over the phase register -/

def nparHStmt : Circ := .call "nparH" [.var "m", .lit 0] idm

/-! ## Statement 2 — the controlled modular-multiplication loop

The control was eliminated into a call to the generated twin, with the control copied onto the
scratch wire before the call and back off it after. The embedding shifts the callee onto the data
register. -/

def modCell : Circ :=
  .seq
    (.seq
      (.CX (.var "j") ancWire)
      (.embed (.var "m")
        (.call "!ctl!modMulMCP"
          [.var "bits", .var "N", tripConst "a", tripConst "ainv",
           .add (.mul (.lit 4) (.var "bits")) (.lit 5),
           .add (.mul (.lit 4) (.var "bits")) (.lit 6)]
          idm)))
    (.CX (.var "j") ancWire)

def modLoopStmt : Circ := .forRange "j" (.lit 0) (.var "m") modCell

/-! ## Statements 3 and 4 — the inverse QFT and the readout -/

def qftInvStmt : Circ := .call "qftInv" [.var "m", .lit 0] idm

def measurePhaseStmt : Circ :=
  .call "measurePhase" [.var "m", .lit 0, .var "rec", (GExpr.var "rec").add (.var "m")] idm

/-! ## ★★ The pin -/

/-- ★★★ **THE FOUR STATEMENTS ARE THE PROGRAM.** Right-nested, exactly as `elimCtrlG` left it.
This is the one place `shProgCtrlFree` has to be reduced; everything downstream uses the small
terms above. -/
theorem shor_decomposes :
    shProgCtrlFree = .seq nparHStmt (.seq modLoopStmt (.seq qftInvStmt measurePhaseStmt)) := by
  qppm_kernel_rfl

/-! ⚠ Anti-vacuity: the four statements are genuinely distinct, and the loop really does carry an
embedding. A decomposition into four copies of `skip` would also be right-nested. -/

theorem statements_are_distinct :
    nparHStmt ≠ qftInvStmt ∧ qftInvStmt ≠ measurePhaseStmt ∧ modLoopStmt ≠ nparHStmt := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem the_loop_carries_an_embedding :
    ∃ shift body, modCell = .seq (.seq (.CX (.var "j") ancWire) (.embed shift body))
      (.CX (.var "j") ancWire) :=
  ⟨_, _, rfl⟩

#verify_clean shor_decomposes
#verify_clean statements_are_distinct
#verify_clean the_loop_carries_an_embedding

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorStatements
