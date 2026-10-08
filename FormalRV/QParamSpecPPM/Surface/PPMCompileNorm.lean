/-
  FormalRV.QParamSpecPPM.PPMCompileNorm
  ───────────────────────────────────
  **THE `.prog` -> `.qppm` COMPILE AND NORMALISE FUNCTIONS — SYNTAX ONLY.**

  Lifted out of the deleted `DJTransport.lean`, which mixed these with the semantic transport the
  owner removed on 2026-08-28.  Everything here is a total function on SYNTAX
  (`Circ -> Option QParamPPMAST`, `QParamPPMAST -> QParamPPMAST`); nothing denotes anything.

  ★ `Examples/<Example>/ArtifactIsTheCompilation.lean` — "this `.qppm` IS the compilation of its
  `.prog`", by `decide` — is stated over these, one file per example, and is a SYNTAX pin worth
  keeping.  `FormalRV/Examples/README.md` records which units it closes and which three it does
  not.  ⚠ `railNorm` is not
  cosmetic: without it the artifact equation is FALSE, because the reader and the compiler build the
  same program with different `.app` association.
-/
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.Surface.FromQppm
import FormalRV.QParamPPM.Denote

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.DJTransport

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.QParamPPM

/-- The emitter's pipeline, named once so §1 cannot drift from what actually ran. -/
def compilePPM (c : Circ) : Option QParamPPMAST :=
  -- ⚠ WAS `.map (fun p => p.compileGates.synthesise.injectT)`.  Those three passes redeemed the
  --   `.gate`/`.rot` IOUs the emitter used to leave behind; the emitter now applies the rule at
  --   the leaf, so the pipeline IS the emitter and there is nothing left to redeem.
  Circ.toQParamPPMAST c

/-- **NORMALISATION 1 — the single-wire measurement, as the reader spells it.**
⚠ Not a convenience: `File.lean` has no production that yields `.meas`, so this is the only form a
parsed `.qppm` can contain. -/
def measNorm : QParamPPMAST → QParamPPMAST
  | .meas q c           => .measP [⟨q, FormalRV.PPM.Prog.PKind.z, PReg.q⟩] ⟨c, CReg.c⟩
  | .app a b            => .app (measNorm a) (measNorm b)
  | .cond c b           => .cond c (measNorm b)
  | .condNot c b        => .condNot c (measNorm b)
  | .embed o b          => .embed o (measNorm b)
  | .ite q x y          => .ite q (measNorm x) (measNorm y)
  | .forRange v l h b   => .forRange v l h (measNorm b)
  | .forRangeH v l h b  => .forRangeH v l h (measNorm b)
  | .forRangeDown v h b => .forRangeDown v h (measNorm b)
  | p                   => p

/-- **NORMALISATION 2 — `.app` right-nested, as `seqAll` builds it**, recursively through every
body.  `renderBody` FLATTENS `.app`, so this difference is invisible in the artifact's text and
shows up only when the TERMS are compared.

⚠ WRITTEN AS ONE STRUCTURAL RECURSION, WITH `seqAll` INLINED AT EACH BODY.  As a `mutual` block
with a `normApp` helper, Lean compiles it by WELL-FOUNDED recursion — and `WellFounded.fix` does
not reduce in the kernel, so every `decide` below got stuck on it.  Structural recursion evaluates. -/
def leavesOf : QParamPPMAST → List QParamPPMAST
  | .app a b            => leavesOf a ++ leavesOf b
  | .nop                => []
  | .cond c b           => [.cond c (QParamPPMAST.seqAll (leavesOf b))]
  | .condNot c b        => [.condNot c (QParamPPMAST.seqAll (leavesOf b))]
  | .embed o b          => [.embed o (QParamPPMAST.seqAll (leavesOf b))]
  | .ite q x y          => [.ite q (QParamPPMAST.seqAll (leavesOf x)) (QParamPPMAST.seqAll (leavesOf y))]
  | .forRange v l h b   => [.forRange v l h (QParamPPMAST.seqAll (leavesOf b))]
  | .forRangeH v l h b  => [.forRangeH v l h (QParamPPMAST.seqAll (leavesOf b))]
  | .forRangeDown v h b => [.forRangeDown v h (QParamPPMAST.seqAll (leavesOf b))]
  | p                   => [p]

def normApp (p : QParamPPMAST) : QParamPPMAST := QParamPPMAST.seqAll (leavesOf p)

/-- The two together — exactly what separates the compiler's term from the reader's. -/
def railNorm (p : QParamPPMAST) : QParamPPMAST := normApp (measNorm p)

end FormalRV.QParamSpecPPM.DJTransport
