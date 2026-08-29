/-
  FormalRV.QParamSpecPPM.PPMCompileNorm
  ───────────────────────────────────
  **THE `.prog` -> `.qppm` COMPILE AND NORMALISE FUNCTIONS — SYNTAX ONLY.**

  Lifted out of the deleted `DJTransport.lean`, which mixed these with the semantic transport the
  owner removed on 2026-08-28.  Everything here is a total function on SYNTAX
  (`Circ -> Option PPMSymN`, `PPMSymN -> PPMSymN`); nothing denotes anything.

  ★ `AllArtifactsCompiled` — "every `.qppm` under `PPM/Examples` IS the compilation of its `.prog`",
  by `decide` — is stated over these, and is a SYNTAX pin worth keeping.  ⚠ `railNorm` is not
  cosmetic: without it the artifact equation is FALSE, because the reader and the compiler build the
  same program with different `.app` association.
-/
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.FromQppm
import FormalRV.QParamPPM.Denote

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.DJTransport

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM

/-- The emitter's pipeline, named once so §1 cannot drift from what actually ran. -/
def compilePPM (c : Circ) : Option PPMSymN :=
  (Circ.toPPMSymN c).map (fun p => p.compileGates.synthesise.injectT)

/-- **NORMALISATION 1 — the single-wire measurement, as the reader spells it.**
⚠ Not a convenience: `File.lean` has no production that yields `.meas`, so this is the only form a
parsed `.qppm` can contain. -/
def measNorm : PPMSymN → PPMSymN
  | .meas q c           => .measP [⟨q, FormalRV.PPM.Prog.PKind.z, PReg.q⟩] ⟨c, CReg.c⟩
  | .app a b            => .app (measNorm a) (measNorm b)
  | .cond c b           => .cond c (measNorm b)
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
def leavesOf : PPMSymN → List PPMSymN
  | .app a b            => leavesOf a ++ leavesOf b
  | .nop                => []
  | .cond c b           => [.cond c (PPMSymN.seqAll (leavesOf b))]
  | .embed o b          => [.embed o (PPMSymN.seqAll (leavesOf b))]
  | .ite q x y          => [.ite q (PPMSymN.seqAll (leavesOf x)) (PPMSymN.seqAll (leavesOf y))]
  | .forRange v l h b   => [.forRange v l h (PPMSymN.seqAll (leavesOf b))]
  | .forRangeH v l h b  => [.forRangeH v l h (PPMSymN.seqAll (leavesOf b))]
  | .forRangeDown v h b => [.forRangeDown v h (PPMSymN.seqAll (leavesOf b))]
  | p                   => [p]

def normApp (p : PPMSymN) : PPMSymN := PPMSymN.seqAll (leavesOf p)

/-- The two together — exactly what separates the compiler's term from the reader's. -/
def railNorm (p : PPMSymN) : PPMSymN := normApp (measNorm p)

end FormalRV.QParamSpecPPM.DJTransport
