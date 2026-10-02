import FormalRV.QParamSpecPPM.CertifiedContractiveFrontend

/-! Certify nested gadget declarations through the compiler rules. A typed cache may share
large callee proofs; uncached bodies are checked recursively. No callee specification or
whole-program Checked derivation is assumed. Fuel bounds both syntax and library traversal. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedRecursiveFrontend

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open ProductionDraft (Context)

abbrev Bodies := CertifiedFrontend.Bodies

def empty (ctx : Context) : Bodies ctx := fun _ _ _ _ _ _ _ _ ↦ none

noncomputable def bodies (ctx : Context) (cached : Bodies ctx) : Nat → Bodies ctx
  | 0 => cached
  | depth + 1 => fun sf tf s0 r0 off g pg args ↦
      match cached sf tf s0 r0 off g pg args with
      | some c => some c
      | none => CertifiedContractiveFrontend.build ctx (bodies ctx cached depth) sf tf
          ⟨s0.next, []⟩ r0 off (ScopedCallBoundary.sourceBody g args)
          (ScopedCallBoundary.targetBody pg args s0.next)

noncomputable def compileWith (ctx : Context) (rawGs : PPMGadgetEnv)
    (library : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs)
    (cached : Bodies ctx) (sf : Nat) (src : Circ) :
    Option (CertifiedCompiler.Generated ctx rawGs sf src) := do
  let compiled ← CitedCompile.compile ctx.policy src
  let certificate ← CertifiedContractiveFrontend.build ctx (bodies ctx cached sf)
    sf ctx.tf ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) src compiled.resolved
  return ⟨compiled, library, certificate⟩

noncomputable def compile (ctx : Context) (rawGs : PPMGadgetEnv)
    (library : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs)
    (sf : Nat) (src : Circ) : Option (CertifiedCompiler.Generated ctx rawGs sf src) :=
  compileWith ctx rawGs library (empty ctx) sf src

theorem cached_body {ctx depth cached sf tf s0 r0 off g pg args c}
    (found : cached sf tf s0 r0 off g pg args = some c) :
    bodies ctx cached depth sf tf s0 r0 off g pg args = some c := by
  cases depth with
  | zero => exact found
  | succ depth => simp only [bodies, found]

theorem compile_correct {ctx rawGs library sf src}
    {g : CertifiedCompiler.Generated ctx rawGs sf src}
    (_compiled : compile ctx rawGs library sf src = some g)
    (env : VarEnv) (admitted : g.draft.conditions env) :
    Circ.toQParamPPMAST src = some g.compiled.raw ∧
      ∃ S actual : FormalRV.Framework.BaseCom ctx.dim,
        PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
        ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
          env g.compiled.raw = some actual ∧
        ∃ J : FormalRV.Framework.DensityMat ctx.dim → FormalRV.Framework.DensityMat ctx.dim,
          Junk.ApproxLowersUpToJunkOn
            (RegionComposition.pool ctx.M (g.draft.lo env) (g.draft.hi env))
            actual S J (g.draft.bounds env).error :=
  g.correct env admitted

#verify_clean bodies
#verify_clean compileWith
#verify_clean compile
#verify_clean cached_body
#verify_clean compile_correct

end FormalRV.QParamSpecPPM.CertifiedRecursiveFrontend
