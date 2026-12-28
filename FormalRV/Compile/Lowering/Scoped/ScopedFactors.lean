import FormalRV.Compile.Source.SourceScope
import FormalRV.Compile.Lowering.Walk.FactorCompilation

/-!
# Factor grounding with source-name agreement

This module grounds factors with source-name agreement (`rebound`, `rebound_scope`,
`factor_rebound`, `list_rebound`, `sound`). It reuses the factor lowering theorem without requiring
source and target environments to agree on generated resource formals.
-/

namespace FormalRV.Compile.ScopedFactors

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock LFactor LTarget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment groundFactor groundTarget)
open GuardedPreparationCursor (Cursor)

def rebound (ctx : Instrument.Context) (env : Environment) : Instrument.Context :=
  { ctx with env := env.vars }

theorem rebound_scope (env : Environment) (ctx : Instrument.Context) (cursor : Cursor)
    (base : IdxExpr) (exports : List SymbolicPorts.Export)
    (arrays : ctx.aenv = env.arrays) (placed : AffinePlacement.AtBase ctx (env.eval base))
    (ports : SymbolicPorts.Tracks env cursor.family exports cursor.addressing.ancilla) :
    FactorCompilation.Scope env (rebound ctx env) cursor base exports :=
  ⟨funext (SourceScope.scalar_lookup env.vars), arrays, placed, ports⟩

theorem factor_rebound (code : CodeBlock) (addressing : ExecutionMatch.Addressing)
    (env : Environment) (ctx : Instrument.Context) (factor : PFactorS)
    (agree : SourceScope.Agrees (factor.qubit.freeVars []) ctx.env env.vars) :
    ExecutionMatch.groundSourceFactor code addressing ctx factor =
      ExecutionMatch.groundSourceFactor code addressing (rebound ctx env) factor := by
  have index : ctx.index factor.qubit = (rebound ctx env).index factor.qubit :=
    SourceScope.eval_congr factor.qubit ctx.env env.vars ctx.aenv agree
  have site : ctx.site factor.reg factor.qubit =
      (rebound ctx env).site factor.reg factor.qubit := by
    cases factor.reg <;> simp only [Instrument.Context.site, index, rebound]
  simp only [ExecutionMatch.groundSourceFactor, site]

theorem list_rebound (code : CodeBlock) (addressing : ExecutionMatch.Addressing)
    (env : Environment) (ctx : Instrument.Context) (factors : List PFactorS)
    (agree : ∀ f ∈ factors, SourceScope.Agrees (f.qubit.freeVars []) ctx.env env.vars) :
    ExecutionMatch.groundSource code addressing ctx factors =
      ExecutionMatch.groundSource code addressing (rebound ctx env) factors := by
  induction factors with
  | nil => rfl
  | cons f fs ih =>
      have head := factor_rebound code addressing env ctx f (agree f (by simp))
      have tail := ih (fun f hf ↦ agree f (by simp [hf]))
      change fs.mapM (ExecutionMatch.groundSourceFactor code addressing ctx) =
        fs.mapM (ExecutionMatch.groundSourceFactor code addressing (rebound ctx env)) at tail
      simp only [ExecutionMatch.groundSource, List.mapM_cons, head, tail]

theorem sound (code : CodeBlock) (positive : 0 < code.k) (env : Environment)
    (ctx : Instrument.Context) (cursor : Cursor) (base : IdxExpr)
    (exports : List SymbolicPorts.Export) (source : List PFactorS) (target : LTarget)
    (agree : ∀ f ∈ source, SourceScope.Agrees (f.qubit.freeVars []) ctx.env env.vars)
    (arrays : ctx.aenv = env.arrays) (placed : AffinePlacement.AtBase ctx (env.eval base))
    (ports : SymbolicPorts.Tracks env cursor.family exports cursor.addressing.ancilla)
    (accepted : source.mapM
      (FactorCompilation.lower code cursor.addressing.dataFamily cursor.family base exports) =
        .ok target) :
    ExecutionMatch.groundSource code cursor.addressing ctx source =
      some (groundTarget env target) := by
  rw [list_rebound code cursor.addressing env ctx source agree]
  exact FactorCompilation.list_sound code positive env (rebound ctx env) cursor base exports
    (rebound_scope env ctx cursor base exports arrays placed ports) source target accepted

#verify_clean rebound_scope
#verify_clean factor_rebound
#verify_clean list_rebound
#verify_clean sound

end FormalRV.Compile.ScopedFactors
