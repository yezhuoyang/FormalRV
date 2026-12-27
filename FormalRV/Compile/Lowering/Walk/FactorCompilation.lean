import FormalRV.Compile.Source.SourceIndex
import FormalRV.Compile.Lowering.Walk.PortPreparation

/-!
# Semantic grounding of factor lowering

Factor lowering derives semantic grounding from scalar, placement and active-port invariants. This module
defines the invariant `Scope` and the factor lowering `lower`, and proves `sound` and `list_sound`. No
matching atom, replay plan or successful whole-program check is an input.
-/

namespace FormalRV.Compile.FactorCompilation

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock LFactor LTarget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment groundFactor groundTarget)
open GuardedPreparationCursor (Cursor)

structure Scope (env : Environment) (ctx : Instrument.Context) (cursor : Cursor)
    (base : IdxExpr) (exports : List SymbolicPorts.Export) : Prop where
  scalars : (fun name ↦ ((ctx.env.find? (fun p ↦ p.1 == name)).map Prod.snd).getD 0) =
    (fun name ↦ (env.vars.lookup name).getD 0)
  arrays : ctx.aenv = env.arrays
  placement : AffinePlacement.AtBase ctx (env.eval base)
  ports : SymbolicPorts.Tracks env cursor.family exports cursor.addressing.ancilla

def lower (code : CodeBlock) (dataFamily ancillaFamily : String) (base : IdxExpr)
    (exports : List SymbolicPorts.Export) (factor : PFactorS) : Except Unit LFactor := do
  let some index := SourceIndex.lower factor.qubit | .error ()
  match factor.reg with
  | .q => return ⟨dataFamily, .div (.add base index) (.lit code.k),
      .mod (.add base index) (.lit code.k), factor.kind, 0⟩
  | .anc => return ⟨ancillaFamily, ← SymbolicPorts.resolve index exports,
      .lit 0, factor.kind, 0⟩

theorem Scope.index (env : Environment) (ctx : Instrument.Context) (cursor : Cursor)
    (base : IdxExpr) (exports : List SymbolicPorts.Export)
    (scope : Scope env ctx cursor base exports)
    (source : FormalRV.Shor.Program.GateLang.GExpr) (target : IdxExpr)
    (accepted : SourceIndex.lower source = some target) : ctx.index source = env.eval target := by
  have h := SourceIndex.sound source target ctx.env ctx.aenv accepted
  rw [scope.scalars, scope.arrays] at h
  simpa only [Instrument.Context.index, scope.arrays, Environment.eval] using! h

theorem sound (code : CodeBlock) (positive : 0 < code.k) (env : Environment)
    (ctx : Instrument.Context) (cursor : Cursor) (base : IdxExpr)
    (exports : List SymbolicPorts.Export) (scope : Scope env ctx cursor base exports)
    (source : PFactorS) (target : LFactor)
    (accepted : lower code cursor.addressing.dataFamily cursor.family base exports source =
      .ok target) :
    ExecutionMatch.groundSourceFactor code cursor.addressing ctx source =
      some (groundFactor env target) := by
  obtain ⟨qubit, kind, reg⟩ := source
  cases hi : SourceIndex.lower qubit with
  | none => simp [lower, hi] at accepted
  | some index =>
      have indexed := scope.index env ctx cursor base exports qubit index hi
      cases reg with
      | q =>
          simp [lower, hi, Pure.pure, Except.pure] at accepted
          subst target
          rw [AffinePlacement.factor code positive cursor.addressing ctx _ scope.placement]
          simp [groundFactor, Environment.eval, nexpr_eval, indexed]
      | anc =>
          cases hp : SymbolicPorts.resolve index exports with
          | error e => simp [lower, hi, hp] at accepted
          | ok patch =>
              simp [lower, hi, hp] at accepted
              subst target
              have port := scope.ports.lookup env cursor.family exports cursor.addressing.ancilla
                index patch hp
              simp only [ExecutionMatch.groundSourceFactor, Instrument.Context.site, indexed,
                Nat.ne_of_gt positive, ite_false, Except.toOption, Bind.bind, Option.bind, port,
                positive, ite_true]
              rfl

theorem list_sound (code : CodeBlock) (positive : 0 < code.k) (env : Environment)
    (ctx : Instrument.Context) (cursor : Cursor) (base : IdxExpr)
    (exports : List SymbolicPorts.Export) (scope : Scope env ctx cursor base exports)
    (source : List PFactorS) (target : LTarget)
    (accepted : source.mapM (lower code cursor.addressing.dataFamily cursor.family base exports) =
      .ok target) :
    ExecutionMatch.groundSource code cursor.addressing ctx source =
      some (groundTarget env target) := by
  induction source generalizing target with
  | nil => cases Except.ok.inj accepted; rfl
  | cons f fs ih =>
      cases hf : lower code cursor.addressing.dataFamily cursor.family base exports f with
      | error e => simp [List.mapM_cons, Bind.bind, Except.bind, hf] at accepted
      | ok t =>
          cases ht : fs.mapM
              (lower code cursor.addressing.dataFamily cursor.family base exports) with
          | error e => simp [List.mapM_cons, Bind.bind, Except.bind, hf, ht] at accepted
          | ok ts =>
              simp [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure,
                hf, ht] at accepted
              subst target
              have head := sound code positive env ctx cursor base exports scope f t hf
              have tail := ih ts ht
              change fs.mapM (ExecutionMatch.groundSourceFactor code cursor.addressing ctx) =
                some (groundTarget env ts) at tail
              simp [ExecutionMatch.groundSource, groundTarget, List.mapM_cons, head, tail]

#verify_clean Scope.index
#verify_clean sound
#verify_clean list_sound

end FormalRV.Compile.FactorCompilation
