import FormalRV.Compile.Lowering.Walk.Source.SourceExpansionTransport
import FormalRV.Compile.Lowering.Scoped.Sparse.ScopedSparseReplay

/-!
# Source context transport for sparse replay

This module proves that source context transport preserves exact atom matching and the canonical sparse replay
derivation (`factor`, `factors`, `ordinary`, `preparation`, `replay`). Target syntax, cursor histories,
preparation species, resource bands and record destinations remain fixed, which lets administrative target
binders coexist with source replay.
-/

namespace FormalRV.Compile.SourceReplayTransport

open FormalRV.QParamPPM
open SourceContextTransport (Equivalent)
open SourceExpansionTransport (Relates)

theorem factor (same : Equivalent a b) (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (addressing : ExecutionMatch.Addressing) (f : PFactorS) :
    ExecutionMatch.groundSourceFactor code addressing a f =
      ExecutionMatch.groundSourceFactor code addressing b f := by
  simp only [ExecutionMatch.groundSourceFactor, same.site]

theorem factors (same : Equivalent a b) (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (addressing : ExecutionMatch.Addressing) (fs : List PFactorS) :
    ExecutionMatch.groundSource code addressing a fs =
      ExecutionMatch.groundSource code addressing b fs := by
  have equal : ExecutionMatch.groundSourceFactor code addressing a =
      ExecutionMatch.groundSourceFactor code addressing b := funext (factor same code addressing)
  simp only [ExecutionMatch.groundSource, equal]

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem ordinary (same : Relates source other)
    (matched : ExecutionMatch.Atom code decls addressing before source target after) :
    ExecutionMatch.Atom code decls addressing before other target after := by
  induction matched generalizing other with
  | meas protocol grounded fresh =>
      cases same with
      | leaf context =>
          rw [context.index]
          exact .meas protocol ((factors context _ _ _).symm.trans grounded) fresh
  | measP protocol grounded fresh =>
      cases same with
      | leaf context =>
          rw [context.index]
          exact .measP protocol ((factors context _ _ _).symm.trans grounded) fresh
  | rotation grounded metadata =>
      cases same with
      | leaf context =>
          exact .rotation ((factors context _ _ _).symm.trans grounded)
            (by simpa only [ExecutionMatch.RotationValid, context.index] using! metadata)
  | frame grounded =>
      cases same with
      | leaf context => exact .frame ((factors context _ _ _).symm.trans grounded)
  | conditional selected grounded =>
      cases same with
      | guard guardContext inside =>
          cases inside with
          | leaf frameContext =>
              exact .conditional (by simpa only [guardContext.index] using! selected)
                ((factors frameContext _ _ _).symm.trans grounded)

theorem preparation (same : Relates source other)
    (matched : PreparationMatch.Atom code decls before source target after) :
    PreparationMatch.Atom code decls before other target after := by
  cases matched with
  | ordinary matched => exact .ordinary (ordinary same matched)
  | preparation positive =>
      cases same with
      | leaf context =>
          rw [context.index]
          exact .preparation positive

theorem replay (same : Relates source other)
    (matched : SparseReplay.Derivation code decls before source target after) :
    SparseReplay.Derivation code decls before other target after := by
  induction matched generalizing other with
  | skip before => cases same; exact .skip before
  | leaf matched =>
      apply SparseReplay.Derivation.leaf
      exact matched.imp (fun _ _ proof ↦ preparation same proof)
  | seq first second ia ib =>
      cases same with
      | seq a b => exact .seq (ia a) (ib b)
  | guard inside selector ih =>
      cases same with
      | guard context body =>
          exact .guard (ih body) (fun c member ↦
            by simpa only [context.index] using! selector c member)

#verify_clean factor
#verify_clean factors
#verify_clean ordinary
#verify_clean preparation
#verify_clean replay

end FormalRV.Compile.SourceReplayTransport
