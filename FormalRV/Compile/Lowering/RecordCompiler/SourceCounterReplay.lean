import FormalRV.Compile.Lowering.Walk.Source.SourceCounterExpansion
import FormalRV.Compile.Lowering.Scoped.Sparse.ScopedSparseReplay

/-!
# Unused target counters in canonical source replay

This module proves that an unused target counter does not affect canonical source replay: `factors`,
`ordinary`, `preparation`, `replay` and `hidden` transport matches between contexts that differ only in the
counter. The transport preserves the actual target actions and all cursor histories; in particular, it does
not erase the environment stored in a target measurement protocol. Freshness is checked against every source
operand.
-/

namespace FormalRV.Compile.SourceCounterReplay

open FormalRV.QParamPPM
open SourceCounterContext (Apart)
open SourceCounterExpansion (Relates)

theorem factors (same : Apart counter a b) (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (addressing : ExecutionMatch.Addressing) (fs : List PFactorS)
    (free : counter ∉ fs.flatMap (fun f ↦ f.qubit.freeVars [])) :
    ExecutionMatch.groundSource code addressing a fs =
      ExecutionMatch.groundSource code addressing b fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [List.flatMap_cons, List.mem_append, not_or] at free
      simp only [ExecutionMatch.groundSource, List.mapM_cons] at ih ⊢
      rw [ih free.2]
      simp only [ExecutionMatch.groundSourceFactor, same.site f.reg f.qubit free.1]

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem ordinary (same : Relates source other)
    (matched : ExecutionMatch.Atom code decls addressing before source target after) :
    ExecutionMatch.Atom code decls addressing before other target after := by
  induction matched generalizing other with
  | meas protocol grounded fresh =>
      cases same with
      | leaf context free =>
          simp only [QParamPPMAST.scalarNames, List.mem_append, not_or] at free
          rw [context.index _ free.2]
          exact .meas protocol ((factors context _ _ _ (by
            simpa [ExecutionMatch.ordinaryFactors] using! free.1)).symm.trans grounded) fresh
  | measP protocol grounded fresh =>
      cases same with
      | leaf context free =>
          simp only [QParamPPMAST.scalarNames, List.mem_append, not_or] at free
          rw [context.index _ free.2]
          exact .measP protocol ((factors context _ _ _ free.1).symm.trans grounded) fresh
  | @rotation ctx negative fs exponent magic ancLo ancHi bitLo bitHi request grounded metadata =>
      cases same with
      | leaf context free =>
          simp only [QParamPPMAST.scalarNames, List.mem_append, not_or] at free
          have indices (e) (member : e ∈ [exponent, magic, ancLo, ancHi, bitLo, bitHi]) :=
            context.index e (fun used ↦ free.2 (List.mem_flatMap.mpr ⟨e, member, used⟩))
          exact .rotation ((factors context _ _ _ free.1).symm.trans grounded)
            (by simpa only [ExecutionMatch.RotationValid,
              indices exponent (by simp), indices magic (by simp), indices ancLo (by simp),
              indices ancHi (by simp), indices bitLo (by simp),
              indices bitHi (by simp)] using! metadata)
  | frame grounded =>
      cases same with
      | leaf context free => exact .frame ((factors context _ _ _ free).symm.trans grounded)
  | conditional selected grounded =>
      cases same with
      | guard address inside =>
          cases inside with
          | leaf context free =>
              exact .conditional (by simpa only [address] using! selected)
                ((factors context _ _ _ free).symm.trans grounded)

theorem preparation (same : Relates source other)
    (matched : PreparationMatch.Atom code decls before source target after) :
    PreparationMatch.Atom code decls before other target after := by
  cases matched with
  | ordinary matched => exact .ordinary (ordinary same matched)
  | preparation positive =>
      cases same with
      | leaf context free =>
          rw [context.index _ free]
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
      | guard address body =>
          exact .guard (ih body) (fun c member ↦ by simpa only [address] using! selector c member)

theorem hidden (fuel : Nat) (ctx : Instrument.Context) (counter : String) (value : Nat)
    (source : QParamPPMAST) (free : counter ∉ source.scalarNames)
    (matched : SparseReplay.Derivation code decls before
      (SourceExecution.expand [] fuel { ctx with env := (counter, value) :: ctx.env } source)
      target after) :
    SparseReplay.Derivation code decls before (SourceExecution.expand [] fuel ctx source)
      target after :=
  replay (SourceCounterExpansion.hidden fuel ctx counter value source free).symm matched

#verify_clean factors
#verify_clean ordinary
#verify_clean preparation
#verify_clean replay
#verify_clean hidden

end FormalRV.Compile.SourceCounterReplay
