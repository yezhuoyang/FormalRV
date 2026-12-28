import FormalRV.Compile.Lowering.Walk.Source.SourceContextTransport

/-!
# Source expansion under extensional context agreement

Independent source expansion respects extensional context agreement at every finite call fuel
(`expansion`, built from `Relates`, `sequence` and `body`). Loop trips, parameter branches, errors,
and partial call placements stay aligned; only the stored administrative scalar association lists
may differ.
-/

namespace FormalRV.Compile.SourceExpansionTransport

open FormalRV.QParamPPM
open SourceContextTransport (Equivalent)
open SourceExecution (Action expandBody expand)

inductive Relates : Action → Action → Prop where
  | skip : Relates .skip .skip
  | leaf (context : Equivalent a b) : Relates (.leaf a source) (.leaf b source)
  | seq (first : Relates a c) (second : Relates b d) : Relates (.seq a b) (.seq c d)
  | guard (context : Equivalent a b) (inside : Relates first second) :
      Relates (.guard a site first) (.guard b site second)
  | guardNot (context : Equivalent a b) (inside : Relates first second) :
      Relates (.guardNot a site first) (.guardNot b site second)
  | error : Relates (.error reason) (.error reason)

theorem Relates.symm (related : Relates a b) : Relates b a := by
  induction related with
  | skip => exact .skip
  | leaf context => exact .leaf context.symm
  | seq first second ia ib => exact .seq ia ib
  | guard context inside ih => exact .guard context.symm ih
  | guardNot context inside ih => exact .guardNot context.symm ih
  | error => exact .error

theorem sequence (indices : List Nat) (a b : Nat → Action)
    (inside : ∀ i ∈ indices, Relates (a i) (b i)) :
    Relates (SourceExecution.sequence (indices.map a))
      (SourceExecution.sequence (indices.map b)) := by
  induction indices with
  | nil => exact .skip
  | cons i rest ih =>
      exact .seq (inside i List.mem_cons_self)
        (ih (fun j member ↦ inside j (List.mem_cons_of_mem _ member)))

theorem body (callsA callsB : SourceExecution.CallExpansion)
    (calls : ∀ a b, Equivalent a b → ∀ name args placement,
      Relates (callsA a name args placement) (callsB b name args placement))
    (a b : Instrument.Context) (same : Equivalent a b) (source : QParamPPMAST) :
    Relates (expandBody callsA a source) (expandBody callsB b source) := by
  induction source generalizing a b with
  | nop => exact .skip
  | app first second ia ib => exact .seq (ia a b same) (ib a b same)
  | cond site source ih => exact .guard same (ih a b same)
  | condNot site source ih => exact .guardNot same (ih a b same)
  | embed off source ih => exact ih _ _ (same.embedded off)
  | ite predicate first second ia ib =>
      simp only [expandBody, same.predicate]
      split
      · exact ia a b same
      · exact ib a b same
  | forRange name lo hi source ih | forRangeH name lo hi source ih =>
      simp only [expandBody, same.index]
      apply sequence
      intro i _
      exact ih _ _ (same.binder name (b.index lo + i))
  | forRangeDown name hi source ih =>
      simp only [expandBody, same.index]
      apply sequence
      intro i _
      exact ih _ _ (same.binder name i)
  | call name args placement => exact calls a b same name args placement
  | gate | rot | meas | measP | frameP | frameC | prepMagic | ppmRot | parityC | prepAutoCcz =>
      exact .leaf same

theorem expansion (gadgets : PPMGadgetEnv) (fuel : Nat) (a b : Instrument.Context)
    (same : Equivalent a b) (source : QParamPPMAST) :
    Relates (expand gadgets fuel a source) (expand gadgets fuel b source) := by
  induction fuel generalizing a b source with
  | zero =>
      exact body (fun _ name _ _ ↦ .error (.callFuel name))
        (fun _ name _ _ ↦ .error (.callFuel name)) (fun _ _ _ _ _ _ ↦ .error) a b same source
  | succ fuel ih =>
      apply body
      · intro first second equal name args placement
        cases found : gadgets.find? (fun g ↦ g.name == name) with
        | none => exact .error
        | some gadget =>
            simp only
            split
            · exact ih _ _ (equal.called gadget args placement) gadget.body
            · exact .error
      · exact same

#verify_clean Relates.symm
#verify_clean sequence
#verify_clean body
#verify_clean expansion

end FormalRV.Compile.SourceExpansionTransport
