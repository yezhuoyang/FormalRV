import FormalRV.Compile.Source.SourceScope
import FormalRV.Compile.Execution.SourceExecution
import FormalRV.Compile.Lowering.Walk.EnvironmentTransport

/-!
# Extensional agreement of source contexts

Source contexts agree extensionally even when administrative target binders change the stored association
list; `Equivalent` states this agreement. It survives loops, embeddings and simultaneous gadget calls
(`Equivalent.binder`, `Equivalent.embedded`, `Equivalent.called`), and the source's partial placement map is
preserved, including invalid-placement errors (`Equivalent.mapAt`, `Equivalent.site`); `Equivalent.index` and
`Equivalent.predicate` give agreement of index and predicate evaluation.
-/

namespace FormalRV.Compile.SourceContextTransport

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr GPred VarEnv MapExpr)
open Instrument (Context)

structure Equivalent (a b : Context) : Prop where
  scalars : ∀ name, SourceScope.scalar a.env name = SourceScope.scalar b.env name
  arrays : a.aenv = b.aenv
  placement : a.place = b.place

theorem Equivalent.symm (h : Equivalent a b) : Equivalent b a :=
  ⟨fun name ↦ (h.scalars name).symm, h.arrays.symm, h.placement.symm⟩

theorem Equivalent.index (h : Equivalent a b) (e : GExpr) : a.index e = b.index e := by
  unfold Context.index
  rw [h.arrays]
  exact SourceScope.eval_congr e a.env b.env b.aenv (fun name _ ↦ h.scalars name)

theorem Equivalent.predicate (h : Equivalent a b) (p : GPred) :
    p.eval a.env a.aenv = p.eval b.env b.aenv := by
  have indices (e : GExpr) : e.eval a.env a.aenv = e.eval b.env b.aenv := h.index e
  cases p <;> simp only [GPred.eval, indices]

theorem Equivalent.prepend (h : Equivalent a b) (rows : VarEnv) :
    Equivalent { a with env := rows ++ a.env } { b with env := rows ++ b.env } := by
  refine ⟨?_, h.arrays, h.placement⟩
  intro name
  exact SourceScope.prepend [name] a.env b.env rows (fun key _ ↦ h.scalars key)
    name (by simp)

theorem Equivalent.binder (h : Equivalent a b) (name : String) (value : Nat) :
    Equivalent { a with env := (name, value) :: a.env }
      { b with env := (name, value) :: b.env } := h.prepend [(name, value)]

theorem Equivalent.embedded (h : Equivalent a b) (off : GExpr) :
    Equivalent (a.embedded off) (b.embedded off) := by
  refine ⟨h.scalars, h.arrays, ?_⟩
  simp only [Context.embedded, h.placement, h.index]

theorem Equivalent.mapAt (h : Equivalent a b) (m : MapExpr) (i : Nat) :
    Instrument.mapAt a m i = Instrument.mapAt b m i := by
  cases m with
  | gen e => exact congrArg some ((h.binder _ i).index e)
  | table es =>
      simp only [Instrument.mapAt]
      congr 1
      funext e
      exact h.index e

theorem Equivalent.called (h : Equivalent a b) (g : PPMGadget) (args : List GExpr)
    (m : MapExpr) : Equivalent (a.called g args m) (b.called g args m) := by
  have actuals : args.map a.index = args.map b.index := by
    apply List.map_congr_left
    intro e _
    exact h.index e
  refine ⟨?_, h.arrays, ?_⟩
  · simpa only [Context.called, actuals] using!
      (h.prepend (g.params.zip (args.map b.index))).scalars
  · simp only [Context.called, h.mapAt, h.placement]

theorem Equivalent.site (h : Equivalent a b) (reg : PReg) (e : GExpr) :
    a.site reg e = b.site reg e := by
  cases reg <;> simp only [Context.site, h.index, h.placement]

#verify_clean Equivalent.symm
#verify_clean Equivalent.index
#verify_clean Equivalent.predicate
#verify_clean Equivalent.prepend
#verify_clean Equivalent.binder
#verify_clean Equivalent.embedded
#verify_clean Equivalent.mapAt
#verify_clean Equivalent.called
#verify_clean Equivalent.site

end FormalRV.Compile.SourceContextTransport
