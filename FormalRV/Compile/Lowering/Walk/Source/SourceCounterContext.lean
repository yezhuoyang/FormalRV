import FormalRV.Compile.Lowering.Walk.Source.SourceContextTransport

/-!
# Source contexts that differ in one administrative scalar

This module defines agreement away from one administrative scalar (`Apart`). A fresh target loop
counter may differ without changing source indices, placements or record addresses (`Apart.index`,
`Apart.predicate`, `Apart.site`, `hidden`). This is weaker than agreement on every name; no equality
of stored source or target environments is asserted.
-/

namespace FormalRV.Compile.SourceCounterContext

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr GPred VarEnv)
open Instrument (Context)

structure Apart (counter : String) (a b : Context) : Prop where
  scalars : ∀ name, name ≠ counter → SourceScope.scalar a.env name = SourceScope.scalar b.env name
  arrays : a.aenv = b.aenv
  placement : a.place = b.place

theorem Apart.symm (same : Apart counter a b) : Apart counter b a :=
  ⟨fun name different ↦ (same.scalars name different).symm, same.arrays.symm, same.placement.symm⟩

theorem Apart.index (same : Apart counter a b) (e : GExpr)
    (free : counter ∉ e.freeVars []) : a.index e = b.index e := by
  unfold Context.index
  rw [same.arrays]
  apply SourceScope.eval_congr
  intro name member
  exact same.scalars name (fun equal ↦ free (equal ▸ member))

theorem Apart.predicate (same : Apart counter a b) (p : GPred)
    (free : counter ∉ p.freeVars []) : p.eval a.env a.aenv = p.eval b.env b.aenv := by
  cases p with
  | testBit c n =>
      simp only [GPred.freeVars, List.mem_append, not_or] at free
      exact congrArg₂ Nat.testBit (same.index c free.1) (same.index n free.2)
  | isZero e => exact congrArg (fun n ↦ n == 0) (same.index e free)
  | nonzero e => exact congrArg (fun n ↦ n != 0) (same.index e free)

theorem Apart.prepend (same : Apart counter a b) (rows : VarEnv) :
    Apart counter { a with env := rows ++ a.env } { b with env := rows ++ b.env } := by
  refine ⟨?_, same.arrays, same.placement⟩
  intro name different
  exact SourceScope.prepend [name] a.env b.env rows
    (fun key member ↦ List.mem_singleton.mp member ▸ same.scalars name different)
    name (by simp)

theorem Apart.binder (same : Apart counter a b) (name : String) (value : Nat) :
    Apart counter { a with env := (name, value) :: a.env }
      { b with env := (name, value) :: b.env } := same.prepend [(name, value)]

theorem Apart.embedded (same : Apart counter a b) (off : GExpr)
    (free : counter ∉ off.freeVars []) : Apart counter (a.embedded off) (b.embedded off) := by
  refine ⟨same.scalars, same.arrays, ?_⟩
  simp only [Context.embedded, same.placement, same.index off free]

theorem Apart.site (same : Apart counter a b) (reg : PReg) (e : GExpr)
    (free : counter ∉ e.freeVars []) : a.site reg e = b.site reg e := by
  cases reg <;> simp only [Context.site, same.index e free, same.placement]

theorem hidden (ctx : Context) (counter : String) (value : Nat) :
    Apart counter ctx { ctx with env := (counter, value) :: ctx.env } := by
  refine ⟨?_, rfl, rfl⟩
  intro name different
  simp [SourceScope.scalar, Ne.symm different]

#verify_clean Apart.symm
#verify_clean Apart.index
#verify_clean Apart.predicate
#verify_clean Apart.prepend
#verify_clean Apart.binder
#verify_clean Apart.embedded
#verify_clean Apart.site
#verify_clean hidden

end FormalRV.Compile.SourceCounterContext
