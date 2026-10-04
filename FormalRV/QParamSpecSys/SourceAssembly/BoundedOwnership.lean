import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveOwnershipBounds
import FormalRV.QParamSpecSys.SourceChecks.OwnershipLoopAssembly

/-! Interval composition for whole-call quantum exclusion. Opaque footprints and nested
ownership proofs remain intact; ordered phases need no pairwise footprint enumeration. -/
namespace FormalRV.QParamSpecSys.BoundedOwnership
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceOwnership
set_option autoImplicit false

structure Block (timing : SysParams) (gadgets : List SysGadget) (globals locals : Bindings)
    (active : List String) (offset : Nat) (program : SysProg) (lower upper : Nat) where
  ownership : SourceOwnership.Block timing gadgets globals locals active offset program
  bounds : OwnershipIntervals.Bounds ownership.regions lower upper

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {active : List String} {offset : Nat} {program : SysProg} {lower upper : Nat}

def operation (op : SysOp) : Block timing gadgets globals locals active offset (.op op)
    (offset + op.startAt.toNs (envOf (locals ++ globals)))
    (SourceCompletion.opEnd timing globals locals offset op) where
  ownership := ⟨[SourceOwnership.primitive timing globals locals offset op], .op,
    by simp [Safe]⟩
  bounds := by
    intro region member
    rw [List.mem_singleton.mp member]
    exact ⟨Nat.le_refl _, Nat.le_add_right _ _, Nat.le_refl _⟩

def widen (saved : Block timing gadgets globals locals active offset program lower upper)
    (lo hi : Nat) (before : lo ≤ lower) (after : upper ≤ hi) :
    Block timing gadgets globals locals active offset program lo hi where
  ownership := saved.ownership
  bounds := by
    intro region member
    obtain ⟨a, b, c⟩ := saved.bounds region member
    exact ⟨before.trans a, b, c.trans after⟩

def primitive {ops : List SysOp} {extra : MachineContract.Axis → SysOp → Nat}
    {parent : GadgetServices.Reservation}
    (source : Expands gadgets globals locals active offset program ops)
    (plain : PrimitiveSourceAssembly.noCalls program = true)
    (admitted : GadgetServices.check timing (envOf globals) extra parent ops = true) :
    Block timing gadgets globals locals active offset program parent.startNs parent.finishNs where
  ownership := ⟨ops.map (PrimitiveOwnershipBounds.actual timing (envOf globals)),
    PrimitiveOwnershipBounds.expose source plain, PrimitiveOwnershipBounds.safe _ _ _⟩
  bounds := PrimitiveOwnershipBounds.bounds admitted

def sequence {a b : SysProg} {alo ahi blo bhi : Nat}
    (left : Block timing gadgets globals locals active offset a alo ahi)
    (right : Block timing gadgets globals locals active offset b blo bhi)
    (ordered : ahi ≤ blo) : Block timing gadgets globals locals active offset (.seq a b)
      (min alo blo) (max ahi bhi) where
  ownership := ⟨left.ownership.regions ++ right.ownership.regions,
    .seq left.ownership.source right.ownership.source,
    OwnershipIntervals.ordered_append _ _ _ _ _ _ left.ownership.safe right.ownership.safe
      left.bounds right.bounds ordered⟩
  bounds := OwnershipIntervals.append_bounds _ _ _ _ _ _ left.bounds right.bounds

def loop {binder : String} {lo hi : IdxExpr} {period : Time} {body : SysProg}
    (first count step lower upper : Nat) (begin finish : Nat → Nat)
    (firstEq : lo.eval (envOf (locals ++ globals)) = first)
    (countEq : hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals)) = count)
    (stepEq : period.toNs (envOf (locals ++ globals)) = step)
    (trips : ∀ i, i < count → Block timing gadgets globals ((binder, first+i) :: locals)
      active (offset+i*step) body (begin i) (finish i))
    (ordered : ∀ i j, i < j → j < count → finish i ≤ begin j)
    (contained : ∀ i, i < count → lower ≤ begin i ∧ finish i ≤ upper) :
    Block timing gadgets globals locals active offset (.forRange binder lo hi period body)
      lower upper := by
  let regions (i : Nat) := if legal : i < count then (trips i legal).ownership.regions else []
  have region_at (i : Nat) (legal : i < count) : regions i = (trips i legal).ownership.regions :=
    dif_pos legal
  refine ⟨⟨(List.range count).flatMap regions, ?_, ?_⟩, ?_⟩
  · apply OwnershipLoopAssembly.exposed regions firstEq countEq stepEq
    intro i legal
    rw [region_at i legal]
    exact (trips i legal).ownership.source
  · apply OwnershipLoopAssembly.ordered regions begin finish count
    · intro i legal; rw [region_at i legal]; exact (trips i legal).ownership.safe
    · intro i legal; rw [region_at i legal]; exact (trips i legal).bounds
    · exact ordered
  · intro region member
    obtain ⟨i, inside, member⟩ := List.mem_flatMap.mp member
    have legal := List.mem_range.mp inside
    rw [region_at i legal] at member
    obtain ⟨a, b, c⟩ := (trips i legal).bounds region member
    exact ⟨(contained i legal).1.trans a, b, c.trans (contained i legal).2⟩

def primitiveCall {name : String} {args : List IdxExpr} {time : Time}
    {gadget : SysGadget} {ops : List SysOp}
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (source : Expands gadgets globals locals active offset (.call name args time) ops)
    (plain : PrimitiveSourceAssembly.noCalls gadget.body = true) :
    Block timing gadgets globals locals active offset (.call name args time)
      (SourceCompletion.start globals locals offset time)
      (SourceCompletion.start globals locals offset time +
        SourceCompletion.span globals locals gadget args) where
  ownership := ⟨[callRegion globals locals offset time gadget args ops],
    PrimitiveSourceOwnership.call_exposed found source plain, by simp [Safe]⟩
  bounds := by
    intro region member
    rw [List.mem_singleton.mp member]
    exact ⟨Nat.le_refl _, Nat.le_add_right _ _, Nat.le_refl _⟩

#verify_clean widen
#verify_clean operation
#verify_clean primitive
#verify_clean sequence
#verify_clean loop
#verify_clean primitiveCall
end FormalRV.QParamSpecSys.BoundedOwnership
