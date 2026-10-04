import FormalRV.QParamSpecSys.SourceAssembly.BoundedOwnership
import FormalRV.QParamSpecSys.Materialize.PrimitiveSourcePrefix

/-! Attach a literal primitive prefix to a saved ownership boundary. Primitive
instructions may overlap each other; the physical checker owns those conflicts.
Only their enclosing interval must precede the structured continuation. -/
namespace FormalRV.QParamSpecSys.PrimitiveOwnershipPrefix
open FormalRV.System.SysProg Materialize SourceOwnership
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {active : List String} {offset : Nat} {tail : SysProg} {regions : List Region}

/-- A saved flat-body equation supplies call exclusion without reducing that body again. -/
theorem no_calls_of_flatten {body : SysProg} {ops : List SysOp}
    (flat : Lifetimes.flatten body = some ops) : PrimitiveSourceAssembly.noCalls body = true := by
  induction body generalizing ops with
  | skip | op => rfl
  | seq a b ia ib =>
      cases left : Lifetimes.flatten a <;> cases right : Lifetimes.flatten b <;>
        simp [Lifetimes.flatten, left, right] at flat
      exact Bool.and_eq_true_iff.mpr ⟨ia left, ib right⟩
  | forRange | guard | call => cases flat

theorem exposes (ops : List SysOp)
    (suffix : Exposes timing gadgets globals locals active offset tail regions) :
    Exposes timing gadgets globals locals active offset (PrimitiveSourcePrefix.attach ops tail)
      (ops.map (primitive timing globals locals offset) ++ regions) := by
  induction ops with
  | nil => exact suffix
  | cons op ops ih =>
      simpa only [PrimitiveSourcePrefix.attach, List.foldr_cons, List.map_cons,
        List.cons_append, List.nil_append] using Exposes.seq .op ih

def block (ops : List SysOp) {lower split finish : Nat}
    (windows : ∀ op ∈ ops,
      lower ≤ offset + op.startAt.toNs (envOf (locals ++ globals)) ∧
      SourceCompletion.opEnd timing globals locals offset op ≤ split)
    (suffix : BoundedOwnership.Block timing gadgets globals locals active offset tail split finish) :
    BoundedOwnership.Block timing gadgets globals locals active offset
      (PrimitiveSourcePrefix.attach ops tail) (min lower split) (max split finish) := by
  let front := ops.map (primitive timing globals locals offset)
  have safe : Safe front := by
    apply safe_primitives
    simp only [front, List.all_map, Function.comp_def, primitive, Bool.not_false]
    exact List.all_eq_true.mpr (by intros; rfl)
  have bounds : OwnershipIntervals.Bounds front lower split := by
    intro region member
    obtain ⟨op, inside, rfl⟩ := List.mem_map.mp member
    exact ⟨(windows op inside).1, Nat.le_add_right _ _, (windows op inside).2⟩
  exact ⟨⟨front ++ suffix.ownership.regions, exposes ops suffix.ownership.source,
    OwnershipIntervals.ordered_append _ _ _ _ _ _ safe suffix.ownership.safe
      bounds suffix.bounds (Nat.le_refl _)⟩,
    OwnershipIntervals.append_bounds _ _ _ _ _ _ bounds suffix.bounds⟩

#verify_clean no_calls_of_flatten
#verify_clean exposes
#verify_clean block
end FormalRV.QParamSpecSys.PrimitiveOwnershipPrefix
