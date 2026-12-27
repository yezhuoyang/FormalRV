import FormalRV.QParamSpecSys.SourceChecks.SourceCompletion
import FormalRV.QParamSpecSys.Execution.LifetimeFrame

/-!
# Whole-call quantum exclusion for the source

This module checks whole-call quantum exclusion for the actual finite source, before call boundaries are
erased. A `Region` is a primitive use or a call span; `interferes`, `compatible` and `Safe` define
exclusion, `Exposes` and `Block` relate regions to the source, and `compile` and `certify` produce the
`Certificate` (`safe_primitives`, `compatible_disjoint`, `Block.pairwise_disjoint`). Sibling calls exclude
shared identities throughout their spans, and calls also exclude sibling primitive uses, including
zero-duration release events. Nested calls are checked in their own parent scope. Argument binding,
operation instantiation and call expansion reuse `Materialize`.
-/
namespace FormalRV.QParamSpecSys.SourceOwnership
set_option autoImplicit false
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
open FormalRV.QParamSys.Parser

structure Region where
  start : Nat
  finish : Nat
  footprint : List Lifetimes.Key
  isCall : Bool
  deriving DecidableEq

def primitive (timing : SysParams) (globals locals : Bindings) (offset : Nat) (op : SysOp) :
    Region :=
  let actual := instantiateOp (locals ++ globals) offset op
  ⟨ actual.startAt.toNs (envOf globals), SourceCompletion.opEnd timing globals locals offset op,
    LifetimeFrame.touched (envOf globals) actual, false⟩

def callRegion (globals locals : Bindings) (offset : Nat) (time : Time)
    (gadget : SysGadget) (args : List IdxExpr) (ops : List SysOp) : Region :=
  let begin := SourceCompletion.start globals locals offset time
  ⟨ begin, begin + SourceCompletion.span globals locals gadget args,
    ops.flatMap (LifetimeFrame.touched (envOf globals)), true⟩

/-- The list order distinguishes a release before a call starts from one inside that call. -/
def interferes (a b : Region) : Bool :=
  if !a.isCall && !b.isCall then false
  else if a.isCall then
    if b.isCall || b.start < b.finish then max a.start b.start < min a.finish b.finish
    else a.start ≤ b.start && b.start < a.finish
  else if a.start < a.finish then max a.start b.start < min a.finish b.finish
    else b.start < a.start && a.start < b.finish

def compatible (a b : Region) : Bool :=
  !interferes a b || a.footprint.all (fun key ↦ !b.footprint.contains key)

def Safe (regions : List Region) : Prop :=
  regions.Pairwise (fun a b ↦ compatible a b = true)

/-- Regions come from real source constructs; callees use their canonical expansions. -/
inductive Exposes (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings) :
    Bindings → List String → Nat → SysProg → List Region → Prop
  | skip {locals active offset} : Exposes timing gadgets globals locals active offset .skip []
  | op {locals active offset op} : Exposes timing gadgets globals locals active offset (.op op)
      [primitive timing globals locals offset op]
  | seq {locals active offset a b left right}
      (first : Exposes timing gadgets globals locals active offset a left)
      (second : Exposes timing gadgets globals locals active offset b right) :
      Exposes timing gadgets globals locals active offset (.seq a b) (left ++ right)
  | loop {locals active offset binder lo hi period body} {blocks : List (Nat × List Region)}
      (indices : blocks.map Prod.fst = List.range (hi.eval (envOf (locals ++ globals)) -
        lo.eval (envOf (locals ++ globals))))
      (trips : ∀ pair ∈ blocks, Exposes timing gadgets globals
        ((binder, lo.eval (envOf (locals ++ globals)) + pair.1) :: locals) active
        (offset + pair.1 * period.toNs (envOf (locals ++ globals))) body pair.2) :
      Exposes timing gadgets globals locals active offset
        (.forRange binder lo hi period body) (blocks.flatMap Prod.snd)
  | call {locals active offset name args time gadget ops children}
      (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
      (expanded : Expands gadgets globals locals active offset (.call name args time) ops)
      (body : Exposes timing gadgets globals (SourceCompletion.arguments globals locals gadget args)
        (name :: active) (SourceCompletion.start globals locals offset time) gadget.body children)
      (safeBody : Safe children) :
      Exposes timing gadgets globals locals active offset (.call name args time)
        [callRegion globals locals offset time gadget args ops]

structure Block (timing : SysParams) (gadgets : List SysGadget) (globals locals : Bindings)
    (active : List String) (offset : Nat) (program : SysProg) where
  regions : List Region
  source : Exposes timing gadgets globals locals active offset program regions
  safe : Safe regions

/-- Primitive conflicts belong to physical admission; this relation excludes whole calls. -/
theorem safe_primitives {regions : List Region}
    (primitive : regions.all (fun region ↦ !region.isCall) = true) : Safe regions := by
  apply List.pairwise_of_forall_mem_list
  intro a ha b hb
  have aPrimitive : a.isCall = false := by
    simpa using! List.all_eq_true.mp primitive a ha
  have bPrimitive : b.isCall = false := by
    simpa using! List.all_eq_true.mp primitive b hb
  simp [compatible, interferes, aPrimitive, bPrimitive]

instance safeDecidable (regions : List Region) : Decidable (Safe regions) :=
  if primitive : regions.all (fun region ↦ !region.isCall) = true then
    .isTrue (safe_primitives primitive)
  else
    inferInstanceAs (Decidable (regions.Pairwise (fun a b ↦ compatible a b = true)))

private structure IndexedBlocks (relation : Nat → List Region → Prop) (indices : List Nat) where
  blocks : List (Nat × List Region)
  indices : blocks.map Prod.fst = indices
  proofs : ∀ pair ∈ blocks, relation pair.1 pair.2

private def collectProofs (relation : Nat → List Region → Prop)
    (get : (j : Nat) → Option {regions : List Region // relation j regions}) :
    (indices : List Nat) → Option (IndexedBlocks relation indices)
  | [] => some ⟨[], rfl, by simp⟩
  | j :: rest => do
      let part ← get j
      let remaining ← collectProofs relation get rest
      return ⟨(j, part.val) :: remaining.blocks, by simp [remaining.indices], by
        intro pair member
        rcases List.mem_cons.mp member with same | tail
        · subst pair; exact part.property
        · exact remaining.proofs pair tail⟩

/-- Failed overlap checks, unknown calls and unsupported guards cannot produce a certificate. -/
def compile (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings) :
    (fuel : Nat) → (locals : Bindings) → (active : List String) → (offset : Nat) →
      (program : SysProg) → Option (Block timing gadgets globals locals active offset program)
  | 0, _, _, _, _ => none
  | fuel + 1, locals, active, offset, program => do
      let bindings := locals ++ globals
      match program with
      | .skip => return ⟨ [], .skip, by simp [Safe]⟩
      | .op op =>
          if opClosed bindings op then
            return ⟨ [primitive timing globals locals offset op], .op, by simp [Safe]⟩
          else none
      | .guard _ _ => none
      | .seq a b =>
          let left ← compile timing gadgets globals fuel locals active offset a
          let right ← compile timing gadgets globals fuel locals active offset b
          if safe : Safe (left.regions ++ right.regions) then
            return ⟨ left.regions ++ right.regions, .seq left.source right.source, safe⟩
          else none
      | .forRange binder lo hi period body =>
          if !(exprClosed bindings lo && exprClosed bindings hi &&
              exprClosed bindings period.value) then none else do
            let blocks ← collectProofs (fun j block ↦ Exposes timing gadgets globals
                ((binder, lo.eval (envOf bindings) + j) :: locals) active
                (offset + j * period.toNs (envOf bindings)) body block)
              (fun j ↦ do
                let part ← compile timing gadgets globals fuel
                  ((binder, lo.eval (envOf bindings) + j) :: locals) active
                  (offset + j * period.toNs (envOf bindings)) body
                return ⟨part.regions, part.source⟩)
              (List.range (hi.eval (envOf bindings) - lo.eval (envOf bindings)))
            if safe : Safe (blocks.blocks.flatMap Prod.snd) then
              return ⟨blocks.blocks.flatMap Prod.snd, .loop blocks.indices blocks.proofs, safe⟩
            else none
      | .call name args time =>
          match found : gadgets.find? (fun g ↦ g.name == name) with
          | none => none
          | some gadget =>
              if !(exprClosed (SourceCompletion.arguments globals locals gadget args ++ globals)
                  gadget.span.value) then none else do
                match expanded : expand gadgets globals (fuel + 1) locals active offset
                    (.call name args time) with
                | none => none
                | some ops =>
                    let child ← compile timing gadgets globals fuel
                      (SourceCompletion.arguments globals locals gadget args) (name :: active)
                      (SourceCompletion.start globals locals offset time) gadget.body
                    return ⟨ [callRegion globals locals offset time gadget args ops],
                      .call found (expand_sound expanded) child.source child.safe, by simp [Safe]⟩

abbrev Certificate (timing : SysParams) (file : SysFile) :=
  Block timing file.gadgets file.witness [] [] 0 file.body

def certify (fuel : Nat) (timing : SysParams) (file : SysFile) :
    Option (Certificate timing file) :=
  if declarationsOK file.witness file.gadgets then
    compile timing file.gadgets file.witness fuel [] [] 0 file.body
  else none

theorem compatible_disjoint {a b : Region} (accepted : compatible a b = true)
    (overlap : interferes a b = true) : List.Disjoint a.footprint b.footprint := by
  simp only [compatible, overlap, Bool.not_true, Bool.false_or, List.all_eq_true] at accepted
  apply List.disjoint_left.mpr
  intro key member
  have absent := accepted key member
  simpa using! absent

/-- All potentially interfering sibling regions have disjoint complete quantum footprints. -/
theorem Block.pairwise_disjoint {timing : SysParams} {gadgets : List SysGadget}
    {globals locals : Bindings} {active : List String} {offset : Nat} {program : SysProg}
    (certificate : Block timing gadgets globals locals active offset program) :
    certificate.regions.Pairwise (fun a b ↦ interferes a b = true →
      List.Disjoint a.footprint b.footprint) :=
  certificate.safe.imp (fun accepted ↦ compatible_disjoint accepted)

#verify_clean compatible_disjoint
#verify_clean safe_primitives
#verify_clean Block.pairwise_disjoint
end FormalRV.QParamSpecSys.SourceOwnership
