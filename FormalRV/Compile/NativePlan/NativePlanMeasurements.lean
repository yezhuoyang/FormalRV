import FormalRV.Compile.NativePlan.NativePlanReservations
import FormalRV.Compile.SyntaxComparison.ProtocolSyntaxComparison
import FormalRV.Compile.NativePlan.NativeParentCount

/-!
# Resource admission of native measurement leaves

This module admits the resources of actual native measurement leaves. Exact extraction demand counts scoped
parent blocks (`width`, `width_exact`); the allocator may reserve either that demand or the operand envelope
(`envelope`, `width_bound`). The emitted eight-instruction protocol is compared with the existing surgery
template (`expected`, `Certificate`, `generate`, `bodyCheck`), and `Certificate.cursor_bounds` and
`Certificate.footprint` give its resource bounds; `localCheck`, `check` and `checkFile` are the gate. Source
operand resolution and the allocation facts relating scoped to final addressed parents are separate
obligations. No claim about fault tolerance is made.
-/

namespace FormalRV.Compile.NativePlanMeasurements
open NativeLoweringPlan NativePlanReservations FormalRV.QParamQEC.Syntax
open TranslationValidation
open FormalRV.QEC.Parametric (IdxExpr)

def width (code : CodeBlock) (factors : LTarget) : IdxExpr :=
  .mul (NativeParentCount.count factors) (.lit (code.d * code.stabs.length))

def envelope (code : CodeBlock) (factors : LTarget) : IdxExpr :=
  .lit (factors.length * code.d * code.stabs.length)

theorem width_exact (code : CodeBlock) (factors : LTarget) (env : Environment) :
    env.eval (width code factors) =
      (factors.map (ScopedParentCount.key env)).toFinset.card * code.d * code.stabs.length := by
  change env.eval (NativeParentCount.count factors) * (code.d * code.stabs.length) = _
  rw [NativeParentCount.count_eval, ScopedParentCount.exact_count, Nat.mul_assoc]

theorem width_bound (code : CodeBlock) (factors : LTarget) (env : Environment) :
    env.eval (width code factors) ≤ env.eval (envelope code factors) := by
  change env.eval (NativeParentCount.count factors) * (code.d * code.stabs.length) ≤ _
  rw [NativeParentCount.count_eval]
  simpa [envelope, Environment.eval, nexpr_eval, Nat.mul_assoc] using!
    Nat.mul_le_mul_right (code.d * code.stabs.length) (ScopedParentCount.count_bound env factors)

def expected (code : CodeBlock) (start : Resources) (p : Protocol) : Protocol :=
  let ideal := SurgeryEmission.emit code p.target p.merged.mty p.merged.mname
    start.physical start.syndrome start.records (width code p.target)
  { ideal with merged := { ideal.merged with mcommuting := p.merged.mcommuting } }

def finish (code : CodeBlock) (start : Resources) (demand : IdxExpr) : Resources :=
  { syndrome := .add start.syndrome demand
    physical := .add (.add start.physical (.lit (1 + 2 * code.d))) demand
    logical := start.logical
    records := .add start.records (.lit (2 * code.d)) }

structure Certificate (code : CodeBlock) (decls : List (String × String × Nat))
    (start stop : Resources) (p : Protocol) : Type where
  positive : 0 < code.k ∧ 0 < code.d ∧ p.target ≠ []
  declared : (p.merged.mty, code.name, p.target.length) ∈ decls
  protocol : ProtocolSyntaxComparison.Certificate p (expected code start p)
  reserved : sameResources stop (finish code start (width code p.target)) = true ∨
    sameResources stop (finish code start (envelope code p.target)) = true

def generate (code : CodeBlock) (decls : List (String × String × Nat))
    (start stop : Resources) (p : Protocol) : Option (Certificate code decls start stop p) := do
  if positive : 0 < code.k ∧ 0 < code.d ∧ p.target ≠ [] then
    if declared : (p.merged.mty, code.name, p.target.length) ∈ decls then
      let protocol ← ProtocolSyntaxComparison.generate p (expected code start p)
      if reserved : sameResources stop (finish code start (width code p.target)) = true ∨
          sameResources stop (finish code start (envelope code p.target)) = true then
        return ⟨positive, declared, protocol, reserved⟩
      else none
    else none
  else none

theorem resources_eval (accepted : sameResources a b = true) (env : Environment) :
    env.eval a.syndrome = env.eval b.syndrome ∧
    env.eval a.physical = env.eval b.physical ∧
    env.eval a.logical = env.eval b.logical ∧ env.eval a.records = env.eval b.records := by
  simp only [sameResources, Bool.and_eq_true] at accepted
  exact ⟨equalIndex_eval accepted.1.1.1 _ _, equalIndex_eval accepted.1.1.2 _ _,
    equalIndex_eval accepted.1.2 _ _, equalIndex_eval accepted.2 _ _⟩

variable {code : CodeBlock}

theorem Certificate.cursor_bounds (c : Certificate code decls start stop p) (env : Environment) :
    env.eval start.syndrome + env.eval (width code p.target) ≤ env.eval stop.syndrome ∧
    env.eval start.physical + (1 + 2 * code.d) + env.eval (width code p.target) ≤
      env.eval stop.physical ∧
    env.eval stop.logical = env.eval start.logical ∧
    env.eval stop.records = env.eval start.records + 2 * code.d := by
  have bound := width_bound code p.target env
  rcases c.reserved with h | h <;>
    have values := resources_eval h env <;>
    simp only [finish, Environment.eval, nexpr_eval] at values ⊢ bound <;> omega

theorem Certificate.footprint (c : Certificate code decls start stop p)
    (frame : ValidationTraversal.CallFrame) (family : String) (env : Environment) :
    TargetReplayTransport.footprint env (frame.protocol family p) =
      TargetReplayTransport.footprint env (frame.protocol family (expected code start p)) :=
  (c.protocol.compatible frame family env code decls).2.2.2

def bodyCheck (code : CodeBlock) (decls : List (String × String × Nat))
    (s : Step) (body : Prog) : Bool :=
  (read body).any fun p ↦ (generate code decls s.before.resources s.after.resources p).isSome

def rebased (base : IdxExpr) (source : FormalRV.Shor.Program.GateLang.GExpr)
    (actual : IdxExpr) : Bool :=
  (SourceIndex.lower source).any (fun index ↦ equalIndex actual (.add base index))

def rotationCheck (s : Step) : Bool :=
  match s.source, s.target with
  | .ppmRot _ _ _ _ alo ahi blo bhi, .stmt (.ppmRot r) =>
    rebased s.before.resources.physical alo r.ranc.lo &&
    rebased s.before.resources.physical ahi r.ranc.hi &&
    rebased s.before.resources.records blo r.rbits.lo &&
    rebased s.before.resources.records bhi r.rbits.hi &&
    sameResources s.after.resources
      { s.before.resources with physical := r.ranc.hi, records := r.rbits.hi }
  | _, _ => false

def localCheck (code : CodeBlock) (decls : List (String × String × Nat)) (p : Plan) : Bool :=
  match p.step.source with
  | .meas _ _ | .measP _ _ => bodyCheck code decls p.step p.step.target
  | .cond _ (.measP _ _) => match p.step.target with
    | .guard [_] body => bodyCheck code decls p.step body
    | _ => false
  | .ppmRot _ _ _ _ _ _ _ _ => rotationCheck p.step
  | .frameP _ | .cond _ (.frameP _) | .nop =>
    sameResources p.step.before.resources p.step.after.resources
  | _ => true

noncomputable def check (code : CodeBlock) (decls : List (String × String × Nat))
    (p : Plan) : Bool := (NativePlanCoverage.nodes p).all (localCheck code decls)

noncomputable def checkFile (source : SourceFile) (target : File)
    (roots : List (Option String × Plan)) : Bool :=
  NativePlanReservations.checkFile source target roots && match target.codes with
  | [code] => roots.all (fun entry ↦ check code target.mergedDecls entry.2)
  | _ => false

theorem every_node (accepted : check code decls root = true)
    (member : p ∈ NativePlanCoverage.nodes root) : localCheck code decls p = true :=
  List.all_eq_true.mp accepted p member

theorem body_certificate (accepted : bodyCheck code decls s body = true) :
    ∃ p, read body = some p ∧
      Nonempty (Certificate code decls s.before.resources s.after.resources p) := by
  cases found : read body with
  | none => simp [bodyCheck, found] at accepted
  | some p =>
    cases result : generate code decls s.before.resources s.after.resources p with
    | none => simp [bodyCheck, found, result] at accepted
    | some c => exact ⟨p, rfl, ⟨c⟩⟩

#verify_clean width_exact
#verify_clean width_bound
#verify_clean generate
#verify_clean resources_eval
#verify_clean Certificate.cursor_bounds
#verify_clean Certificate.footprint
#verify_clean every_node
#verify_clean body_certificate
end FormalRV.Compile.NativePlanMeasurements
