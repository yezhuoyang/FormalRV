import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryAssembly

/-! A source-indexed boundary plan for arbitrary guarded sequences and counted loops.
Call leaves consume proved local families; construction does not reopen their bodies.
The same source scopes, loop binders and offsets are used by the actual path semantics.
Boundary admission is deliberately separate from structural assembly.
-/
namespace FormalRV.QParamSpecSys.GuardedBoundarySource
open FormalRV.System.SysProg Materialize SystemInstrumentPaths SystemInstrumentTrace
open GuardedBoundaryAssembly
set_option autoImplicit false

inductive Plan (timing : SysParams) (env : String → Nat)
    (extra : MachineContract.Axis → SysOp → Nat) (calls : CallLanguages) :
    Bindings → Nat → SysProg → Type where
  | skip {bindings offset} : Plan timing env extra calls bindings offset .skip
  | primitive {bindings offset op} (closed : opClosed bindings op = true) :
      Plan timing env extra calls bindings offset (.op op)
  | sequence {bindings offset a b}
      (first : Plan timing env extra calls bindings offset a)
      (second : Plan timing env extra calls bindings offset b) :
      Plan timing env extra calls bindings offset (.seq a b)
  | guarded {bindings offset bands body}
      (closed : (bands.flatMap recordExprs).all (exprClosed bindings) = true)
      (child : Plan timing env extra calls bindings offset body) :
      Plan timing env extra calls bindings offset (.guard bands body)
  | loop {bindings offset binder lo hi period body}
      (closed : [lo, hi, period.value].all (exprClosed bindings) = true)
      (children : ∀ j ∈ List.range (hi.eval (envOf bindings) - lo.eval (envOf bindings)),
        Plan timing env extra calls ((binder, lo.eval (envOf bindings) + j) :: bindings)
          (offset + j * period.toNs (envOf bindings)) body) :
      Plan timing env extra calls bindings offset (.forRange binder lo hi period body)
  | call {bindings offset name args time}
      (closed : (time.value :: args).all (exprClosed bindings) = true)
      (localProof : Callee timing env extra
        (calls name (args.map (fun arg ↦ arg.eval (envOf bindings)))
          (offset + time.toNs (envOf bindings)))) :
      Plan timing env extra calls bindings offset (.call name args time)

variable {timing : SysParams} {env : String → Nat}
  {extra : MachineContract.Axis → SysOp → Nat} {calls : CallLanguages}
  {bindings : Bindings} {offset : Nat} {program : SysProg}

theorem Plan.assemble (plan : Plan timing env extra calls bindings offset program) :
    Contract timing env extra (paths calls (envOf bindings) offset program) := by
  induction plan with
  | skip => rintro trace rfl; exact ⟨GuardedBoundaryAssembly.empty⟩
  | primitive closed => rintro trace rfl; exact ⟨GuardedBoundaryAssembly.primitive _ _ _ closed⟩
  | sequence _ _ first second => exact GuardedBoundaryAssembly.sequence first second
  | guarded _ _ child => exact GuardedBoundaryAssembly.guarded child
  | @loop bindings offset binder lo hi period body _ children ih =>
      have repeated (indices : List Nat)
          (subset : indices ⊆ List.range (hi.eval (envOf bindings) - lo.eval (envOf bindings))) :
          Contract timing env extra (trips (fun j ↦ paths calls
            (SystemInstrument.bind (envOf bindings) binder (lo.eval (envOf bindings) + j))
            (offset + j * period.toNs (envOf bindings)) body) indices) := by
        induction indices with
        | nil => rintro trace rfl; exact ⟨GuardedBoundaryAssembly.empty⟩
        | cons j rest tail =>
            apply GuardedBoundaryAssembly.sequence
            · dsimp only
              rw [PotentialInventoryAssembly.bind_environment]
              exact ih j (subset (by simp))
            · exact tail (fun _ member ↦ subset (by simp [member]))
      exact repeated _ (fun _ h ↦ h)
  | call _ localProof => exact localProof.contract

private def collect {family : Nat → Type} (get : (i : Nat) → Option (family i)) :
    (indices : List Nat) → Option (∀ i ∈ indices, family i)
  | [] => some (fun _ impossible ↦ False.elim (List.not_mem_nil impossible))
  | i :: indices => do
      let head ← get i
      let tail ← collect get indices
      return fun j member ↦ if equal : j = i then equal ▸ head
        else tail j ((List.mem_cons.mp member).resolve_left equal)

abbrev Calls (timing : SysParams) (env : String → Nat)
    (extra : MachineContract.Axis → SysOp → Nat) (calls : CallLanguages) :=
  (name : String) → (args : List Nat) → (start : Nat) →
    Option (Callee timing env extra (calls name args start))

/-- Executable structural assembly traverses each guard body once. Proved callee families
are supplied at call leaves, so neither their loops nor their physical runs are replayed. -/
def build (children : Calls timing env extra calls) (bindings : Bindings) (offset : Nat) :
    (program : SysProg) → Option (Plan timing env extra calls bindings offset program)
  | .skip => some .skip
  | .op op =>
      if closed : opClosed bindings op = true then some (.primitive closed) else none
  | .seq a b => do return .sequence (← build children bindings offset a) (← build children bindings offset b)
  | .guard bands body =>
      if closed : (bands.flatMap recordExprs).all (exprClosed bindings) = true then do
        return .guarded closed (← build children bindings offset body)
      else none
  | .forRange binder lo hi period body =>
      if closed : [lo, hi, period.value].all (exprClosed bindings) = true then do
        let proofs ← collect (fun j ↦ build children
          ((binder, lo.eval (envOf bindings) + j) :: bindings)
          (offset + j * period.toNs (envOf bindings)) body)
          (List.range (hi.eval (envOf bindings) - lo.eval (envOf bindings)))
        return .loop closed proofs
      else none
  | .call name args time =>
      if closed : (time.value :: args).all (exprClosed bindings) = true then do
        let localProof ← children name (args.map (fun arg ↦ arg.eval (envOf bindings)))
          (offset + time.toNs (envOf bindings))
        return .call closed localProof
      else none
termination_by program => sizeOf program

#verify_clean Plan.assemble
#verify_clean build
end FormalRV.QParamSpecSys.GuardedBoundarySource
