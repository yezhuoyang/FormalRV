import FormalRV.QParamSpecSys.CallContracts.CallContractAssembly

/-! Reuse canonical source contracts after changing unrelated specification fields. The
caller proves agreement only for declared gadgets and the names in its saved registry.
Groups, actions, private leases and all service reservations stay literally unchanged.
No lifetime, memory or source compiler is rerun by these constructors.
-/
namespace FormalRV.QParamSpecSys.SourceServicesFields
open FormalRV.System.SysProg Materialize SourceServices GadgetServices ReservationAdmission
open FormalRV.QParamSys.Parser
set_option autoImplicit false

/-- The three readers used to admit a named call must retain their exact results. -/
structure Agreement (source target : List (String × Nat)) (name : String) : Prop where
  budget : AuthoredResourceSpec.readBudget target (name ++ "_") =
    AuthoredResourceSpec.readBudget source (name ++ "_")
  returned : CallLifetimeContract.returnCount target name =
    CallLifetimeContract.returnCount source name
  profile : GadgetServiceSpec.readProfile target name = GadgetServiceSpec.readProfile source name

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {fields target : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {active : List String} {offset : Nat} {program : SysProg}

def entryNames {group : CertifiedGroup timing (envOf globals) extra}
    {action : CallMemory.Action} :
    EntryEvidence timing globals fields extra group action → List String
  | .primitive _ _ _ => []
  | .call _ name _ _ _ _ => [name]

/-- Registry names are inspected without reopening the implementations of opaque calls. -/
def registryNames {groups : Groups timing globals extra} {actions : List CallMemory.Action} :
    Registry timing globals fields extra groups actions → List String
  | .nil => []
  | .cons first rest => entryNames first ++ registryNames rest

def entry {group : CertifiedGroup timing (envOf globals) extra} {action : CallMemory.Action}
    (saved : EntryEvidence timing globals fields extra group action)
    (agree : ∀ name ∈ entryNames saved, Agreement fields target name) :
    EntryEvidence timing globals target extra group action := by
  cases saved with
  | primitive op actual => exact .primitive _ op actual
  | call name actions storage memory physical =>
      have named := agree name (by simp [entryNames])
      exact .call group name actions
        { storage with
          named := named.budget.trans storage.named
          namedReturn := named.returned.trans storage.namedReturn }
        memory physical

def registry {groups : Groups timing globals extra} {actions : List CallMemory.Action}
    (saved : Registry timing globals fields extra groups actions)
    (agree : ∀ name ∈ registryNames saved, Agreement fields target name) :
    Registry timing globals target extra groups actions :=
  match saved with
  | .nil => .nil
  | .cons first rest =>
      .cons (entry first (fun name member ↦ agree name
        (List.mem_append_left _ member)))
        (registry rest (fun name member ↦ agree name (List.mem_append_right _ member)))

/-- Agreement on actual gadget lookups allows unrelated program bounds to vary freely. -/
def DeclaredAgreement (gadgets : List SysGadget) (fields target : List (String × Nat)) : Prop :=
  ∀ name, (gadgets.find? (fun gadget ↦ gadget.name == name)).isSome = true →
    Agreement fields target name

theorem layout {groups : Groups timing globals extra} {actions : List CallMemory.Action}
    (saved : Layout timing gadgets globals fields extra locals active offset
      program groups actions) (agree : DeclaredAgreement gadgets fields target) :
    Layout timing gadgets globals target extra locals active offset program groups actions := by
  induction saved using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices groups actions _ ↦
        Trips timing gadgets globals target extra locals active offset binder first step body
          indices groups actions) with
  | skip => exact .skip
  | nil => exact .nil
  | op closed actual => exact .op closed actual
  | seq _ _ first second => exact .seq first second
  | loop closed _ children => exact .loop closed children
  | cons _ _ first second => exact .cons first second
  | @call locals active offset name args time gadget actions children group fresh found closed
      body named start finish exactOps fits storage memory bound physical returns child =>
      have same := agree name (by rw [found]; rfl)
      let proof : CallContractAssembly.LocalProof timing (envOf globals) fields name
          (SourceCompletion.start globals locals offset time)
          (SourceCompletion.start globals locals offset time +
            SourceCompletion.span globals locals gadget args) group.ops actions :=
        ⟨storage, memory, bound, physical, returns⟩
      let moved := proof.withFields target (same.budget.trans storage.named)
        (same.returned.trans storage.namedReturn)
      exact .call fresh found closed child (same.profile.trans named) start finish exactOps fits
        moved.storage moved.memory moved.memoryBound moved.physicalBound moved.returns

/-- Reindex the source evidence while retaining the saved executable data by direct projection. -/
def block (saved : Block timing gadgets globals fields extra locals active offset program)
    (declared : DeclaredAgreement gadgets fields target)
    (entries : ∀ name ∈ registryNames saved.registry, Agreement fields target name) :
    Block timing gadgets globals target extra locals active offset program where
  groups := saved.groups
  actions := saved.actions
  layout := layout saved.layout declared
  registry := registry saved.registry entries

theorem block_groups
    (saved : Block timing gadgets globals fields extra locals active offset program)
    (declared : DeclaredAgreement gadgets fields target)
    (entries : ∀ name ∈ registryNames saved.registry, Agreement fields target name) :
    (block saved declared entries).groups = saved.groups := rfl

theorem block_actions
    (saved : Block timing gadgets globals fields extra locals active offset program)
    (declared : DeclaredAgreement gadgets fields target)
    (entries : ∀ name ∈ registryNames saved.registry, Agreement fields target name) :
    (block saved declared entries).actions = saved.actions := rfl

/-- A changed program qubit bound needs a new inequality against the saved actual peak. -/
def certificate {supply : MachineContract.Supply} {file : SysFile}
    (saved : Certificate timing extra fields supply file)
    (declared : DeclaredAgreement file.gadgets fields target)
    (entries : ∀ name ∈ registryNames saved.block.registry, Agreement fields target name)
    (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget target = some budget)
    (room : saved.memory.final.peak ≤ budget.qubits) :
    Certificate timing extra target supply file :=
  { saved with
    block := block saved.block declared entries
    budget := budget
    budgetBound := named
    memoryBudget := room }

/-- Completion uses exactly the same call spans and enclosing deadline after field transport. -/
theorem completion (declared : DeclaredAgreement gadgets fields target) (fuel : Nat)
    (locals : Bindings) (active : List String) (offset : Nat) (program : SysProg) (deadline : Nat) :
    SourceCompletion.check timing gadgets globals target fuel locals active offset program
      deadline =
    SourceCompletion.check timing gadgets globals fields fuel locals active offset program
      deadline := by
  induction fuel generalizing locals active offset program deadline with
  | zero => rfl
  | succ fuel ih =>
      cases program with
      | skip => rfl
      | op op => rfl
      | guard guard body => rfl
      | seq first second => simp only [SourceCompletion.check, ih]
      | forRange binder lo hi period body => simp only [SourceCompletion.check, ih]
      | call name args time =>
          simp only [SourceCompletion.check]
          by_cases activeCall : active.contains name = true
          · simp only [activeCall, ↓reduceIte]
          · simp only [activeCall]
            cases found : gadgets.find? (fun gadget ↦ gadget.name == name) with
            | none => rfl
            | some gadget =>
                rw [(declared name (by rw [found]; rfl)).budget]
                cases AuthoredResourceSpec.readBudget fields (name ++ "_") <;>
                  simp only [ih]

#verify_clean entry
#verify_clean registry
#verify_clean layout
#verify_clean block
#verify_clean block_groups
#verify_clean block_actions
#verify_clean certificate
#verify_clean completion

end FormalRV.QParamSpecSys.SourceServicesFields
