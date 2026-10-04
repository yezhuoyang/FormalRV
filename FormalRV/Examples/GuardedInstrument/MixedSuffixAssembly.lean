import FormalRV.Examples.GuardedInstrument.NestedCalls
import FormalRV.QParamSpecSys.Guarded.GuardedMixedCallAssembly

/-! Actual nested guarded batch calls followed by variable-length frame-update suffixes.
The same saved callee contracts work for every loop count and every local branch choice.
Caller assembly constructs exact mixed source operations, canonical memory and all six
reservation bounds. Full physical state/SSA composition remains a separate obligation. -/
namespace FormalRV.Examples.GuardedInstrument.MixedSuffixAssembly
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric FormalRV.Compile
open SystemInstrumentPaths SystemInstrumentTrace GuardedCallInterface GadgetServices
open NestedState
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_def source from "FormalRV/Examples/GuardedInstrument/mixed_suffix.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/GuardedInstrument/mixed_suffix.sysprog"
sys_contract_fields specFields "spec" from
  "FormalRV/Examples/GuardedInstrument/mixed_suffix.sysprog"

def count (i : Nat) := 1 + i % 2
def ticks (i : Nat) := 4000 * i + 250 * (i + i / 2)

theorem ticks_step (i : Nat) : ticks (i + 1) = ticks i + 4000 + 250 * count i := by
  unfold ticks count
  omega

theorem ticks_mono : Monotone ticks := monotone_nat_of_le_succ fun i ↦ by
  rw [ticks_step]
  omega

def tickExpr : IdxExpr := .add (.mul (.lit 4000) (.var "i"))
  (.mul (.lit 250) (.add (.var "i") (.div (.var "i") (.lit 2))))
def rawTail : SysOp := SystemGuardRead.operation
  [⟨.add (.mul (.lit 2) (.var "i")) (.var "j"),
    .add (.mul (.lit 2) (.var "i")) (.var "j"), .c⟩] ⟨.add tickExpr (.lit 4000), .ns⟩
def tailOp (i j : Nat) : SysOp :=
  Materialize.instantiateOp [("j", j), ("i", i)] (250 * j) rawTail
def tailOps (i : Nat) := (List.range (count i)).map (tailOp i)
def tailEvents (n i : Nat) : List Event := (List.range (count i)).map fun j ↦
  ⟨Materialize.envOf [("j", j), ("i", i), ("n", n)], 250 * j, rawTail⟩
def tailLanguage (n i : Nat) : Language := fun trace ↦ trace = tailEvents n i
def callLanguage (n i : Nat) := batchLanguage n (2 * i) (ticks i)
def programLanguage (n : Nat) := trips
  (GuardedMixedCallAssembly.language (callLanguage n) (tailLanguage n)) (List.range n)

theorem source_shapes : source.gadgets = PotentialSSA.source.gadgets ∧
    source.body = .forRange "i" (.lit 0) (.var "n") ⟨.lit 0, .ns⟩
      (.seq (.call "batch" [.mul (.lit 2) (.var "i")] ⟨tickExpr, .ns⟩)
        (.forRange "j" (.lit 0) (.add (.lit 1) (.mod (.var "i") (.lit 2)))
          ⟨.lit 250, .ns⟩ (.op rawTail))) := by decide +kernel

theorem authored_machine :
    AuthoredResourceSpec.machineBinds machineFields source timing NestedResources.supply = true ∧
    AuthoredResourceSpec.readBudget specFields = some ⟨1, 13000⟩ ∧
    DeclaredLowerBounds.readLower specFields = some ⟨1, 6000⟩ := by decide +kernel

theorem tail_reifies (n i : Nat) : Reifies (tailEvents n i) (tailOps i) := by
  unfold tailEvents tailOps
  rw [List.map_eq_flatMap, List.map_eq_flatMap]
  apply SystemPotentialSSA.reifies_flatMap
  intro j _
  exact Reifies.cons (bindings := [("j", j), ("i", i), ("n", n)])
    (offset := 250 * j) (op := rawTail) (by rfl) .nil

theorem tail_time (i j : Nat) : (tailOp i j).startAt.toNs env = ticks i + 4000 + 250 * j := by
  change 250 * j + (4000 * i + 250 * (i + i / 2) + 4000) = _
  unfold ticks
  omega

def tailProfile : Profile := ⟨0, 0, 0, 4, 0, 0⟩
def baseOps (length : Nat) := (List.range length).map fun j ↦ selector j (250 * j)
def baseGroup (length : Nat) (small : length ≤ 2) :
    CertifiedGroup timing env (VerifiedResources.factoryDemand []) :=
  ⟨⟨0, 250 * length, tailProfile⟩, baseOps length, by
    interval_cases length <;> decide +kernel⟩
def unclocked (i j : Nat) : SysOp := { tailOp i j with startAt := ⟨.lit (250 * j), .ns⟩ }

theorem tail_images (i : Nat) : List.Forall₂
    (IdentityTransport.OpImage (NestedServices.shift (2 * i)) env env)
    (baseOps (count i)) ((List.range (count i)).map (unclocked i)) := by
  rw [baseOps, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro j _
  constructor <;>
    simp [unclocked, tailOp, rawTail, selector, SystemGuardRead.operation,
      NestedServices.shift, IdentityTransport.Renaming.ofIndices, Time.toNs, nexpr_eval,
      Materialize.kindExprs, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
      Lifetimes.allocationKeys, Lifetimes.releasedKeys, Lifetimes.workspaceKeys,
      Lifetimes.shapeOK, Lifetimes.validSites, Lifetimes.unique,
      Protocol.recordKeys, Protocol.bandKeys, Protocol.bandsValid, RecordBand.lenOf,
      Materialize.instantiateOp, Materialize.literalBindings, substOp, substIdx, Nat.add_comm]

def renamedGroup (i : Nat) : CertifiedGroup timing env (VerifiedResources.factoryDemand []) :=
  IdentityTransport.group (NestedServices.shift (2 * i)) timing []
    (baseGroup (count i) (by unfold count; omega))
    ((List.range (count i)).map (unclocked i)) (tail_images i)

theorem tail_shifted (i : Nat) : tailOps i =
    ((List.range (count i)).map (unclocked i)).map
      (ClockTranslation.operation env (ticks i + 4000)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [tailOp]
  congr 2

def suffix (i : Nat) : CertifiedGroup timing env (VerifiedResources.factoryDemand []) where
  reservation := ⟨ticks i + 4000, ticks (i + 1), tailProfile⟩
  ops := tailOps i
  accepted := by
    rw [tail_shifted]
    have checked := (ClockTranslation.group (ticks i + 4000) (renamedGroup i)).accepted
    simpa only [ClockTranslation.group, ClockTranslation.reservation, renamedGroup,
      IdentityTransport.group, baseGroup, Nat.zero_add, Nat.add_comm, ticks_step,
      Nat.add_assoc] using checked

def interfaces (i : Nat) := NestedCalls.interface (ticks i) 4000

def conditions : ClosedMixedCallFamily.Conditions timing env [(.data, 0)] 1
    (GuardedMixedCallAssembly.summaries interfaces) tailOps ticks where
  unique := by decide +kernel
  initialRoom := by decide +kernel
  scopes := by
    intro i
    constructor <;> simp [GuardedMixedCallAssembly.summaries, interfaces, NestedCalls.interface,
      Interface.summary, NestedServices.window, CallMemory.Summary.valid, Lifetimes.unique]
  room := by intro i; rfl
  starts := fun _ ↦ Nat.le_refl _
  finishes := by intro i; change ticks i + 4000 ≤ ticks (i + 1); rw [ticks_step]; omega
  passive := by
    intro i op member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    exact ⟨rfl, rfl, rfl, rfl⟩
  shape := by
    intro i op member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    rfl
  duration := by
    intro i op member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    rfl
  afterCall := by
    intro i op member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    rw [tail_time]
    exact Nat.le_add_right _ _
  beforeNext := by
    intro i op member
    obtain ⟨j, present, rfl⟩ := List.mem_map.mp member
    have below := List.mem_range.mp present
    rw [tail_time, ticks_step]
    omega
  ordered := by
    intro i
    rw [tailOps, List.pairwise_map]
    apply List.pairwise_lt_range.imp
    intro a b earlier
    rw [tail_time, tail_time]
    omega

def windows : GuardedMixedCallAssembly.Windows interfaces suffix ticks NestedServices.profile where
  start := fun _ ↦ Nat.le_refl _
  separated := fun _ ↦ Nat.le_refl _
  finish := fun _ ↦ Nat.le_refl _
  tailOrdered := by intro i; change ticks i + 4000 ≤ ticks (i + 1); rw [ticks_step]; omega
  callProfile := fun _ _ ↦ Nat.le_refl _
  tailProfile := by
    intro i axis
    change tailProfile.capacity axis ≤ NestedServices.profile.capacity axis
    cases axis <;> decide +kernel

theorem assembled (n : Nat) (events : List Event) (permitted : programLanguage n events) :
    ∃ calls : List (CertifiedGroup timing env (VerifiedResources.factoryDemand [])),
      List.Forall₂ (GuardedCallContracts.CallEvidence timing env (VerifiedResources.factoryDemand [])
        interfaces (fun _ ↦ Protocol.initial []) (callLanguage n)
        (GuardedMixedCallAssembly.summaries interfaces)) (List.range n) calls ∧
      Reifies events ((GuardedMixedCallAssembly.interleave suffix (List.range n) calls).flatMap
        CertifiedGroup.ops) ∧
      ReservationAdmission.parentFits (GuardedMixedCallAssembly.interleave suffix (List.range n) calls)
        ⟨0, ticks n, NestedServices.profile⟩ = true ∧
      ∃ memory : CallMemory.Certificate timing env (CallMemoryIterations.actions
          (ClosedMixedCallFamily.actions (GuardedMixedCallAssembly.summaries interfaces) tailOps) n)
          [(.data, 0)], memory.final.peak ≤ 1 ∧
        memory.final.outside.live.map Lifetimes.Lease.key = [(.data, 0)] := by
  apply GuardedMixedCallAssembly.assemble interfaces (fun _ ↦ Protocol.initial [])
    (callLanguage n) (tailLanguage n) suffix ticks NestedServices.profile [(.data, 0)] 1 n
    conditions windows _ _ events permitted
  · intro i trace allowed
    obtain ⟨implementation, returned, _⟩ := NestedCalls.batch_opaque n (2 * i) (ticks i) trace allowed
    exact ⟨implementation, returned⟩
  · intro i trace allowed
    subst trace
    exact tail_reifies n i

#verify_clean ticks_step
#verify_clean ticks_mono
#verify_clean source_shapes
#verify_clean authored_machine
#verify_clean tail_reifies
#verify_clean tail_time
#verify_clean baseGroup
#verify_clean tail_images
#verify_clean renamedGroup
#verify_clean tail_shifted
#verify_clean suffix
#verify_clean conditions
#verify_clean windows
#verify_clean assembled
end FormalRV.Examples.GuardedInstrument.MixedSuffixAssembly
