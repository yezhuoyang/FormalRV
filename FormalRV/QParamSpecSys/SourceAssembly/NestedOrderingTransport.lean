import FormalRV.QParamSpecSys.CallMemory.ActionTransport
import FormalRV.QParamSpecSys.SourceAssembly.MixedSourcePlan

/-! Preserve the existing hierarchical tie order under local identity/parameter images.
Internal releases precede their owning return; completed calls precede subsequent caller work.
No global return-first rank is introduced, and call paths and names remain explicit.
-/
namespace FormalRV.QParamSpecSys.NestedOrderingTransport
open FormalRV.System.SysProg MixedSourcePlan IdentityTransport
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (ρ : Renaming) (fromEnv toEnv : String → Nat)

def TreeImage : Tree → Tree → Prop
  | .empty, .empty => True
  | .primitive source, .primitive target => OpImage ρ fromEnv toEnv source target
  | .sequence a b, .sequence x y => TreeImage a x ∧ TreeImage b y
  | .invoke name start finish body, .invoke other begin endTime child =>
      other = name ∧ begin = start ∧ endTime = finish ∧ TreeImage body child
  | _, _ => False

instance treeImageDecidable : (source target : Tree) →
    Decidable (TreeImage ρ fromEnv toEnv source target)
  | .empty, target => by cases target <;> unfold TreeImage <;> infer_instance
  | .primitive op, target => by cases target <;> unfold TreeImage <;> infer_instance
  | .sequence a b, target => by
    haveI (x : Tree) := treeImageDecidable a x
    haveI (x : Tree) := treeImageDecidable b x
    cases target <;> unfold TreeImage <;> infer_instance
  | .invoke name start finish body, target => by
    haveI (x : Tree) := treeImageDecidable body x
    cases target <;> unfold TreeImage <;> infer_instance

def EventImage : Event → Event → Prop
  | .primitive source, .primitive target => OpImage ρ fromEnv toEnv source target
  | .enter path name start finish, .enter next other begin endTime =>
      next = path ∧ other = name ∧ begin = start ∧ endTime = finish
  | .leave path name start finish, .leave next other begin endTime =>
      next = path ∧ other = name ∧ begin = start ∧ endTime = finish
  | _, _ => False

def RankedImage (source target : Nat × Event) : Prop :=
  target.1 = source.1 ∧ EventImage ρ fromEnv toEnv source.2 target.2

theorem event_time {source target : Event} (h : EventImage ρ fromEnv toEnv source target) :
    target.time toEnv = source.time fromEnv := by
  cases source <;> cases target <;> simp only [EventImage] at h
  · exact h.start
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem erase_rank {sources targets : List (Nat × Event)}
    (h : List.Forall₂ (RankedImage ρ fromEnv toEnv) sources targets) :
    List.Forall₂ (EventImage ρ fromEnv toEnv) (sources.map Prod.snd) (targets.map Prod.snd) := by
  induction h with
  | nil => exact .nil
  | cons h tail ih => exact .cons h.2 ih

theorem local_ranks (start finish : Nat) {sources targets : List Event}
    (h : List.Forall₂ (EventImage ρ fromEnv toEnv) sources targets) :
    List.Forall₂ (RankedImage ρ fromEnv toEnv)
      (sources.map (fun event ↦
        (if start < finish ∧ event.time fromEnv = finish then 0 else 1, event)))
      (targets.map (fun event ↦
        (if start < finish ∧ event.time toEnv = finish then 0 else 1, event))) := by
  induction h with
  | nil => exact .nil
  | cons h tail ih => exact .cons ⟨by simpa only [event_time ρ fromEnv toEnv h], h⟩ ih

theorem scheduleAt {source target : Tree} (h : TreeImage ρ fromEnv toEnv source target)
    (path : Scope) :
    List.Forall₂ (RankedImage ρ fromEnv toEnv)
      (source.scheduleAt fromEnv path) (target.scheduleAt toEnv path) := by
  induction source generalizing target path with
  | empty => cases target <;> simp only [TreeImage] at h; exact .nil
  | primitive op =>
    cases target <;> simp only [TreeImage] at h
    exact .cons ⟨rfl, h⟩ .nil
  | sequence a b ia ib =>
    cases target <;> simp only [TreeImage] at h
    exact OrderingTransport.byTimeRank (RankedImage ρ fromEnv toEnv)
      (fun entry ↦ entry.2.time fromEnv) Prod.fst (fun entry ↦ entry.2.time toEnv) Prod.fst
      (fun relation ↦ event_time ρ fromEnv toEnv relation.2) (fun relation ↦ relation.1)
      (List.rel_append (ia h.1 _) (ib h.2 _))
  | invoke name start finish body ih =>
    cases target <;> simp only [TreeImage] at h
    rcases h with ⟨rfl, rfl, rfl, child⟩
    apply local_ranks
    apply List.rel_append
    · exact List.Forall₂.cons ⟨rfl, rfl, rfl, rfl⟩
        (erase_rank ρ fromEnv toEnv (ih child _))
    · exact .cons ⟨rfl, rfl, rfl, rfl⟩ .nil

theorem schedule {source target : Tree} (h : TreeImage ρ fromEnv toEnv source target) :
    List.Forall₂ (EventImage ρ fromEnv toEnv) (source.schedule fromEnv) (target.schedule toEnv) :=
  erase_rank ρ fromEnv toEnv (scheduleAt ρ fromEnv toEnv h [])

#verify_clean event_time
#verify_clean scheduleAt
#verify_clean schedule
end FormalRV.QParamSpecSys.NestedOrderingTransport
