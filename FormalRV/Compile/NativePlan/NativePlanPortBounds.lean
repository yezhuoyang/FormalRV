import FormalRV.Compile.NativePlan.NativePlanAllocation

/-!
# Bounds of native prepared-port metadata

This module bounds native prepared-port metadata. Loop bodies reset their local allocator to zero, so
inherited ports are checked against their producer's enclosing reservation (`Frames`, `capacity`, `portCheck`,
`stateCheck`, `check`, `checkFile`). Unknown ports remain barriers and cannot establish a successful lookup
(`lookup_member`, `lookup_reserved`, `enclosing_port_separated`, `file_lookup_reserved`).
-/

namespace FormalRV.Compile.NativePlanPortBounds
open NativeLoweringPlan NativePlanOperands TranslationValidation
open FormalRV.QEC.Parametric (IdxExpr)

abbrev Frames := List (Nat × IdxExpr)

def capacity (frames : Frames) (s : State) (depth : Nat) : Option IdxExpr :=
  if depth = s.depth then some s.resources.logical else frames.lookup depth

def portCheck (frames : Frames) (s : State) : PortExport → Bool
  | .prepared _ patch depth => (capacity frames s depth).any (fun stop ↦
      NativePlanAllocation.leCheck (.add patch (.lit 1)) stop)
  | .uncertain _ _ => true

def stateCheck (frames : Frames) (s : State) : Bool := s.ports.all (portCheck frames s)

def childFrames (frames : Frames) (s : Step) (child : Plan) : Frames :=
  if child.step.before.depth = s.before.depth then frames
  else (s.before.depth, s.before.resources.logical) :: frames

noncomputable def states (frames : Frames) (p : Plan) : List (Frames × State) :=
  Plan.rec (motive_1 := fun _ ↦ Frames → List (Frames × State))
    (motive_2 := fun _ ↦ List (Plan × (Frames → List (Frames × State))))
    (fun s _ found frames ↦ [(frames, s.before), (frames, s.after)] ++
      found.flatMap (fun (child, walk) ↦ walk (childFrames frames s child)))
    [] (fun child _ walk rest ↦ (child, walk) :: rest) p frames

noncomputable def check (p : Plan) : Bool :=
  (states [] p).all (fun (frames, s) ↦ stateCheck frames s)

noncomputable def checkFile (source : FormalRV.QParamQEC.Syntax.SourceFile)
    (target : FormalRV.QParamQEC.Syntax.File) (roots : List (Option String × Plan)) : Bool :=
  NativePlanAllocation.checkFile source target roots && roots.all (fun p ↦ check p.2)

theorem every_state (accepted : check root = true) (member : (frames, s) ∈ states [] root) :
    stateCheck frames s = true := List.all_eq_true.mp accepted (frames, s) member

theorem lookup_member (found : lookup index ports = some (patch, depth)) :
    ∃ source, PortExport.prepared source patch depth ∈ ports := by
  induction ports with
  | nil => simp [lookup] at found
  | cons port rest ih =>
    cases port with
    | prepared source allocated level =>
      cases hc : NativePlanOperands.compare source index with
      | same law =>
        have eq : allocated = patch ∧ level = depth := by simpa [lookup, hc] using! found
        rcases eq with ⟨rfl, rfl⟩
        exact ⟨source, List.mem_cons_self⟩
      | apart law =>
        obtain ⟨src, member⟩ := ih (by simpa [lookup, hc] using! found)
        exact ⟨src, List.mem_cons_of_mem _ member⟩
      | unknown => simp [lookup, hc] at found
    | uncertain source why =>
      cases source with
      | none => simp [lookup] at found
      | some source =>
        cases hc : NativePlanOperands.compare source index with
        | apart law =>
          obtain ⟨src, member⟩ := ih (by simpa [lookup, hc] using! found)
          exact ⟨src, List.mem_cons_of_mem _ member⟩
        | same _ | unknown => simp [lookup, hc] at found

theorem lookup_reserved (accepted : stateCheck frames s = true)
    (found : lookup index s.ports = some (patch, depth)) (env : Environment) :
    ∃ stop, capacity frames s depth = some stop ∧ env.eval patch < env.eval stop := by
  obtain ⟨src, member⟩ := lookup_member found
  have h := List.all_eq_true.mp accepted (.prepared src patch depth) member
  simp only [portCheck, Option.any_eq_true] at h
  obtain ⟨stop, hs, hb⟩ := h
  have bound := NativePlanAllocation.le_sound hb env
  exact ⟨stop, hs, by change env.eval patch + 1 ≤ env.eval stop at bound; omega⟩

theorem enclosing_port_separated (accepted : stateCheck frames s = true)
    (found : lookup index s.ports = some (patch, depth))
    (enclosing : capacity frames s depth = some base) (env : Environment)
    (trip pitch fresh : Nat) :
    env.eval patch ≠ env.eval base + trip * pitch + fresh := by
  obtain ⟨stop, same, bound⟩ := lookup_reserved accepted found env
  have eq : stop = base := Option.some.inj (same.symm.trans enclosing)
  subst stop
  omega

theorem file_lookup_reserved (accepted : checkFile source target roots = true)
    (rootMember : (owner, root) ∈ roots) (stateMember : (frames, s) ∈ states [] root)
    (found : lookup index s.ports = some (patch, depth)) (env : Environment) :
    ∃ stop, capacity frames s depth = some stop ∧ env.eval patch < env.eval stop := by
  simp only [checkFile, Bool.and_eq_true] at accepted
  have checked : check root = true := List.all_eq_true.mp accepted.2 (owner, root) rootMember
  exact lookup_reserved (every_state checked stateMember) found env

#verify_clean every_state
#verify_clean lookup_member
#verify_clean lookup_reserved
#verify_clean enclosing_port_separated
#verify_clean file_lookup_reserved
end FormalRV.Compile.NativePlanPortBounds
