import FormalRV.Compile.System.Protocol.SystemSites
import FormalRV.Compile.Artifact.ArtifactSurface

/-!
# Physical allocations as bounded source capabilities

This module treats a physical allocation as a bounded source capability: a live physical address alone
cannot justify translating a use of a different QEC band. `permits` (sound by `permits_sound`) checks
that a requested band is a prefix of an allocation with the same source base and a proved bounded
`width`, using the comparisons `countFits` and `normalizedFits`. These rules check each local band once
and reuse the resulting containment for every operand (`keys_contained`, `excludes_other`,
`spill_refused`, `resolve_sound`), independently of clocks and machine limits. The small comparison is
deliberately incomplete: unproved symbolic inequalities are refused.
-/

namespace FormalRV.Compile.AllocationExtent

open FormalRV.QEC.Parametric FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamQEC.Syntax (Band)

/-- Input expressions have already been normalized by their respective artifact reader. -/
def countFits (used available : IdxExpr) : Bool :=
  decide (used = available) || match used, available with
    | .lit n, .lit capacity => decide (n ≤ capacity)
    | _, _ => false

theorem countFits_sound (used available : IdxExpr) (env : String → Nat)
    (accepted : countFits used available = true) : used.eval env ≤ available.eval env := by
  simp only [countFits, Bool.or_eq_true, decide_eq_true_eq] at accepted
  rcases accepted with same | literals
  · simp [same]
  · cases used <;> cases available <;> simp_all [nexpr_eval]

/-- Reuse the sum normalizer to orient literal coefficients consistently, including a lone
product. Adding zero changes no value and avoids a separate arithmetic equivalence engine. -/
def normalizedCount (e : IdxExpr) : IdxExpr :=
  IndexNormalization.normalize (.add (ArtifactSurface.foldIndex e) (.lit 0))

theorem normalizedCount_eval (e : IdxExpr) (env : String → Nat) :
    (normalizedCount e).eval env = e.eval env := by
  simp [normalizedCount, IndexNormalization.normalize_correct,
    ArtifactSurface.foldIndex_correct, nexpr_eval]

def normalizedFits (used available : IdxExpr) : Bool :=
  countFits (normalizedCount used) (normalizedCount available)

theorem normalizedFits_sound (used available : IdxExpr) (env : String → Nat)
    (accepted : normalizedFits used available = true) : used.eval env ≤ available.eval env := by
  simpa only [normalizedCount_eval] using! countFits_sound _ _ env accepted

/-- Full half-open extent, with the repository's proved arithmetic normalization. -/
def width (band : Band) : IdxExpr := ArtifactSurface.foldIndex (.sub band.hi band.lo)

theorem width_eval (band : Band) (env : String → Nat) :
    (width band).eval env = band.hi.eval env - band.lo.eval env := by
  simp [width, ArtifactSurface.foldIndex_correct, nexpr_eval]

/-- A prefix of this allocation must have the same source base and a proved bounded width. -/
def permits (allocation requested : Band) : Bool :=
  decide (allocation.lo = requested.lo) && normalizedFits (width requested) (width allocation)

theorem permits_sound (allocation requested : Band) (env : String → Nat)
    (accepted : permits allocation requested = true) :
    allocation.lo.eval env = requested.lo.eval env ∧
      requested.hi.eval env - requested.lo.eval env ≤
        allocation.hi.eval env - allocation.lo.eval env := by
  simp only [permits, Bool.and_eq_true, decide_eq_true_eq] at accepted
  refine ⟨congrArg (fun index ↦ index.eval env) accepted.1, ?_⟩
  simpa only [width_eval] using! normalizedFits_sound _ _ env accepted.2

/-- Every emitted operand belongs to the very allocation used to resolve its source band. -/
theorem keys_contained (allocation requested : Band) (base : IdxExpr) (env : String → Nat)
    (accepted : permits allocation requested = true) :
    siteKeysAt env 1 (SystemSites.encode .anc base (width requested)) ⊆
      siteKeysAt env 1 (SystemSites.encode .anc base (width allocation)) := by
  intro key member
  rw [SystemSites.mem_keys] at member ⊢
  have bound := (permits_sound allocation requested env accepted).2
  simp only [width_eval] at member ⊢
  exact ⟨member.1, member.2.1, by omega⟩

/-- Disjoint ownership survives any checked local borrow, without inspecting its caller. -/
theorem excludes_other (allocation requested : Band) (base : IdxExpr) (env : String → Nat)
    (other : List (Reg × Nat)) (accepted : permits allocation requested = true)
    (apart : List.Disjoint
      (siteKeysAt env 1 (SystemSites.encode .anc base (width allocation))) other) :
    List.Disjoint (siteKeysAt env 1 (SystemSites.encode .anc base (width requested))) other := by
  intro key used foreign
  exact apart (keys_contained allocation requested base env accepted used) foreign

/-- A check outside the capability is rejected even if another allocation makes it live. -/
theorem spill_refused (allocation requested : Band) (base : IdxExpr) (env : String → Nat)
    (key : Reg × Nat)
    (used : key ∈ siteKeysAt env 1 (SystemSites.encode .anc base (width requested)))
    (outside : key ∉ siteKeysAt env 1 (SystemSites.encode .anc base (width allocation))) :
    permits allocation requested = false := by
  cases accepted : permits allocation requested
  · rfl
  · exact False.elim (outside (keys_contained allocation requested base env accepted used))

/-- Width metadata is tied to its original physical base; stale metadata cannot authorize a use. -/
def resolve (entry : Option (IdxExpr × IdxExpr)) (base used : IdxExpr) : Option IdxExpr :=
  match entry with
  | some (bound, capacity) =>
    if bound = base ∧ normalizedFits used capacity = true then some base else none
  | none => none

theorem resolve_sound (entry : Option (IdxExpr × IdxExpr)) (base used result : IdxExpr)
    (env : String → Nat) (accepted : resolve entry base used = some result) :
    result = base ∧ ∃ capacity, entry = some (base, capacity) ∧
      used.eval env ≤ capacity.eval env := by
  cases entry with
  | none => simp [resolve] at accepted
  | some entry =>
    obtain ⟨bound, capacity⟩ := entry
    simp only [resolve] at accepted
    split at accepted
    · rename_i valid
      cases Option.some.inj accepted
      exact ⟨rfl, capacity, by rw [valid.1], normalizedFits_sound _ _ env valid.2⟩
    · contradiction

#verify_clean normalizedCount_eval
#verify_clean normalizedFits_sound
#verify_clean countFits_sound
#verify_clean width_eval
#verify_clean permits_sound
#verify_clean keys_contained
#verify_clean excludes_other
#verify_clean spill_refused
#verify_clean resolve_sound

end FormalRV.Compile.AllocationExtent
