import FormalRV.Compile.Validation.FrameComposition
import FormalRV.Compile.Validation.ParentCount

/-!
# Relocating virtual resources in a resource frame

This module relocates virtual resources without changing scalar evaluation or code metadata (`band`, `parent`,
`port`, `factor`, `environment`, `eval`). The selected logical family moves injectively (`parent_injective`),
and distinct parents and commuting operands are preserved (`ground_factor`, `ground_target`, `commute`,
`commuting`, `parent_key`, `parent_count`, `logical`). Physical, record and syndrome histories move in
separate namespaces, and `disjoint_band` shows a shifted band keeps disjointness.
-/

namespace FormalRV.Compile.ResourceFrame

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation ValidationTraversal

def band (base : Nat) (b : Nat × Nat) : Nat × Nat := (base + b.1, base + b.2)

def parent (base : Nat) (family : String) (p : String × Nat) : String × Nat :=
  (p.1, if p.1 = family then base + p.2 else p.2)

def port (base : Nat) (family : String) (p : String × Nat × Nat) : String × Nat × Nat :=
  (p.1, (parent base family (p.1, p.2.1)).2, p.2.2)

def factor (base : Nat) (family : String) (f : GroundFactor) : GroundFactor :=
  (f.1, (parent base family (f.1, f.2.1)).2, f.2.2.1, f.2.2.2)

def environment (frame : CallFrame) (family : String) (env : Environment) : Environment :=
  { env with
    ancilla := fun i ↦ (env.ancilla i).map (port frame.logical family)
    usedAncilla := env.usedAncilla.map (band frame.physical)
    usedRecord := env.usedRecord.map (band frame.record)
    usedSyndrome := env.usedSyndrome.map (band frame.syndrome) }

theorem eval (frame : CallFrame) (family : String) (env : Environment) (i : IdxExpr) :
    (environment frame family env).eval i = env.eval i := rfl

theorem parent_injective (base : Nat) (family : String) :
    Function.Injective (parent base family) := by
  intro a b same
  have first := congrArg (fun p : String × Nat ↦ p.1) same
  change a.1 = b.1 at first
  have second := congrArg Prod.snd same
  dsimp [parent] at second
  rw [first] at second
  have indices : a.2 = b.2 := by split at second <;> omega
  exact Prod.ext first indices

theorem disjoint_band (base : Nat) (a b : Nat × Nat) :
    disjoint (band base a) (band base b) ↔ disjoint a b := by
  simp [disjoint, band]

theorem ground_factor (env : Environment) (frame : CallFrame) (family : String) (f : LFactor) :
    groundFactor (environment frame family env) (frame.factor family f) =
      factor frame.logical family (groundFactor env f) := by
  by_cases same : f.lfam = family <;>
    simp [CallFrame.factor, factor, parent, groundFactor, same,
      Environment.eval, nexpr_eval, environment]

theorem ground_target (env : Environment) (frame : CallFrame) (family : String) (fs : LTarget) :
    groundTarget (environment frame family env) (frame.target family fs) =
      (groundTarget env fs).map (factor frame.logical family) := by
  simp only [groundTarget, CallFrame.target, List.map_map, Function.comp_def, ground_factor]

theorem commute (base : Nat) (family : String) (a b : GroundFactor) :
    factorsCommute (factor base family a) (factor base family b) ↔ factorsCommute a b := by
  rcases a with ⟨af, ab, al, ak⟩
  rcases b with ⟨bf, bb, bl, bk⟩
  by_cases ha : af = family <;> by_cases hb : bf = family <;>
    simp [factor, parent, factorsCommute, ha, hb, Prod.mk.injEq]
  simp [Ne.symm hb]

theorem commuting (env : Environment) (frame : CallFrame) (family : String) (fs : LTarget)
    (valid : (groundTarget env fs).Pairwise factorsCommute) :
    (groundTarget (environment frame family env) (frame.target family fs)).Pairwise
      factorsCommute := by
  rw [ground_target, List.pairwise_map]
  exact valid.imp (fun {a b} h ↦ (commute _ _ a b).mpr h)

theorem parent_key (env : Environment) (frame : CallFrame) (family : String) (f : LFactor) :
    ((frame.factor family f).lfam, (environment frame family env).eval
      (frame.factor family f).patch) = parent frame.logical family (f.lfam, env.eval f.patch) := by
  have same := ground_factor env frame family f
  exact congrArg (fun x : GroundFactor ↦ (x.1, x.2.1)) same

private theorem dedup_card (xs : List (String × Nat)) :
    xs.eraseDups.length = xs.toFinset.card := by
  simpa [List.eraseDups, List.eraseDupsBy] using!
    ParentCount.dedup_loop_card xs [] (by simp)

theorem parent_count (env : Environment) (frame : CallFrame) (family : String) (fs : LTarget) :
    (parents (environment frame family env) (frame.target family fs)).length =
      (parents env fs).length := by
  simp only [parents, dedup_card, CallFrame.target, List.map_map, Function.comp_def, parent_key]
  have shape : (fs.map (fun f ↦ parent frame.logical family (f.lfam, env.eval f.patch))).toFinset =
      (fs.map (fun f ↦ (f.lfam, env.eval f.patch))).toFinset.image
        (parent frame.logical family) := by
    ext x
    simp
  rw [shape]
  exact Finset.card_image_of_injective _ (parent_injective _ _)

theorem logical (env : Environment) (frame : CallFrame) (family : String) (fs : LTarget)
    (k : Nat) :
    (∀ f ∈ frame.target family fs, (environment frame family env).eval f.logical < k) ↔
      ∀ f ∈ fs, env.eval f.logical < k := by
  have same (f : LFactor) : (frame.factor family f).logical = f.logical := by
    unfold CallFrame.factor
    split <;> rfl
  simp only [CallFrame.target, List.forall_mem_map, same, eval]

#verify_clean eval
#verify_clean parent_injective
#verify_clean disjoint_band
#verify_clean ground_factor
#verify_clean ground_target
#verify_clean commute
#verify_clean commuting
#verify_clean parent_key
#verify_clean parent_count
#verify_clean logical

end FormalRV.Compile.ResourceFrame
