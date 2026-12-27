import FormalRV.Compile.Lowering.Resources.ScopedParentCount
import FormalRV.Compile.Execution.SurgeryEmission

/-!
# Depth-aware logical-factor relocation

This module defines depth-aware logical-factor relocation (`factor`, `target`), matching the factor action of
OCaml `shift_lanc`; `family` and `metadata` show the relocation keeps the operand metadata. A whole operand
list retains its exact distinct-parent count when the imported and local allocation regions are separately
coherent and the new region starts after every import (`Regions`, `ImportsBelow`, `exact_count`,
`exact_parents`, `staged_parents`, `exact_width`, `checked`). These are allocation facts, not a supplied
equality of the two parent counts.
-/

namespace FormalRV.Compile.LogicalRelocation

open FormalRV.QParamQEC.Syntax (LFactor LTarget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

def factor (base : IdxExpr) (above : Nat) (f : LFactor) : LFactor :=
  if f.lfam = "LogicalAncilla" ∧ above < f.boundDepth then
    { f with patch := .add base f.patch }
  else f

def target (base : IdxExpr) (above : Nat) (xs : LTarget) : LTarget :=
  xs.map (factor base above)

theorem family (base : IdxExpr) (above : Nat) (f : LFactor) :
    (factor base above f).lfam = f.lfam := by unfold factor; split <;> rfl

theorem metadata (base : IdxExpr) (above : Nat) (f : LFactor) :
    (factor base above f).logical = f.logical ∧
      (factor base above f).lkind = f.lkind ∧
      (factor base above f).boundDepth = f.boundDepth := by
  unfold factor; split <;> exact ⟨rfl, rfl, rfl⟩

/-- Intermediate shifts retain lexical origins even when enclosing scopes still share local
indices. They must not be interpreted as final addressed parent sets yet. -/
def shiftedKey (base above : Nat) (x : ScopedParentCount.Origin × Nat) :
    ScopedParentCount.Origin × Nat :=
  (x.1, if x.1.1 = "LogicalAncilla" ∧ above < x.1.2 then base + x.2 else x.2)

theorem key_factor (env : Environment) (base : IdxExpr) (above : Nat) (f : LFactor) :
    ScopedParentCount.key env (factor base above f) =
      shiftedKey (env.eval base) above (ScopedParentCount.key env f) := by
  by_cases logical : f.lfam = "LogicalAncilla" <;> by_cases depth : above < f.boundDepth <;>
    simp [ScopedParentCount.key, ScopedParentCount.origin, factor, shiftedKey, logical, depth,
      Environment.eval, nexpr_eval]

theorem shiftedKey_injective (base above : Nat) : Function.Injective (shiftedKey base above) := by
  intro a b same
  have origin : a.1 = b.1 := by
    have first := congrArg Prod.fst same
    exact first
  have index := congrArg Prod.snd same
  dsimp [shiftedKey] at index
  rw [origin] at index
  have second : a.2 = b.2 := by split at index <;> omega
  exact Prod.ext origin second

/-- Scope-aware parent demand survives every intermediate logical shift without any freshness
premise. Freshness is needed only when erasing the origins at the final addressing boundary. -/
theorem scoped_count (env : Environment) (base : IdxExpr) (above : Nat) (xs : LTarget) :
    env.eval (ScopedParentCount.count [] (target base above xs)) =
      env.eval (ScopedParentCount.count [] xs) := by
  rw [ScopedParentCount.exact_count, ScopedParentCount.exact_count]
  have shape : (target base above xs).map (ScopedParentCount.key env) =
      (xs.map (ScopedParentCount.key env)).map (shiftedKey (env.eval base) above) := by
    simp [target, List.map_map, key_factor]
  rw [shape]
  have mapped : ((xs.map (ScopedParentCount.key env)).map
      (shiftedKey (env.eval base) above)).toFinset =
      (xs.map (ScopedParentCount.key env)).toFinset.image (shiftedKey (env.eval base) above) := by
    ext x
    simp
  rw [mapped]
  exact Finset.card_image_of_injective _ (shiftedKey_injective _ _)

def stages : List (IdxExpr × Nat) → LTarget → LTarget
  | [], xs => xs
  | (base, above) :: rest, xs => stages rest (target base above xs)

theorem stages_count (env : Environment) (shifts : List (IdxExpr × Nat)) (xs : LTarget) :
    env.eval (ScopedParentCount.count [] (stages shifts xs)) =
      env.eval (ScopedParentCount.count [] xs) := by
  induction shifts generalizing xs with
  | nil => rfl
  | cons shift rest ih => rw [stages, ih, scoped_count]

/-- Two already positioned regions may share temporary indices with each other. Within either
region, distinct logical allocation depths must already denote distinct physical blocks. -/
def Regions (env : Environment) (above : Nat) (xs : LTarget) : Prop :=
  ∀ f ∈ xs, ∀ g ∈ xs, f.lfam = "LogicalAncilla" → g.lfam = "LogicalAncilla" →
    (above < f.boundDepth ↔ above < g.boundDepth) →
    env.eval f.patch = env.eval g.patch → f.boundDepth = g.boundDepth

def ImportsBelow (env : Environment) (above : Nat) (base : IdxExpr) (xs : LTarget) : Prop :=
  ∀ f ∈ xs, f.lfam = "LogicalAncilla" → f.boundDepth ≤ above →
    env.eval f.patch < env.eval base

/-- Allocation coherence, including nested depths, gives both preservation and reflection of
parent aliases. No commutation or independence of distinct operands is assumed. -/
theorem keys (env : Environment) (above : Nat) (base : IdxExpr) (xs : LTarget)
    (regions : Regions env above xs) (imports : ImportsBelow env above base xs)
    (f : LFactor) (hf : f ∈ xs) (g : LFactor) (hg : g ∈ xs) :
    ScopedParentCount.key env f = ScopedParentCount.key env g ↔
      ParentCount.key env (factor base above f) = ParentCount.key env (factor base above g) := by
  by_cases same : f.lfam = g.lfam
  · by_cases logical : f.lfam = "LogicalAncilla"
    · have other : g.lfam = "LogicalAncilla" := same.symm.trans logical
      by_cases a : above < f.boundDepth <;> by_cases b : above < g.boundDepth
      · have coherent := regions f hf g hg logical other (by simp [a, b])
        simp only [ScopedParentCount.key, ScopedParentCount.origin, logical, other,
          ↓reduceIte, Prod.mk.injEq, true_and, ParentCount.key, factor, a, b,
          and_self, Environment.eval, nexpr_eval, Nat.add_left_cancel_iff]
        exact ⟨And.right, fun h ↦ ⟨coherent h, h⟩⟩
      · have below := imports g hg other (by omega)
        simp only [Environment.eval] at below
        simp only [ScopedParentCount.key, ScopedParentCount.origin, logical, other,
          ↓reduceIte, Prod.mk.injEq, true_and, ParentCount.key, factor, a, b,
          and_self, and_false, Environment.eval, nexpr_eval]
        constructor <;> intro h <;> omega
      · have below := imports f hf logical (by omega)
        simp only [Environment.eval] at below
        simp only [ScopedParentCount.key, ScopedParentCount.origin, logical, other,
          ↓reduceIte, Prod.mk.injEq, true_and, ParentCount.key, factor, a, b,
          and_self, and_false, Environment.eval, nexpr_eval]
        constructor <;> intro h <;> omega
      · have coherent := regions f hf g hg logical other (by simp [a, b])
        simp only [ScopedParentCount.key, ScopedParentCount.origin, logical, other,
          ↓reduceIte, Prod.mk.injEq, true_and, ParentCount.key, factor, a, b,
          and_false]
        exact ⟨And.right, fun h ↦ ⟨coherent h, h⟩⟩
    · have other : g.lfam ≠ "LogicalAncilla" := by simpa [← same] using! logical
      simp [ScopedParentCount.key, ScopedParentCount.origin, ParentCount.key, factor,
        other, same]
  · have sourceDifferent : ScopedParentCount.key env f ≠ ScopedParentCount.key env g := by
      intro h
      exact same (congrArg (fun x ↦ x.1.1) h)
    have targetDifferent : ParentCount.key env (factor base above f) ≠
        ParentCount.key env (factor base above g) := by
      intro h
      exact same (by simpa only [ParentCount.key, family] using! congrArg Prod.fst h)
    simp [sourceDifferent, targetDifferent]

/-- Equality of parent identities is enough for the exact symbolic counter, with duplicates
in either the prefix or the target. This is used with the derived relocation identity above. -/
theorem count_transport (env : Environment) (move : LFactor → LFactor) (domain : LTarget)
    (aliases : ∀ f ∈ domain, ∀ g ∈ domain,
      ScopedParentCount.key env f = ScopedParentCount.key env g ↔
        ParentCount.key env (move f) = ParentCount.key env (move g))
    (seen xs : LTarget) (hs : ∀ f ∈ seen, f ∈ domain) (hx : ∀ f ∈ xs, f ∈ domain) :
    env.eval (ScopedParentCount.count seen xs) =
      env.eval (ParentCount.count (seen.map move) (xs.map move)) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons f xs ih =>
      have hf := hx f (by simp)
      have membership : ScopedParentCount.key env f ∈ seen.map (ScopedParentCount.key env) ↔
          ParentCount.key env (move f) ∈ (seen.map move).map (ParentCount.key env) := by
        simp only [List.map_map, List.mem_map, Function.comp_apply]
        constructor
        · rintro ⟨g, hg, equal⟩
          exact ⟨g, hg, (aliases f hf g (hs g hg)).mp equal.symm |>.symm⟩
        · rintro ⟨g, hg, equal⟩
          exact ⟨g, hg, (aliases f hf g (hs g hg)).mpr equal.symm |>.symm⟩
      change env.eval (ScopedParentCount.first f seen) +
          env.eval (ScopedParentCount.count (f :: seen) xs) =
        env.eval (ParentCount.first (move f) (seen.map move)) +
          env.eval (ParentCount.count (move f :: seen.map move) (xs.map move))
      simp only [ScopedParentCount.first_eval, ParentCount.first_eval, membership]
      congr 1
      apply ih (f :: seen)
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hf
        · exact hs g hg
      · intro g hg
        exact hx g (by simp [hg])

theorem exact_count (env : Environment) (above : Nat) (base : IdxExpr) (xs : LTarget)
    (regions : Regions env above xs) (imports : ImportsBelow env above base xs) :
    env.eval (ScopedParentCount.count [] xs) =
      env.eval (ParentCount.count [] (target base above xs)) :=
  count_transport env (factor base above) xs (keys env above base xs regions imports)
    [] xs (by simp) (by simp)

theorem exact_parents (env : Environment) (above : Nat) (base : IdxExpr) (xs : LTarget)
    (regions : Regions env above xs) (imports : ImportsBelow env above base xs) :
    env.eval (ScopedParentCount.count [] xs) =
      (TranslationValidation.parents env (target base above xs)).length := by
  rw [exact_count env above base xs regions imports, ParentCount.exact_count]

/-- Any finite nesting of intermediate shifts composes with the final allocation boundary. -/
theorem staged_parents (env : Environment) (shifts : List (IdxExpr × Nat))
    (above : Nat) (base : IdxExpr) (xs : LTarget)
    (regions : Regions env above (stages shifts xs))
    (imports : ImportsBelow env above base (stages shifts xs)) :
    (TranslationValidation.parents env (target base above (stages shifts xs))).length =
      env.eval (ScopedParentCount.count [] xs) := by
  rw [← exact_parents env above base (stages shifts xs) regions imports, stages_count]
/-- Per-depth allocation intervals imply the region coherence used by relocation. Only
intervals in the same coordinate region must be disjoint before the outer shift. -/
theorem regions_of_bands (env : Environment) (above : Nat) (xs : LTarget)
    (bands : Nat → Nat × Nat)
    (inside : ∀ f ∈ xs, f.lfam = "LogicalAncilla" →
      (bands f.boundDepth).1 ≤ env.eval f.patch ∧ env.eval f.patch < (bands f.boundDepth).2)
    (separated : ∀ a b, a ≠ b → (above < a ↔ above < b) →
      TranslationValidation.disjoint (bands a) (bands b)) : Regions env above xs := by
  intro f hf g hg logical other same equal
  by_contra different
  have a := inside f hf logical
  have b := inside g hg other
  rcases separated f.boundDepth g.boundDepth different same with h | h <;> omega

/-- The caller reservation, rather than the active-port count, bounds imported addresses. -/
theorem imports_at_slot (env : Environment) (above : Nat) (base pitch trip : IdxExpr)
    (xs : LTarget) (imports : ImportsBelow env above base xs) :
    ImportsBelow env above (.add base (.mul trip pitch)) xs := by
  intro f hf logical old
  have bound := imports f hf logical old
  change env.eval f.patch < env.eval base + env.eval trip * env.eval pitch
  omega

/-- The exact R1 parent count holds at every symbolic loop slot, for arbitrary table values. -/
theorem slot_parents (env : Environment) (above : Nat) (base pitch trip : IdxExpr)
    (xs : LTarget) (regions : Regions env above xs) (imports : ImportsBelow env above base xs) :
    env.eval (ScopedParentCount.count [] xs) =
      (TranslationValidation.parents env
        (target (.add base (.mul trip pitch)) above xs)).length :=
  exact_parents env above _ xs regions (imports_at_slot env above base pitch trip xs imports)

/-- R1's temporary-scope demand, before moving operands into their enclosing allocation slot. -/
def width (code : FormalRV.QParamQEC.Syntax.CodeBlock) (xs : LTarget) : IdxExpr :=
  .mul (ScopedParentCount.count [] xs) (.lit (code.d * code.stabs.length))

theorem exact_width (code : FormalRV.QParamQEC.Syntax.CodeBlock) (env : Environment)
    (above : Nat) (base : IdxExpr) (xs : LTarget)
    (regions : Regions env above xs) (imports : ImportsBelow env above base xs) :
    env.eval (width code xs) =
      (TranslationValidation.parents env (target base above xs)).length *
        code.d * code.stabs.length := by
  change env.eval (ScopedParentCount.count [] xs) * (code.d * code.stabs.length) = _
  rw [exact_parents env above base xs regions imports, Nat.mul_assoc]

/-- Construct the checked merge/extract/decode/split protocol with the original scope-aware
width expression and the relocated operands. Parent-width correctness is a conclusion. -/
theorem checked (code : FormalRV.QParamQEC.Syntax.CodeBlock) (env : Environment)
    (above : Nat) (base : IdxExpr) (xs : LTarget) (typeName blockName : String)
    (physical syndrome record : IdxExpr) (decls : List (String × String × Nat))
    (regions : Regions env above xs) (imports : ImportsBelow env above base xs)
    (positive : 0 < code.k) (rounds : 0 < code.d) (nonempty : xs ≠ [])
    (declared : (typeName, code.name, xs.length) ∈ decls)
    (commuting : (TranslationValidation.groundTarget env (target base above xs)).Pairwise
      TranslationValidation.factorsCommute)
    (logical : ∀ f ∈ xs, env.eval f.logical < code.k)
    (priorPhysical : ∀ old ∈ env.usedAncilla, old.2 ≤ env.eval physical)
    (priorRecord : ∀ old ∈ env.usedRecord, old.2 ≤ env.eval record)
    (priorSyndrome : ∀ old ∈ env.usedSyndrome, old.2 ≤ env.eval syndrome) :
    (SurgeryEmission.emit code (target base above xs) typeName blockName
      physical syndrome record (width code xs)).check code decls env = true := by
  apply SurgeryEmission.checked code (target base above xs) typeName blockName
    physical syndrome record (width code xs) env decls positive rounds
  · simpa [target] using! nonempty
  · simpa [target] using! declared
  · exact commuting
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    simpa only [(metadata base above g).1] using! logical g hg
  · exact exact_width code env above base xs regions imports
  · exact priorPhysical
  · exact priorRecord
  · exact priorSyndrome
#verify_clean family
#verify_clean metadata
#verify_clean key_factor
#verify_clean shiftedKey_injective
#verify_clean scoped_count
#verify_clean stages_count
#verify_clean staged_parents
#verify_clean keys
#verify_clean count_transport
#verify_clean exact_count
#verify_clean exact_parents
#verify_clean regions_of_bands
#verify_clean imports_at_slot
#verify_clean slot_parents
#verify_clean exact_width
#verify_clean checked

end FormalRV.Compile.LogicalRelocation
