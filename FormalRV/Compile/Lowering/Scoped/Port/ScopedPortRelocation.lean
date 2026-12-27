import FormalRV.Compile.Lowering.Walk.FactorCompilation
import FormalRV.Compile.Lowering.Resources.LogicalRelocation

/-!
# Allocation-depth preserving prepared-port lookup

This module defines prepared-port exports tagged with their allocation depth (`Export`), the lookup `resolve`
and factor lowering `lower`. Erasure recovers the existing checked lookup (`erase_prepare`, `resolve_erase`,
`lower_erase`), while relocation commutes with successful lookup and factor lowering (`resolve_move`,
`lower_move`, `relocation`). Barriers retain their original meaning; adding an origin cannot make an uncertain
lookup succeed. `sound`, `list_sound`, `Bounded` and `prepared_bounds` give soundness and band bounds of the
lowered factors.
-/

namespace FormalRV.Compile.ScopedPortRelocation

open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (CodeBlock LFactor)
open FormalRV.QParamPPM
open TranslationValidation (Environment)

attribute [local simp] Except.map Except.pure Pure.pure Bind.bind Except.bind

structure Export where
  entry : SymbolicPorts.Export
  depth : Nat

def erase (exports : List Export) : List SymbolicPorts.Export := exports.map Export.entry

def prepare (depth : Nat) (certain : Bool) (source patch : IdxExpr) (count : Nat) :
    List Export := (PortPreparation.exports certain source patch count).map (⟨·, depth⟩)

theorem erase_prepare (depth : Nat) (certain : Bool) (source patch : IdxExpr) (count : Nat) :
    erase (prepare depth certain source patch count) =
      PortPreparation.exports certain source patch count := by
  simp [erase, prepare, List.map_map, Function.comp_def]

def resolve (index : IdxExpr) : List Export → Except Unit (IdxExpr × Nat)
  | [] => .error ()
  | ⟨.prepared source patch, depth⟩ :: rest =>
      match SymbolicRecordLookup.compare source index with
      | .same _ => .ok (patch, depth)
      | .apart _ => resolve index rest
      | .unknown => .error ()
  | ⟨.barrier (some source), _⟩ :: rest =>
      match SymbolicRecordLookup.compare source index with
      | .apart _ => resolve index rest
      | _ => .error ()
  | ⟨.barrier none, _⟩ :: _ => .error ()

theorem resolve_erase (index : IdxExpr) (exports : List Export) :
    (resolve index exports).map Prod.fst = SymbolicPorts.resolve index (erase exports) := by
  induction exports with
  | nil => rfl
  | cons e rest ih =>
      obtain ⟨entry, depth⟩ := e
      cases entry with
      | prepared source patch =>
          cases h : SymbolicRecordLookup.compare source index <;>
            simp [resolve, erase, SymbolicPorts.resolve, h] at ih ⊢
          exact ih
      | barrier source =>
          cases source with
          | none => rfl
          | some source =>
              cases h : SymbolicRecordLookup.compare source index <;>
                simp [resolve, erase, SymbolicPorts.resolve, h] at ih ⊢
              exact ih

theorem resolve_member (index patch : IdxExpr) (depth : Nat) (exports : List Export)
    (accepted : resolve index exports = .ok (patch, depth)) :
    ∃ source, ⟨.prepared source patch, depth⟩ ∈ exports := by
  induction exports with
  | nil => cases accepted
  | cons e rest ih =>
      obtain ⟨entry, origin⟩ := e
      cases entry with
      | prepared source allocated =>
          cases h : SymbolicRecordLookup.compare source index with
          | same law =>
              have equal : allocated = patch ∧ origin = depth := by
                simpa [resolve, h] using! accepted
              obtain ⟨rfl, rfl⟩ := equal
              exact ⟨source, by simp⟩
          | apart law =>
              obtain ⟨s, hs⟩ := ih (by simpa [resolve, h] using! accepted)
              exact ⟨s, by simp [hs]⟩
          | unknown => simp [resolve, h] at accepted
      | barrier source =>
          cases source with
          | none => cases accepted
          | some source =>
              cases h : SymbolicRecordLookup.compare source index with
              | apart law =>
                  obtain ⟨s, hs⟩ := ih (by simpa [resolve, h] using! accepted)
                  exact ⟨s, by simp [hs]⟩
              | same law => simp [resolve, h] at accepted
              | unknown => simp [resolve, h] at accepted

def movePair (base : IdxExpr) (above : Nat) (p : IdxExpr × Nat) : IdxExpr × Nat :=
  (if above < p.2 then .add base p.1 else p.1, p.2)

def move (base : IdxExpr) (above : Nat) (e : Export) : Export :=
  match e.entry with
  | .prepared source patch =>
      ⟨.prepared source (movePair base above (patch, e.depth)).1, e.depth⟩
  | .barrier _ => e

theorem resolve_move (index base : IdxExpr) (above : Nat) (exports : List Export) :
    resolve index (exports.map (move base above)) =
      (resolve index exports).map (movePair base above) := by
  induction exports with
  | nil => rfl
  | cons e rest ih =>
      obtain ⟨entry, depth⟩ := e
      cases entry with
      | prepared source patch =>
          cases h : SymbolicRecordLookup.compare source index <;>
            simp [resolve, move, h, movePair, ih]
      | barrier source =>
          cases source with
          | none => rfl
          | some source =>
              cases h : SymbolicRecordLookup.compare source index <;>
                simp [resolve, move, h, ih]

def lower (code : CodeBlock) (dataFamily : String) (base : IdxExpr)
    (exports : List Export) (source : PFactorS) : Except Unit LFactor := do
  let some index := SourceIndex.lower source.qubit | .error ()
  match source.reg with
  | .q => return ⟨dataFamily, .div (.add base index) (.lit code.k),
      .mod (.add base index) (.lit code.k), source.kind, 0⟩
  | .anc =>
      let port ← resolve index exports
      return ⟨"LogicalAncilla", port.1, .lit 0, source.kind, port.2⟩

theorem lower_erase (code : CodeBlock) (dataFamily : String) (base : IdxExpr)
    (exports : List Export) (source : PFactorS) :
    (lower code dataFamily base exports source).map (fun f ↦ { f with boundDepth := 0 }) =
      FactorCompilation.lower code dataFamily "LogicalAncilla" base (erase exports) source := by
  cases hi : SourceIndex.lower source.qubit with
  | none => simp [lower, FactorCompilation.lower, hi]
  | some index =>
      cases reg : source.reg with
      | q => simp [lower, FactorCompilation.lower, hi, reg]
      | anc =>
          have erased := resolve_erase index exports
          cases hp : resolve index exports <;>
            simp [hp] at erased <;>
            simp [lower, FactorCompilation.lower, hi, reg, hp, ← erased]

theorem lower_move (code : CodeBlock) (dataFamily : String) (base offset : IdxExpr)
    (above : Nat) (exports : List Export) (source : PFactorS) :
    lower code dataFamily base (exports.map (move offset above)) source =
      (lower code dataFamily base exports source).map (LogicalRelocation.factor offset above) := by
  cases hi : SourceIndex.lower source.qubit with
  | none => simp [lower, hi]
  | some index =>
      cases reg : source.reg with
      | q => simp [lower, hi, reg, LogicalRelocation.factor]
      | anc =>
          rw [lower, hi]
          simp only [reg]
          rw [resolve_move]
          cases hp : resolve index exports with
          | error e => simp [lower, hi, reg, hp]
          | ok port =>
              obtain ⟨patch, depth⟩ := port
              by_cases shifted : above < depth <;>
                simp [lower, hi, reg, hp, movePair, LogicalRelocation.factor, shifted]

theorem sound (code : CodeBlock) (positive : 0 < code.k) (env : Environment)
    (ctx : Instrument.Context) (cursor : GuardedPreparationCursor.Cursor) (base : IdxExpr)
    (exports : List Export)
    (scope : FactorCompilation.Scope env ctx cursor base (erase exports))
    (family : cursor.family = "LogicalAncilla") (source : PFactorS) (target : LFactor)
    (accepted : lower code cursor.addressing.dataFamily base exports source = .ok target) :
    ExecutionMatch.groundSourceFactor code cursor.addressing ctx source =
      some (TranslationValidation.groundFactor env target) := by
  have erased := lower_erase code cursor.addressing.dataFamily base exports source
  rw [accepted] at erased
  have checked : FactorCompilation.lower code cursor.addressing.dataFamily cursor.family base
      (erase exports) source = .ok { target with boundDepth := 0 } := by
    rw [family]
    exact erased.symm
  exact FactorCompilation.sound code positive env ctx cursor base (erase exports) scope source
    { target with boundDepth := 0 } checked

theorem list_move (code : CodeBlock) (dataFamily : String) (base offset : IdxExpr)
    (above : Nat) (exports : List Export) (source : List PFactorS) :
    source.mapM (lower code dataFamily base (exports.map (move offset above))) =
      (source.mapM (lower code dataFamily base exports)).map
        (LogicalRelocation.target offset above) := by
  induction source with
  | nil => rfl
  | cons f fs ih =>
      simp only [List.mapM_cons, lower_move, ih]
      cases hh : lower code dataFamily base exports f <;>
        cases ht : fs.mapM (lower code dataFamily base exports) <;>
        simp [Except.map, Bind.bind, Except.bind, LogicalRelocation.target]

def stages : List (IdxExpr × Nat) → List Export → List Export
  | [], exports => exports
  | (base, above) :: rest, exports => stages rest (exports.map (move base above))

theorem list_stages (code : CodeBlock) (dataFamily : String) (base : IdxExpr)
    (shifts : List (IdxExpr × Nat)) (exports : List Export) (source : List PFactorS) :
    source.mapM (lower code dataFamily base (stages shifts exports)) =
      (source.mapM (lower code dataFamily base exports)).map
        (LogicalRelocation.stages shifts) := by
  induction shifts generalizing exports with
  | nil =>
      cases h : source.mapM (lower code dataFamily base exports) <;>
        simp [stages, LogicalRelocation.stages, h]
  | cons shift rest ih =>
      obtain ⟨offset, above⟩ := shift
      rw [stages, ih, list_move]
      cases h : source.mapM (lower code dataFamily base exports) <;>
        simp [LogicalRelocation.stages]

theorem list_sound (code : CodeBlock) (positive : 0 < code.k) (env : Environment)
    (ctx : Instrument.Context) (cursor : GuardedPreparationCursor.Cursor) (base : IdxExpr)
    (exports : List Export)
    (scope : FactorCompilation.Scope env ctx cursor base (erase exports))
    (family : cursor.family = "LogicalAncilla") (source : List PFactorS)
    (target : List LFactor)
    (accepted : source.mapM (lower code cursor.addressing.dataFamily base exports) = .ok target) :
    ExecutionMatch.groundSource code cursor.addressing ctx source =
      some (TranslationValidation.groundTarget env target) := by
  induction source generalizing target with
  | nil => cases Except.ok.inj accepted; rfl
  | cons f fs ih =>
      cases hh : lower code cursor.addressing.dataFamily base exports f with
      | error e => simp [List.mapM_cons, hh, Bind.bind, Except.bind] at accepted
      | ok head =>
          cases ht : fs.mapM (lower code cursor.addressing.dataFamily base exports) with
          | error e => simp [List.mapM_cons, hh, ht, Bind.bind, Except.bind] at accepted
          | ok tail =>
              have equal : head :: tail = target := by
                simpa [List.mapM_cons, hh, ht, Bind.bind, Except.bind] using! accepted
              subst target
              have first := sound code positive env ctx cursor base exports scope family f head hh
              have rest := ih tail ht
              change fs.mapM (ExecutionMatch.groundSourceFactor code cursor.addressing ctx) =
                some (TranslationValidation.groundTarget env tail) at rest
              simp [ExecutionMatch.groundSource, TranslationValidation.groundTarget,
                List.mapM_cons, first, rest]

theorem prepared_bounds (env : Environment) (certain : Bool) (source patch : IdxExpr)
    (count : Nat) (s p : IdxExpr)
    (member : SymbolicPorts.Export.prepared s p ∈
      PortPreparation.exports certain source patch count) :
    env.eval patch ≤ env.eval p ∧ env.eval p < env.eval patch + count := by
  induction count generalizing source patch with
  | zero => simp [PortPreparation.exports] at member
  | succ count ih =>
      rcases List.mem_cons.mp member with head | tail
      · cases certain <;> simp only [Bool.false_eq_true, ↓reduceIte] at head
        · cases head
        · cases head
          omega
      · have bounds := ih _ _ tail
        change env.eval patch + 1 ≤ env.eval p ∧
          env.eval p < env.eval patch + 1 + count at bounds
        omega

theorem prepare_bounds (env : Environment) (depth : Nat) (certain : Bool)
    (source patch : IdxExpr) (count : Nat) (s p : IdxExpr) (origin : Nat)
    (member : (⟨.prepared s p, origin⟩ : Export) ∈ prepare depth certain source patch count) :
    origin = depth ∧ env.eval patch ≤ env.eval p ∧ env.eval p < env.eval patch + count := by
  obtain ⟨entry, member, same⟩ := List.mem_map.mp member
  have e := congrArg Export.entry same
  have d := congrArg Export.depth same
  dsimp at e d
  subst entry
  exact ⟨d.symm, prepared_bounds env certain source patch count s p member⟩

theorem lower_origin (code : CodeBlock) (dataFamily : String) (base : IdxExpr)
    (exports : List Export) (source : PFactorS) (target : LFactor)
    (data : dataFamily ≠ "LogicalAncilla")
    (accepted : lower code dataFamily base exports source = .ok target)
    (logical : target.lfam = "LogicalAncilla") :
    ∃ s, ⟨.prepared s target.patch, target.boundDepth⟩ ∈ exports := by
  cases hi : SourceIndex.lower source.qubit with
  | none => simp [lower, hi] at accepted
  | some index =>
      cases reg : source.reg with
      | q =>
          have equal :
              (⟨dataFamily, .div (.add base index) (.lit code.k),
                .mod (.add base index) (.lit code.k), source.kind, 0⟩ : LFactor) = target := by
            simpa [lower, hi, reg] using! accepted
          subst target
          exact False.elim (data logical)
      | anc =>
          cases hp : resolve index exports with
          | error e => simp [lower, hi, reg, hp] at accepted
          | ok port =>
              have equal :
                  (⟨"LogicalAncilla", port.1, .lit 0, source.kind, port.2⟩ : LFactor) = target := by
                simpa [lower, hi, reg, hp] using! accepted
              subst target
              exact resolve_member index port.1 port.2 exports hp

theorem list_origins (code : CodeBlock) (dataFamily : String) (base : IdxExpr)
    (exports : List Export) (source : List PFactorS) (target : List LFactor)
    (data : dataFamily ≠ "LogicalAncilla")
    (accepted : source.mapM (lower code dataFamily base exports) = .ok target) :
    ∀ f ∈ target, f.lfam = "LogicalAncilla" →
      ∃ s, ⟨.prepared s f.patch, f.boundDepth⟩ ∈ exports := by
  induction source generalizing target with
  | nil => cases Except.ok.inj accepted; simp
  | cons head tail ih =>
      cases hh : lower code dataFamily base exports head with
      | error e => simp [List.mapM_cons, hh] at accepted
      | ok first =>
          cases ht : tail.mapM (lower code dataFamily base exports) with
          | error e => simp [List.mapM_cons, hh, ht] at accepted
          | ok rest =>
              have equal : first :: rest = target := by
                simpa [List.mapM_cons, hh, ht] using! accepted
              subst target
              intro f member logical
              rcases List.mem_cons.mp member with rfl | member
              · exact lower_origin code dataFamily base exports head f data hh logical
              · exact ih rest ht f member logical

def Bounded (env : Environment) (bands : Nat → Nat × Nat) (exports : List Export) : Prop :=
  ∀ s p depth, (⟨.prepared s p, depth⟩ : Export) ∈ exports →
    (bands depth).1 ≤ env.eval p ∧ env.eval p < (bands depth).2

theorem prepare_bounded (env : Environment) (bands : Nat → Nat × Nat) (depth : Nat)
    (certain : Bool) (source patch : IdxExpr) (count : Nat)
    (lo : (bands depth).1 ≤ env.eval patch)
    (hi : env.eval patch + count ≤ (bands depth).2) :
    Bounded env bands (prepare depth certain source patch count) := by
  intro s p origin member
  obtain ⟨rfl, first, last⟩ := prepare_bounds env depth certain source patch count s p origin member
  exact ⟨le_trans lo first, lt_of_lt_of_le last hi⟩

theorem bounded_append (env : Environment) (bands : Nat → Nat × Nat) (first second : List Export)
    (left : Bounded env bands first) (right : Bounded env bands second) :
    Bounded env bands (first ++ second) := by
  intro s p depth member
  rcases List.mem_append.mp member with member | member
  · exact left s p depth member
  · exact right s p depth member

/-- Region and import facts are obtained from the accepted operand lowering and the allocation
ledger. They are not hypotheses about an independently supplied emitted operand list. -/
theorem relocation (code : CodeBlock) (dataFamily : String) (base offset : IdxExpr)
    (above : Nat) (env : Environment) (exports : List Export) (source : List PFactorS)
    (target : List LFactor) (bands : Nat → Nat × Nat)
    (data : dataFamily ≠ "LogicalAncilla")
    (accepted : source.mapM (lower code dataFamily base exports) = .ok target)
    (bounded : Bounded env bands exports)
    (separated : ∀ a b, a ≠ b → (above < a ↔ above < b) →
      TranslationValidation.disjoint (bands a) (bands b))
    (imports : ∀ depth ≤ above, (bands depth).2 ≤ env.eval offset) :
    source.mapM (lower code dataFamily base (exports.map (move offset above))) =
        .ok (LogicalRelocation.target offset above target) ∧
      (TranslationValidation.parents env (LogicalRelocation.target offset above target)).length =
        env.eval (ScopedParentCount.count [] target) := by
  have origins := list_origins code dataFamily base exports source target data accepted
  have inside : ∀ f ∈ target, f.lfam = "LogicalAncilla" →
      (bands f.boundDepth).1 ≤ env.eval f.patch ∧
        env.eval f.patch < (bands f.boundDepth).2 := by
    intro f member logical
    obtain ⟨s, hs⟩ := origins f member logical
    exact bounded s f.patch f.boundDepth hs
  constructor
  · rw [list_move, accepted]
    rfl
  · apply (LogicalRelocation.exact_parents env above offset target
      (LogicalRelocation.regions_of_bands env above target bands inside separated) ?_).symm
    intro f member logical depth
    exact lt_of_lt_of_le (inside f member logical).2 (imports f.boundDepth depth)

#verify_clean erase_prepare
#verify_clean resolve_erase
#verify_clean resolve_member
#verify_clean resolve_move
#verify_clean lower_erase
#verify_clean lower_move
#verify_clean sound
#verify_clean list_move
#verify_clean list_stages
#verify_clean list_sound
#verify_clean prepared_bounds
#verify_clean prepare_bounds
#verify_clean lower_origin
#verify_clean list_origins
#verify_clean prepare_bounded
#verify_clean bounded_append
#verify_clean relocation

end FormalRV.Compile.ScopedPortRelocation
