import FormalRV.Compile.Target.SparseReplayCoverage
import FormalRV.Compile.Execution.Parametric.ParametricExpansion

/-!
# Cursor histories for preparation loops with a fixed pitch

This module constructs cursor histories for preparation loops with a fixed allocation pitch: every iteration
may choose its own species, destination and offset inside the pitch (`history`, `source`, `target`).
`advance_to`, `preparation`, `history_family`, `history_bound` and `range` describe each iteration, and
`constructed` and `continuation` give the complete construction, including empty loops and arbitrary trip
counts, and derive producer acceptance.
-/

namespace FormalRV.Compile.SparsePreparationLoop

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.Shor.Program.GateLang (GExpr)
open GuardedPreparationCursor (Cursor)
open SparseReplay (Derivation advance gap)
open PreparationExecution (arity)

def atSlot (cursor : Cursor) (slot : Nat) : Cursor := { cursor with reserved := slot }

theorem advance_to (cursor : Cursor) (species : MagicSpecies) (family : String) (slot : Nat)
    (bound : cursor.reserved ≤ slot) :
    advance (gap (.preparation species family (slot, slot + arity species))) cursor =
      atSlot cursor slot := by
  simp [advance, gap, DynamicPreparationMatch.reserve, atSlot, Nat.add_sub_of_le bound]

theorem preparation (code : CodeBlock) (decls : List (String × String × Nat))
    (cursor : Cursor) (ctx : Instrument.Context) (species : MagicSpecies) (site : GExpr)
    (slot : Nat) (bound : cursor.reserved ≤ slot) (logical : 0 < code.k) :
    Derivation code decls [cursor] (.leaf ctx (.prepMagic species site))
      [.atom (.preparation species cursor.family (slot, slot + arity species))]
      [(atSlot cursor slot).prepare true species (ctx.index site)] := by
  apply Derivation.leaf
  simp only [List.map_cons, List.map_nil, advance_to cursor species cursor.family slot bound]
  exact .cons (by simpa only [GuardedPreparationCursor.Cursor.band, atSlot] using!
    GuardedPreparationCursor.true_matches (atSlot cursor slot) code decls ctx species site logical)
    .nil

def history (initial : Cursor) (base pitch : Nat) (offset : Nat → Nat)
    (species : Nat → MagicSpecies) (destination : Nat → Nat) : Nat → Cursor
  | 0 => initial
  | i + 1 => (atSlot (history initial base pitch offset species destination i)
      (base + i * pitch + offset i)).prepare true (species i) (destination i)

theorem history_family (initial : Cursor) (base pitch : Nat) (offset : Nat → Nat)
    (species : Nat → MagicSpecies) (destination : Nat → Nat) (count : Nat) :
    (history initial base pitch offset species destination count).family = initial.family := by
  induction count with
  | zero => rfl
  | succ i ih => exact ih

theorem history_bound (initial : Cursor) (base pitch : Nat) (offset : Nat → Nat)
    (species : Nat → MagicSpecies) (destination : Nat → Nat)
    (entry : initial.reserved ≤ base)
    (fits : ∀ i, offset i + arity (species i) ≤ pitch) (count : Nat) :
    (history initial base pitch offset species destination count).reserved ≤
      base + count * pitch := by
  cases count with
  | zero => simpa [history] using! entry
  | succ i =>
    have hi := fits i
    simp only [history, GuardedPreparationCursor.Cursor.prepare, atSlot, Nat.add_mul,
      Nat.one_mul]
    omega

theorem range (code : CodeBlock) (decls : List (String × String × Nat))
    (cursors : Nat → List Cursor) (source : Nat → SourceExecution.Action)
    (target : Nat → List GuardedTargetExecution.Action) (count start : Nat)
    (steps : ∀ i, start ≤ i → i < start + count →
      Derivation code decls (cursors i) (source i) (target i) (cursors (i + 1))) :
    Derivation code decls (cursors start)
      (SourceExecution.sequence ((List.range' start count).map source))
      (((List.range' start count).map target).flatten) (cursors (start + count)) := by
  induction count generalizing start with
  | zero => simpa using! Derivation.skip (code := code) (decls := decls) (cursors start)
  | succ count ih =>
    have first := steps start (Nat.le_refl _) (by omega)
    have rest := ih (start + 1) (fun i hlo hhi ↦ steps i (by omega) (by omega))
    simpa [List.range', SourceExecution.sequence, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using! Derivation.seq first rest

def source (ctx : Nat → Instrument.Context) (species : Nat → MagicSpecies)
    (site : Nat → GExpr) (count : Nat) :=
  SourceExecution.sequence ((List.range' 0 count).map
    (fun i ↦ .leaf (ctx i) (.prepMagic (species i) (site i))))

def target (family : String) (base pitch : Nat) (offset : Nat → Nat)
    (species : Nat → MagicSpecies) (count : Nat) :=
  GuardedTargetExecution.sequence ((List.range' 0 count).map (fun i ↦
    .atom (.preparation (species i) family
      (base + i * pitch + offset i, base + i * pitch + offset i + arity (species i)))))

theorem constructed (code : CodeBlock) (decls : List (String × String × Nat))
    (initial : Cursor) (base pitch : Nat) (offset : Nat → Nat)
    (ctx : Nat → Instrument.Context) (species : Nat → MagicSpecies) (site : Nat → GExpr)
    (entry : initial.reserved ≤ base) (logical : 0 < code.k)
    (fits : ∀ i, offset i + arity (species i) ≤ pitch) (count : Nat) :
    Derivation code decls [initial] (source ctx species site count)
      (DynamicPreparationMatch.spine (target initial.family base pitch offset species count))
      [history initial base pitch offset species (fun i ↦ (ctx i).index (site i)) count] := by
  let cursors i := history initial base pitch offset species (fun i ↦ (ctx i).index (site i)) i
  have steps (i : Nat) := preparation code decls (cursors i) (ctx i) (species i) (site i)
    (base + i * pitch + offset i)
    (Nat.le_trans (history_bound initial base pitch offset species _ entry fits i)
      (Nat.le_add_right _ _)) logical
  have proof := range code decls (fun i ↦ [cursors i])
    (fun i ↦ .leaf (ctx i) (.prepMagic (species i) (site i)))
    (fun i ↦ [.atom (.preparation (species i) initial.family
      (base + i * pitch + offset i, base + i * pitch + offset i + arity (species i)))])
    count 0 (fun i _ _ ↦ by simpa only [cursors, history_family, history] using! steps i)
  simpa [source, target, ParametricExpansion.spine_sequence, List.map_map,
    DynamicPreparationMatch.spine, cursors, history] using! proof

/-- The continuation starts after the entire reserved pitch, including unused final slots. -/
theorem continuation (code : CodeBlock) (decls : List (String × String × Nat))
    (initial : Cursor) (base pitch : Nat) (offset : Nat → Nat)
    (ctx : Nat → Instrument.Context) (species : Nat → MagicSpecies) (site : Nat → GExpr)
    (entry : initial.reserved ≤ base) (logical : 0 < code.k)
    (fits : ∀ i, offset i + arity (species i) ≤ pitch) (count : Nat)
    (nextCtx : Instrument.Context) (nextSpecies : MagicSpecies) (nextSite : GExpr) :
    let last := history initial base pitch offset species (fun i ↦ (ctx i).index (site i)) count
    Derivation code decls [initial]
      (.seq (source ctx species site count) (.leaf nextCtx (.prepMagic nextSpecies nextSite)))
      (DynamicPreparationMatch.spine (target initial.family base pitch offset species count) ++
        [.atom (.preparation nextSpecies initial.family
          (base + count * pitch, base + count * pitch + arity nextSpecies))])
      [(atSlot last (base + count * pitch)).prepare true nextSpecies (nextCtx.index nextSite)] := by
  apply Derivation.seq
    (constructed code decls initial base pitch offset ctx species site entry logical fits count)
  simpa only [history_family] using! preparation code decls
    (history initial base pitch offset species (fun i ↦ (ctx i).index (site i)) count)
    nextCtx nextSpecies nextSite (base + count * pitch)
    (history_bound initial base pitch offset species _ entry fits count) logical

theorem accepted (code : CodeBlock) (decls : List (String × String × Nat))
    (initial : Cursor) (base pitch : Nat) (offset : Nat → Nat)
    (ctx : Nat → Instrument.Context) (species : Nat → MagicSpecies) (site : Nat → GExpr)
    (entry : initial.reserved ≤ base) (logical : 0 < code.k)
    (fits : ∀ i, offset i + arity (species i) ≤ pitch) (count : Nat) :
    (SparseReplay.certifyAll code decls [initial] (source ctx species site count)
      (target initial.family base pitch offset species count)).isSome = true :=
  Derivation.accepted
    (constructed code decls initial base pitch offset ctx species site entry logical fits count)
    (List.cons_ne_nil _ _)

#verify_clean advance_to
#verify_clean preparation
#verify_clean history_family
#verify_clean history_bound
#verify_clean range
#verify_clean constructed
#verify_clean continuation
#verify_clean accepted

end FormalRV.Compile.SparsePreparationLoop
