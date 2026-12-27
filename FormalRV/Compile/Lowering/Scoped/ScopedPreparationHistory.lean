import FormalRV.Compile.Lowering.Scoped.Sequence.ScopedSequenceSyntax

/-!
# Port history of placed preparations

This module shows that placing a preparation moves every new port, including all three CCZ ports, while
preserving earlier imported ports (`actual`, `shape`, `represented`, `writes`, `placed`). A skipped
preparation reserves space without an active write.
-/

namespace FormalRV.Compile.ScopedPreparationHistory

open FormalRV.QParamPPM (MagicSpecies)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedPortRelocation (erase move prepare)
open SymbolicPorts (Export Tracks Represents history)

def actual (env : Environment) (family : String) (offset : IdxExpr) (certain taken : Bool)
    (source patch : IdxExpr) : Nat → List (Export × List PortHistory.Write)
  | 0 => []
  | count + 1 =>
      (if certain then .prepared source (.add offset patch) else .barrier (some source),
        if taken then [⟨env.eval source, family, env.eval offset + env.eval patch, 0⟩] else []) ::
      actual env family offset certain taken (.add source (.lit 1)) (.add patch (.lit 1)) count

theorem shape (env : Environment) (family : String) (offset : IdxExpr) (above depth : Nat)
    (certain taken : Bool) (source patch : IdxExpr) (count : Nat) (fresh : above < depth) :
    (actual env family offset certain taken source patch count).map Prod.fst =
      erase ((prepare depth certain source patch count).map (move offset above)) := by
  induction count generalizing source patch with
  | zero => rfl
  | succ count ih =>
      cases certain <;>
        simp [actual, prepare, PortPreparation.exports, erase, move,
          ScopedPortRelocation.movePair, fresh]
      all_goals
        simpa only [erase, prepare, List.map_map] using!
          ih (.add source (.lit 1)) (.add patch (.lit 1))

theorem represented (env : Environment) (family : String) (offset : IdxExpr)
    (certain taken : Bool) (source patch : IdxExpr) (count : Nat)
    (executes : certain = true → taken = true) :
    ∀ item ∈ actual env family offset certain taken source patch count,
      Represents env family item.1 item.2 := by
  induction count generalizing source patch with
  | zero => simp [actual]
  | succ count ih =>
      intro item member
      rcases List.mem_cons.mp member with rfl | member
      · cases certain <;> cases taken <;>
          simp_all [Represents, Environment.eval, nexpr_eval]
      · exact ih _ _ item member

theorem writes (env : Environment) (family : String) (offset : IdxExpr)
    (certain taken : Bool) (source patch : IdxExpr) (count : Nat) :
    history (actual env family offset certain taken source patch count) =
      if taken then PortHistory.span family (env.eval source)
        (env.eval offset + env.eval patch) count else [] := by
  induction count generalizing source patch with
  | zero => cases taken <;> rfl
  | succ count ih =>
      simp only [actual, history, List.flatMap_cons]
      change (if taken then [_] else []) ++
        history (actual env family offset certain taken _ _ count) = _
      rw [ih]
      cases taken <;> simp [PortHistory.span, Environment.eval, nexpr_eval, Nat.add_assoc]

theorem placed (env : Environment) (cursor : Cursor) (offset : IdxExpr) (above depth : Nat)
    (older : List ScopedPortRelocation.Export)
    (tracked : Tracks env cursor.family (erase (older.map (move offset above)))
      cursor.addressing.ancilla)
    (certain taken : Bool) (source patch : IdxExpr) (species : MagicSpecies)
    (executes : certain = true → taken = true) (fresh : above < depth)
    (base : env.eval offset + env.eval patch = cursor.reserved) :
    Tracks env cursor.family
      (erase ((prepare depth certain source patch (PreparationExecution.arity species) ++ older).map
        (move offset above)))
      (cursor.prepare taken species (env.eval source)).addressing.ancilla := by
  have extended := tracked.prepend env cursor.family _ cursor.addressing.ancilla
    (actual env cursor.family offset certain taken source patch
      (PreparationExecution.arity species))
    (represented env cursor.family offset certain taken source patch _ executes)
  rw [shape env cursor.family offset above depth certain taken source patch _ fresh, writes,
    base, ← PortHistory.prepare] at extended
  simpa only [List.map_append, erase] using! extended

#verify_clean shape
#verify_clean represented
#verify_clean writes
#verify_clean placed

end FormalRV.Compile.ScopedPreparationHistory
