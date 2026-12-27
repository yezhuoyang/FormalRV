import FormalRV.Compile.Lowering.Records.SymbolicPorts

/-!
# Port exports of preparations

Preparation exports describe reserved syntax independently of the execution branch. This module defines the
exports `exports` and their actual writes `actual`, with `shape`, `represented`, `writes` and `prepare`. Each
CCZ port receives its own export. Guarded exports are barriers even on the taken branch, so the same compiler
environment is sound for either outcome; `escaping` shows that keeping a broad barrier is sound for an
escaping loop.
-/

namespace FormalRV.Compile.PortPreparation

open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamPPM (MagicSpecies)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open SymbolicPorts (Export Represents Tracks history)

def exports (certain : Bool) (source patch : IdxExpr) : Nat → List Export
  | 0 => []
  | n + 1 => (if certain then .prepared source patch else .barrier (some source)) ::
      exports certain (.add source (.lit 1)) (.add patch (.lit 1)) n

def actual (env : Environment) (family : String) (certain taken : Bool)
    (source patch : IdxExpr) : Nat → List (Export × List PortHistory.Write)
  | 0 => []
  | n + 1 =>
      (if certain then .prepared source patch else .barrier (some source),
        if taken then [⟨env.eval source, family, env.eval patch, 0⟩] else []) ::
      actual env family certain taken (.add source (.lit 1)) (.add patch (.lit 1)) n

theorem shape (env : Environment) (family : String) (certain taken : Bool)
    (source patch : IdxExpr) (count : Nat) :
    (actual env family certain taken source patch count).map Prod.fst =
      exports certain source patch count := by
  induction count generalizing source patch with
  | zero => rfl
  | succ n ih => simp only [actual, exports, List.map_cons, ih]

theorem represented (env : Environment) (family : String) (certain taken : Bool)
    (source patch : IdxExpr) (count : Nat) (executes : certain = true → taken = true) :
    ∀ item ∈ actual env family certain taken source patch count,
      Represents env family item.1 item.2 := by
  induction count generalizing source patch with
  | zero => simp [actual]
  | succ n ih =>
      intro item hi
      rcases List.mem_cons.mp hi with same | tail
      · subst item
        cases certain <;> cases taken <;> simp_all [Represents]
      · exact ih _ _ item tail

theorem writes (env : Environment) (family : String) (certain taken : Bool)
    (source patch : IdxExpr) (count : Nat) :
    history (actual env family certain taken source patch count) =
      if taken then PortHistory.span family (env.eval source) (env.eval patch) count else [] := by
  induction count generalizing source patch with
  | zero => cases taken <;> rfl
  | succ n ih =>
      simp only [actual, history, List.flatMap_cons]
      change (if taken then [_] else []) ++
        history (actual env family certain taken _ _ n) = _
      rw [ih]
      cases taken <;> simp [PortHistory.span, Environment.eval, nexpr_eval]

theorem prepare (env : Environment) (cursor : Cursor) (older : List Export)
    (tracked : Tracks env cursor.family older cursor.addressing.ancilla)
    (certain taken : Bool) (source patch : IdxExpr) (species : MagicSpecies)
    (executes : certain = true → taken = true) (base : env.eval patch = cursor.reserved) :
    Tracks env cursor.family
      (exports certain source patch (PreparationExecution.arity species) ++ older)
      (cursor.prepare taken species (env.eval source)).addressing.ancilla := by
  have h := tracked.prepend env cursor.family older cursor.addressing.ancilla
    (actual env cursor.family certain taken source patch (PreparationExecution.arity species))
    (represented env cursor.family certain taken source patch _ executes)
  rw [shape, writes, base] at h
  rw [PortHistory.prepare]
  exact h

/-- An escaping loop may hide arbitrary writes. Keeping a broad barrier is sound without
assuming that the loop executes, or that its trip count is known at compilation time. -/
theorem escaping (env : Environment) (family : String) (older : List Export)
    (ports : PortHistory.Map) (tracked : Tracks env family older ports)
    (writes : List PortHistory.Write) :
    Tracks env family (.barrier none :: older) (PortHistory.apply writes ports) := by
  simpa [history] using! tracked.prepend env family older ports
    [(.barrier none, writes)] (by simp [Represents])

#verify_clean shape
#verify_clean represented
#verify_clean writes
#verify_clean prepare
#verify_clean escaping

end FormalRV.Compile.PortPreparation
