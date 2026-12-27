import FormalRV.Compile.Register.Cursor.CursorLogicalLayout

/-!
# Whole-block isolation of a preparation

Preparation resets complete physical blocks, including their unused logical slots, so distinct active logical
coordinates alone do not show that an unrelated source slot is preserved. The finite `check` (with `replaced`
and `inBand`) excludes every unaffected active port from the entire emitted block band (`checked_unaffected`),
and `fresh_band_suffices` shows that the check passes when every resolved port lies in another family or below
the next allocation cursor.
-/

namespace FormalRV.Compile.CursorPreparationIsolation

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open PreparationExecution

def replaced (dataCapacity destination count wire : Nat) : Bool :=
  decide (dataCapacity + destination ≤ wire ∧ wire < dataCapacity + destination + count)

def inBand (family : String) (band : TargetExecution.Pair) (port : PreparationOutput.Port) : Bool :=
  decide (port.1 = family ∧ band.1 ≤ port.2.1 ∧ port.2.1 < band.2)

def check (code : CodeBlock) (dataCapacity sourceWidth : Nat) (ports : Ports)
    (species : MagicSpecies) (destination : Nat) : Bool :=
  (List.range sourceWidth).all fun wire ↦
    replaced dataCapacity destination (arity species) wire ||
      ((PreparationOutput.resolve code dataCapacity ports wire).map
        (fun port ↦ !inBand ports.family (ports.band species) port)).getD true

theorem checked_unaffected (code : CodeBlock) (dataCapacity sourceWidth : Nat) (ports : Ports)
    (species : MagicSpecies) (destination : Nat)
    (h : check code dataCapacity sourceWidth ports species destination = true)
    (wire : Fin sourceWidth) (port : PreparationOutput.Port)
    (outside : ¬(dataCapacity + destination ≤ wire.val ∧
      wire.val < dataCapacity + destination + arity species))
    (bound : PreparationOutput.resolve code dataCapacity ports wire.val = some port) :
    ¬(port.1 = ports.family ∧ ports.next ≤ port.2.1 ∧
      port.2.1 < ports.next + arity species) := by
  have hw := List.all_eq_true.mp h wire.val (List.mem_range.mpr wire.isLt)
  intro bad
  have hrep : replaced dataCapacity destination (arity species) wire.val = false :=
    decide_eq_false outside
  have hin : inBand ports.family (ports.band species) port = true := decide_eq_true bad
  simp [hrep, bound, hin] at hw

theorem fresh_band_suffices (code : CodeBlock) (dataCapacity sourceWidth : Nat) (ports : Ports)
    (species : MagicSpecies) (destination : Nat)
    (fresh : ∀ (wire : Fin sourceWidth) (port : PreparationOutput.Port),
      PreparationOutput.resolve code dataCapacity ports wire.val = some port →
      port.1 ≠ ports.family ∨ port.2.1 < ports.next) :
    check code dataCapacity sourceWidth ports species destination = true := by
  apply List.all_eq_true.mpr
  intro wire hw
  cases hb : PreparationOutput.resolve code dataCapacity ports wire with
  | none => simp
  | some port =>
    have hf := fresh ⟨wire, List.mem_range.mp hw⟩ port hb
    have hn : ¬(port.1 = ports.family ∧ ports.next ≤ port.2.1 ∧
        port.2.1 < ports.next + arity species) := by
      rcases hf with hf | hf
      · exact fun h ↦ hf h.1
      · omega
    simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, Bool.not_eq_true',
      inBand, Ports.band]
    exact Or.inr (decide_eq_false hn)

#verify_clean checked_unaffected
#verify_clean fresh_band_suffices

end FormalRV.Compile.CursorPreparationIsolation
