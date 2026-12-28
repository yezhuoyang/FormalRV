import FormalRV.Compile.Execution.CanonicalSourceExecution
import FormalRV.Compile.Execution.ObservedPreparationExecution

/-!
# Canonical logical source preparation

Canonical logical source preparation uses only the declared logical register capacity and the source
destination. A contiguous one- or three-qubit port is separated from its high and low spectators by
a finite basis equivalence (`middleLast`, `partition`, `partition_port`, `partition_spectator`),
with source wire zero the least significant basis bit. `carrier` builds the reset carrier, `model`
the logical model and `sourceLeaf` the leaf algebra, which returns an error for an out-of-bounds
ordinary source factor. Bounds are checked before a carrier is constructed (`checkLeaf`, `check`,
with `checkLeaf_sound`, `check_sound`), and `eval_correct` states the resulting evaluation. Physical
codes, allocation bands and observation witnesses do not enter this source model.
-/

namespace FormalRV.Compile.CanonicalPreparation

open FormalRV.QParamPPM
open PreparationExecution ObservedPreparationExecution
open AddressedPauliMatrix (Density)

def middleLast (A B C : Type*) : (A × (B × C)) ≃ ((A × C) × B) where
  toFun x := ((x.1, x.2.2), x.2.1)
  invFun x := (x.1.1, (x.2, x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem dimensions (width start count : Nat) (h : start + count ≤ width) :
    2 ^ width = 2 ^ (width - start - count) * (2 ^ count * 2 ^ start) := by
  have he : width = (width - start - count) + (count + start) := by omega
  conv_lhs => rw [he]
  rw [Nat.pow_add, Nat.pow_add]

/-- The middle contiguous port is moved behind the combined high/low spectator index. -/
def partition (width start count : Nat) (h : start + count ≤ width) :
    Fin (2 ^ width) ≃
      Fin (2 ^ (width - start - count) * 2 ^ start) × Fin (2 ^ count) :=
  (finCongr (dimensions width start count h)).trans
    ((finProdFinEquiv : Fin (2 ^ (width - start - count)) ×
      Fin (2 ^ count * 2 ^ start) ≃
        Fin (2 ^ (width - start - count) * (2 ^ count * 2 ^ start))).symm.trans
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans
        ((middleLast _ _ _).trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)))))

/-- Source wire zero is the least significant basis bit, matching the signed Pauli matrices. -/
theorem partition_port (width start count : Nat) (h : start + count ≤ width)
    (i : Fin (2 ^ width)) :
    ((partition width start count h i).2).val =
      (i.val % (2 ^ count * 2 ^ start)) / 2 ^ start := by
  rfl

theorem partition_spectator (width start count : Nat) (h : start + count ≤ width)
    (i : Fin (2 ^ width)) :
    ((partition width start count h i).1).val =
      ((i.val % (2 ^ count * 2 ^ start)) % 2 ^ start) +
        2 ^ start * (i.val / (2 ^ count * 2 ^ start)) := by
  rfl

def carrier (dataCapacity logicalWidth : Nat) (species : MagicSpecies) (destination : Nat) :
    Option (LogicalCarrier (Fin (2 ^ logicalWidth)) species) :=
  if h : dataCapacity + destination + arity species ≤ logicalWidth then
    some ⟨2 ^ (logicalWidth - (dataCapacity + destination) - arity species) *
      2 ^ (dataCapacity + destination),
      partition logicalWidth (dataCapacity + destination) (arity species) h⟩
  else none

theorem carrier_available (dataCapacity logicalWidth : Nat) (species : MagicSpecies)
    (destination : Nat) :
    (carrier dataCapacity logicalWidth species destination).isSome = true ↔
      dataCapacity + destination + arity species ≤ logicalWidth := by
  simp only [carrier]
  split <;> simp_all

noncomputable def model (dataCapacity logicalWidth : Nat) :
    LogicalModel (Fin (2 ^ logicalWidth)) where
  product ctx factors := ((CanonicalSourceExecution.sourceWords dataCapacity logicalWidth ctx
    factors).map (CanonicalSourceExecution.product logicalWidth)).getD 0
  preparation := carrier dataCapacity logicalWidth

/-- The public canonical algebra returns an error for an out-of-bounds ordinary source factor. -/
noncomputable def sourceLeaf (dataCapacity logicalWidth : Nat) :
    Instrument.LeafAlgebra (Density logicalWidth) :=
  fun ctx program state ↦ match program with
  | .prepMagic species destination =>
      match carrier dataCapacity logicalWidth species (ctx.index destination) with
      | none => .error .unsupportedLeaf
      | some c => .ok [{ state with quantum := c.carrier.targetChannel state.quantum }]
  | program => CanonicalSourceExecution.sourceLeaf dataCapacity logicalWidth ctx program state

def checkLeaf (dataCapacity logicalWidth : Nat) (ctx : Instrument.Context) : QParamPPMAST → Bool
  | .prepMagic species destination =>
      (carrier dataCapacity logicalWidth species (ctx.index destination)).isSome
  | .meas qubit _ =>
      (CanonicalSourceExecution.sourceWords dataCapacity logicalWidth ctx
        (ExecutionMatch.ordinaryFactors qubit)).isSome
  | .measP factors _ | .frameP factors | .ppmRot _ factors _ _ _ _ _ _ =>
      (CanonicalSourceExecution.sourceWords dataCapacity logicalWidth ctx factors).isSome
  | _ => false

theorem checkLeaf_sound (dataCapacity logicalWidth : Nat) (ctx : Instrument.Context)
    (program : QParamPPMAST) (h : checkLeaf dataCapacity logicalWidth ctx program = true) :
    ObservedPreparationExecution.sourceLeaf (model dataCapacity logicalWidth) ctx program =
      sourceLeaf dataCapacity logicalWidth ctx program := by
  funext state
  cases program <;> try { simp [checkLeaf] at h }
  case prepMagic species destination =>
    simp only [ObservedPreparationExecution.sourceLeaf, model, sourceLeaf]
    cases carrier dataCapacity logicalWidth species (ctx.index destination) <;> rfl
  all_goals
    simp only [checkLeaf] at h
    obtain ⟨words, hw⟩ := Option.isSome_iff_exists.mp h
    simp only [ObservedPreparationExecution.sourceLeaf, model, sourceLeaf,
      CanonicalSourceExecution.sourceLeaf, hw, Option.map_some, Option.getD_some]

def check (dataCapacity logicalWidth : Nat) : SourceExecution.Action → Bool
  | .skip => true
  | .error _ => false
  | .leaf ctx program => checkLeaf dataCapacity logicalWidth ctx program
  | .seq first second => check dataCapacity logicalWidth first &&
    check dataCapacity logicalWidth second
  | .guard _ _ body => check dataCapacity logicalWidth body
  | .guardNot _ _ body => check dataCapacity logicalWidth body

theorem check_sound (dataCapacity logicalWidth : Nat) (action : SourceExecution.Action)
    (h : check dataCapacity logicalWidth action = true) :
    SourceExecution.run (ObservedPreparationExecution.sourceLeaf (model dataCapacity logicalWidth))
    action = SourceExecution.run (sourceLeaf dataCapacity logicalWidth) action := by
  induction action with
  | skip => rfl
  | error reason => simp [check] at h
  | leaf ctx program => exact checkLeaf_sound dataCapacity logicalWidth ctx program h
  | seq first second ihf ihs =>
      simp only [check, Bool.and_eq_true] at h
      simp only [SourceExecution.run, ihf h.1, ihs h.2]
  | guard ctx site body ih =>
      simp only [SourceExecution.run, ih h]
  | guardNot ctx site body ih =>
      simp only [SourceExecution.run, ih h]

theorem eval_correct (dataCapacity logicalWidth : Nat) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (ctx : Instrument.Context) (program : QParamPPMAST)
    (h : check dataCapacity logicalWidth (SourceExecution.expand gadgets fuel ctx program) = true) :
    Instrument.eval (ObservedPreparationExecution.sourceLeaf (model dataCapacity logicalWidth))
      gadgets fuel ctx program =
        Instrument.eval (sourceLeaf dataCapacity logicalWidth) gadgets fuel ctx program := by
  rw [← SourceExecution.run_expand, ← SourceExecution.run_expand]
  exact check_sound dataCapacity logicalWidth _ h

#verify_clean dimensions
#verify_clean partition_port
#verify_clean partition_spectator
#verify_clean carrier_available
#verify_clean checkLeaf_sound
#verify_clean check_sound
#verify_clean eval_correct

end FormalRV.Compile.CanonicalPreparation
