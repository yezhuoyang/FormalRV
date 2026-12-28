import FormalRV.Compile.Register.Cursor.CursorResourceSelection
import FormalRV.Compile.Register.Disjoint.DisjointLogicalChart
import FormalRV.Compile.Register.Partial.PartialLogicalObservationChart
import FormalRV.Compile.Register.Cursor.CursorRegister
import FormalRV.Compile.Register.Cursor.CursorRebindingChart
import FormalRV.Compile.Register.CanonicalPreparationChart
import FormalRV.Compile.Register.Signed.SignedResourcePortChart

/-!
# Observation before preparation in the source/resource chart

This module defines the quantum observation before preparation in the actual common source/resource
chart (`before`, `quantum_before`), and the chart after preparation (`after`, `after_observation`).
Every fresh resource logical slot and every other spectator is traced out.
-/

namespace FormalRV.Compile.CursorResourceObservation

open AddressedPauliMatrix TranslationValidation PreparationExecution
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax

variable {code : CodeBlock} {width dataCapacity sourceWidth : Nat} {place : Placement}
  {inventory : List GroundFactor} {species : MagicSpecies} {ports : Ports}
  (delivery : PreparationDeliveryLayout.check code width place inventory species
    ports.family (ports.band species) = true)
  (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
  (fresh : CursorFreshness.Valid ports)

def before (extra : Nat) :=
  DisjointLogicalChart.before
    (PartialLogicalShadow.selection (CursorResourceSelection.mapping cursor extra))
    (fun j ↦ (CursorResourceSelection.resource delivery extra j).castAdd sourceWidth)
    (PartialLogicalShadow.injective _ (cursor.layout.map (Fin.castAddEmb extra)))
    ((Fin.castAddEmb sourceWidth).injective.comp
      ((Fin.castAddEmb extra).injective.comp (CursorResourceSelection.ordered_injective delivery)))
    (fun i j ↦ PartialLogicalShadow.fresh_disjoint _
      (CursorResourceSelection.resource delivery extra j)
      (fun source ↦ CursorResourceSelection.fresh_resource delivery cursor fresh extra source j) i)

theorem quantum_before (ρ : Density (code.k * (addresses inventory).length +
      (width - code.n * (addresses inventory).length))) :
    BlockObservation.reduce
        ((PartialLogicalShadowObservation.extend (sourceWidth := sourceWidth) ρ).submatrix
          (before delivery cursor fresh (width - code.n * (addresses inventory).length)).index
          (before delivery cursor fresh (width - code.n * (addresses inventory).length)).index) =
      PartialLogicalReduction.run (CursorRegister.layout cursor) ρ :=
  PartialLogicalObservationChart.correct (CursorRegister.layout cursor)
    (before delivery cursor fresh (width - code.n * (addresses inventory).length)) ρ

noncomputable def after (hk : 0 < code.k) (destination : Nat)
    (bounds : dataCapacity + destination + arity species ≤ sourceWidth) (extra : Nat) :
    WireObservationChart.Certificate
      (PartialLogicalShadow.selection (CursorResourceSelection.mapping
        (CursorRebinding.certificate delivery cursor hk destination fresh) extra))
      (Fin (2 ^ ((code.k * (addresses inventory).length + extra + sourceWidth) -
        (sourceWidth + code.k * arity species))) ×
          (Fin (2 ^ arity species) × SignedResourceChart.Hidden code.k species)) := by
  let chart := DisjointRebindingChart.after
    (PartialLogicalShadow.selection (CursorResourceSelection.mapping cursor extra))
    (fun j ↦ (CursorResourceSelection.resource delivery extra j).castAdd sourceWidth)
    (CursorRebindingChart.sourcePort destination bounds) (CursorRebindingChart.resourcePort hk)
    (CanonicalPreparationChart.fromBound sourceWidth (dataCapacity + destination)
      (arity species) bounds) (SignedResourcePortChart.certificate hk species)
    (PartialLogicalShadow.injective _ (cursor.layout.map (Fin.castAddEmb extra)))
    ((Fin.castAddEmb sourceWidth).injective.comp
      ((Fin.castAddEmb extra).injective.comp (CursorResourceSelection.ordered_injective delivery)))
    (fun i j ↦ PartialLogicalShadow.fresh_disjoint _
      (CursorResourceSelection.resource delivery extra j)
      (fun source ↦ CursorResourceSelection.fresh_resource delivery cursor fresh extra source j) i)
    (CursorRebindingChart.sourcePort_injective destination bounds)
  exact (CursorRebindingChart.selection delivery cursor fresh hk destination bounds extra).symm ▸
    chart

theorem after_observation (hk : 0 < code.k) (destination : Nat)
    (bounds : dataCapacity + destination + arity species ≤ sourceWidth)
    (ρ : Density (code.k * (addresses inventory).length +
      (width - code.n * (addresses inventory).length) + sourceWidth)) :
    PartialLogicalShadowObservation.observe
        (CursorRegister.layout
          (CursorRebinding.certificate delivery cursor hk destination fresh)) ρ =
      BlockObservation.reduce (ρ.submatrix
        (after delivery cursor fresh hk destination bounds
          (width - code.n * (addresses inventory).length)).index
        (after delivery cursor fresh hk destination bounds
          (width - code.n * (addresses inventory).length)).index) :=
  PartialLogicalObservationChart.observe
    (CursorRegister.layout (CursorRebinding.certificate delivery cursor hk destination fresh))
    (after delivery cursor fresh hk destination bounds
      (width - code.n * (addresses inventory).length)) ρ

#verify_clean after
#verify_clean after_observation
#verify_clean before
#verify_clean quantum_before

end FormalRV.Compile.CursorResourceObservation
