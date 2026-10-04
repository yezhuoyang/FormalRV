import FormalRV.QParamSpecSys.Instrument.SystemInstrumentQuantum
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentTransport
import FormalRV.Compile.System.Physical.SystemChannelPermutation
import FormalRV.Compile.System.Protocol.SystemSurgeryTransport

/-! Exact physical coordinate transport at the existing instrument boundary. Measurements
retain both outcomes and their records; unobserved Kraus channels retain their summed density.
The executor transport theorem then handles all control syntax without unfolding gadgets. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentCoordinates

open FormalRV.QParamPPM.Instrument SystemInstrumentTransport SystemInstrumentQuantum
open FormalRV.Compile FormalRV.QParamSpec.Hoare

variable {width : Nat}

theorem unitary_map (σ : Equiv.Perm (Fin width))
    (operator : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Transports (SystemChannelPermutation.coordinates σ) (unitary operator)
      (unitary (SystemChannelPermutation.coordinates σ operator)) := by
  exact channel_map (SystemChannelPermutation.coordinates σ)
    (fun ρ ↦ operator * ρ * operator.conjTranspose)
    (fun ρ ↦ SystemChannelPermutation.coordinates σ operator * ρ *
      (SystemChannelPermutation.coordinates σ operator).conjTranspose)
    (SystemChannelPermutation.conjugation σ operator)

theorem kraus_map (σ : Equiv.Perm (Fin width))
    (ks : List (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)) :
    Transports (SystemChannelPermutation.coordinates σ) (channel (krausApply ks))
      (channel (krausApply (ks.map (SystemChannelPermutation.coordinates σ)))) := by
  exact channel_map _ _ _ (SystemChannelPermutation.kraus σ ks)

/-- This includes both zero-reset Kraus terms; neither term is treated as a unitary gate. -/
theorem local_kraus_map (σ : Equiv.Perm (Fin width)) (q : Fin width)
    (ks : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    Transports (SystemChannelPermutation.coordinates σ)
      (channel (krausApply (ks.map (FormalRV.Framework.pad_u width (width - q.val - 1)))))
      (channel (krausApply
        (ks.map (FormalRV.Framework.pad_u width (width - (σ q).val - 1))))) := by
  exact channel_map _ _ _ (SystemChannelPermutation.single_channel σ q ks)

theorem measurement_map (σ : Equiv.Perm (Fin width))
    (observable : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (reg : FormalRV.QParamPPM.CReg) (index : Nat) :
    Transports (SystemChannelPermutation.coordinates σ) (measure observable reg index)
      (measure (SystemChannelPermutation.coordinates σ observable) reg index) := by
  intro state
  simp only [SystemInstrumentQuantum.measure, resultMap, List.map_map]
  congr 1
  apply List.map_congr_left
  intro bit _
  dsimp only [Function.comp_apply, stateMap, measuredState, State.write]
  congr 1
  exact SystemSurgeryTransport.reindex_projectorBranch
    (SystemTensorPermutation.basisPerm σ) observable state.quantum bit

/-- A successful transported run retains every record, even when some outcomes have zero mass. -/
theorem successful_branches (σ : Equiv.Perm (Fin width))
    (left right : Step (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ))
    (transport : Transports (SystemChannelPermutation.coordinates σ) left right)
    (state : DensityState (Fin (2 ^ width))) (outputs : List (DensityState (Fin (2 ^ width))))
    (executed : left state = .ok outputs) :
    right (stateMap (SystemChannelPermutation.coordinates σ) state) =
      .ok (outputs.map (stateMap (SystemChannelPermutation.coordinates σ))) ∧
    (outputs.map (stateMap (SystemChannelPermutation.coordinates σ))).map State.records =
      outputs.map State.records := by
  exact ⟨success _ _ _ transport state outputs executed, by simp [List.map_map, stateMap]⟩

#verify_clean unitary_map
#verify_clean kraus_map
#verify_clean local_kraus_map
#verify_clean measurement_map
#verify_clean successful_branches

end FormalRV.QParamSpecSys.SystemInstrumentCoordinates
