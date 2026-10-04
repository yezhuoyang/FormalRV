import FormalRV.Examples.RecordScheduling.Resources
import FormalRV.QParamSpecSys.Instrument.RecordChannelPrimitives
import FormalRV.Compile.System.Protocol.SystemConsumer

/-! A complete seven-operation fixture, retaining both measurement records and the conditional
frame. The noiseless decoder service preserves the already recorded bit; its latency and
bandwidth are separately checked by the same program's resource certificate. No noisy decoder
algorithm or fault-tolerance conclusion is supplied by this ideal quantum interpretation. -/

namespace FormalRV.Examples.RecordScheduling.Channels

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpecSys
open FormalRV.System.SysProg FormalRV.Compile
open FormalRV.QEC.Semantics.Instr FormalRV.PauliRotation
open RecordChannelSchedule RecordChannelPrimitives

private instance : NeZero Fast.raw.length := ⟨by decide +kernel⟩

/-- Physical wire numbers are little-endian; the framework pad index counts from the left. -/
noncomputable def onWire (wire : Nat) (matrix : Matrix (Fin 2) (Fin 2) ℂ) : Square 2 :=
  pad_u 2 (1 - wire) matrix

theorem actual_opcodes : Fast.raw.map SysOp.kind =
    [.gate1q 0, .gate1q 0, .measure 1, .measure 1,
      .decodeSyndrome (.lit 1), .pauliFrameUpdate, .decodeSyndrome (.lit 1)] := by
  decide +kernel

theorem actual_wires : Fast.raw.map (Lifetimes.keysOf Fast.program.env 1 ·.qubits) =
    [[(.data, 0)], [(.data, 1)], [(.data, 0)], [(.data, 1)], [], [(.data, 0)], []] := by
  decide +kernel

theorem actual_frame : SystemConsumer.frameWord 2 0 Fast.program.env (Fast.raw.get 5) =
    some ⟨.plus, [.X, .I]⟩ ∧ Protocol.recordKeys Fast.program.env
      (Fast.raw.get 5).reads = [(.c, 0)] := by decide +kernel

noncomputable def branch (outcomes : Bool × Bool) (i : Fin Fast.raw.length) :
    Local Fast.program.env (Fast.raw.get i) 2 :=
  match i with
  | ⟨0, _⟩ => constant [onWire 0 hMat]
  | ⟨1, _⟩ => constant [onWire 1 hMat]
  | ⟨2, _⟩ => recorded [onWire 0 (projHalf Z1 outcomes.1)] (.c, 0) outcomes.1
      (by change (CReg.c, 0) ∈ [(CReg.c, 0)]; simp)
  | ⟨3, _⟩ => recorded [onWire 1 (projHalf Z1 outcomes.2)] (.syndrome, 0) outcomes.2
      (by change (CReg.syndrome, 0) ∈ [(CReg.syndrome, 0)]; simp)
  | ⟨4, _⟩ => constant [1]
  | ⟨5, _⟩ => guarded (constant [onWire 0 X1]) (.c, 0)
      (by change (CReg.c, 0) ∈ [(CReg.c, 0)]; simp)
  | ⟨6, _⟩ => constant [1]
  | ⟨n + 7, bound⟩ => False.elim (by change n + 7 < 7 at bound; omega)

theorem named_order : ScheduledResources.preservesNamedOrder Fast.program.env
    Fast.raw Fast.schedule = true := by decide +kernel

theorem inverted_pairs (i j : Fin Fast.raw.length) (before : i.val < j.val)
    (reversed : (Fast.schedule.position j).val < (Fast.schedule.position i).val) :
    i = 3 ∧ (j = 4 ∨ j = 5) := by
  revert i j
  decide +kernel

theorem local_commutation (outcomes : Bool × Bool) (i j : Fin Fast.raw.length)
    (before : i.val < j.val)
    (reversed : (Fast.schedule.position j).val < (Fast.schedule.position i).val) :
    ∀ records, ∀ A ∈ (branch outcomes i).operators records,
      ∀ B ∈ (branch outcomes j).operators records, Commute A B := by
  obtain ⟨rfl, different⟩ := inverted_pairs i j before reversed
  rcases different with rfl | rfl
  · intro records A hA B hB
    change A ∈ [onWire 1 (projHalf Z1 outcomes.2)] at hA
    change B ∈ [1] at hB
    simp only [List.mem_singleton] at hA hB
    subst A
    subst B
    exact Commute.one_right _
  · intro records A hA B hB
    change A ∈ [onWire 1 (projHalf Z1 outcomes.2)] at hA
    change B ∈ (if RecordChannelSchedule.read records (.c, 0) then [onWire 0 X1] else [1]) at hB
    simp only [List.mem_singleton] at hA
    subst A
    split at hB
    · rw [List.mem_singleton] at hB
      subst B
      exact PadComm.of_pad (by decide +kernel : (0 : Nat) ≠ 1) (projHalf Z1 outcomes.2) X1
    · rw [List.mem_singleton] at hB
      subst B
      exact Commute.one_right _

/-- Reordering preserves every complete branch, including records read by the later frame. -/
theorem complete_instrument (state : State 2) :
    (fun outcomes ↦ Fast.schedule.order.foldl (fun s i ↦ (branch outcomes i).run s) state) =
      (fun outcomes ↦ (List.finRange Fast.raw.length).foldl
        (fun s i ↦ (branch outcomes i).run s) state) := by
  funext outcomes
  exact scheduled_inversions Fast.schedule named_order (branch outcomes)
    (local_commutation outcomes) state

#verify_clean actual_opcodes
#verify_clean actual_wires
#verify_clean actual_frame
#verify_clean branch
#verify_clean named_order
#verify_clean inverted_pairs
#verify_clean local_commutation
#verify_clean complete_instrument

end FormalRV.Examples.RecordScheduling.Channels
