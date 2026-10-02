import FormalRV.Examples.FrameTraversal.Inputs

namespace FormalRV.Examples.FrameTraversal
open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys

def frame : PublicFrame.Frame := ⟨fun _ ↦ .var "i", fun _ ↦ .lit 0⟩

def indexed : SysOp :=
  { kind := .requestAncilla (.lit 1), startAt := ⟨.lit 0, .ns⟩
    qubits := [⟨.anc, .var "i", none, none⟩] }

/-- The outer frame's `i = 13` is fixed before entering the loop's `i = 2`. -/
theorem resolved_frame_does_not_capture :
    Lifetimes.allocationKeys (fun _ ↦ 0)
      (Materialize.instantiateOp [("i", 2)] 0
        ((Compile.FrameTraversal.resolve frame (fun _ ↦ 13)).op indexed)) =
      [(.anc, 15)] := by decide +kernel

/-- Inserting the unbound frame expression inside the loop would silently give the wrong name. -/
theorem unresolved_frame_captures :
    Lifetimes.allocationKeys (fun _ ↦ 0)
      (Materialize.instantiateOp [("i", 2)] 0 (PublicFrame.operation frame indexed)) =
      [(.anc, 4)] := by decide +kernel

theorem guards_still_refused :
    Materialize.materialize 10 [] []
      (SystemTraversal.program transform (.guard [] (.op indexed))) = none := by decide +kernel

theorem fuel_exhaustion_still_refused :
    Materialize.materialize 0 [] []
      (SystemTraversal.program transform .skip) = none := by decide +kernel

#verify_clean resolved_frame_does_not_capture
#verify_clean unresolved_frame_captures
#verify_clean guards_still_refused
#verify_clean fuel_exhaustion_still_refused

end FormalRV.Examples.FrameTraversal
