import FormalRV.Compile.System.Physical.FrameTraversal
import FormalRV.Examples.PublicCalls.Resources

/-!
# Frame-traversal inputs moved by fixed register offsets

This module defines the traversal `transform`, which shifts ancilla qubits by `quantumOffset` and classical bits by
`classicalOffset`, and `move`, which applies it to every gadget, the program body and the totals of a parsed system
program. `inputs` moves the three `FormalRV.Examples.PublicCalls` programs (`parallel`, `decoder_limited`,
`slow_decoder`). `whole_materialization` proves that materializing a moved program gives the moved operations, and
`whole_images` that every successful materialization has an image under the traversal for any loop count.
-/

namespace FormalRV.Examples.FrameTraversal
open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys

def quantumOffset : Reg → Nat
  | .anc => 7
  | _ => 0

def classicalOffset : CReg → Nat := fun _ ↦ 11

def transform := Compile.FrameTraversal.morphism quantumOffset classicalOffset

def move (source : QParamSys.Parser.SysFile) : QParamSys.Parser.SysFile :=
  { source with
    gadgets := source.gadgets.map (SystemTraversal.gadget transform)
    body := SystemTraversal.program transform source.body
    totals := source.totals.map transform.totals }

def inputs : List (String × QParamSys.Parser.SysFile) :=
  [("parallel", move PublicCalls.Parallel.program),
   ("decoder_limited", move PublicCalls.DecoderLimited.program),
   ("slow_decoder", move PublicCalls.SlowDecoder.program)]

theorem whole_materialization (source : QParamSys.Parser.SysFile) (fuel : Nat) :
    Materialize.materialize fuel source.witness (move source).gadgets (move source).body =
      (Materialize.materialize fuel source.witness source.gadgets source.body).map
        (List.map transform.op) :=
  SystemTraversal.materialized transform fuel source.witness source.gadgets source.body

/-- One traversal theorem gives all images for any successful input, including any loop count. -/
theorem whole_images (source : QParamSys.Parser.SysFile) (fuel : Nat) (ops : List SysOp)
    (accepted : Materialize.materialize fuel source.witness source.gadgets source.body = some ops) :
    ∃ targets, Materialize.materialize fuel source.witness
        (move source).gadgets (move source).body = some targets ∧
      List.Forall₂ (IdentityTransport.OpImage
        (PublicFrame.names (Compile.FrameTraversal.fixed quantumOffset classicalOffset) source.env)
        source.env source.env) ops targets :=
  Compile.FrameTraversal.images quantumOffset classicalOffset fuel source.witness
    source.gadgets source.body ops accepted source.env

#verify_clean whole_materialization
#verify_clean whole_images

end FormalRV.Examples.FrameTraversal
