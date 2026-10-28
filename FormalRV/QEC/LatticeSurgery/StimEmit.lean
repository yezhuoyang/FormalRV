import FormalRV.QEC.LatticeSurgery.LDPCSurgery

/-!
# Stim emission of a surgery gadget's merged-code syndrome circuit

This module emits the merged-code stabilizer-measurement circuit of a `SurgeryGadget` as a Stim
program (`surgeryToStim`) for cross-validation against Stim. Each merged X-check becomes an
`xCheckBlock` (an ancilla prepared in |+⟩, `CX` from the ancilla to each qubit of the check's
support `rowSupport`, and an X measurement) and each merged Z-check a `zCheckBlock` (an ancilla in
|0⟩, `CX` from each support qubit into it, and a Z measurement), with the X-check records first. It
is pure string emission and proves no theorems; the semantics are proved in `SurgeryDemoSurface` and
`SurgeryCorrect`, and `SurfaceShorResourceCount` counts the resources of the emitted circuit.
-/

namespace FormalRV.LatticeSurgery.StimEmit

open FormalRV.Framework FormalRV.Framework.LDPC

/-- The support (list of qubit indices where the row is `true`) of a check row. -/
def rowSupport (row : List Bool) : List Nat :=
  (row.zipIdx.filter (fun p => p.1)).map (fun p => p.2)

private def nl : String := "\n"

/-- One X-check measurement block: ancilla `anc` in |+⟩, `CX anc→s` for each
    support qubit `s`, measure ancilla in X. -/
def xCheckBlock (anc : Nat) (support : List Nat) : String :=
  "RX " ++ toString anc ++ nl
    ++ String.join (support.map (fun s => "CX " ++ toString anc ++ " " ++ toString s ++ nl))
    ++ "MX " ++ toString anc ++ nl

/-- One Z-check measurement block: ancilla `anc` in |0⟩, `CX s→anc` for each
    support qubit `s`, measure ancilla in Z. -/
def zCheckBlock (anc : Nat) (support : List Nat) : String :=
  "R " ++ toString anc ++ nl
    ++ String.join (support.map (fun s => "CX " ++ toString s ++ " " ++ toString anc ++ nl))
    ++ "M " ++ toString anc ++ nl

/-- Emit the merged-code stabilizer-measurement circuit of a surgery gadget as a
    Stim program.  Data + surgery-ancilla qubits are `0..merged_n−1`; the
    syndrome-measurement ancillas are `merged_n + i`.  X-checks are emitted first
    (records `0..|hx|−1`), then Z-checks. -/
def surgeryToStim (g : SurgeryGadget) : String :=
  let mn := g.merged_n
  let hx := g.merged_hx
  let hz := g.merged_hz
  let xBlocks := hx.zipIdx.map (fun p => xCheckBlock (mn + p.2) (rowSupport p.1))
  let zBlocks := hz.zipIdx.map (fun p => zCheckBlock (mn + hx.length + p.2) (rowSupport p.1))
  String.join xBlocks ++ String.join zBlocks

end FormalRV.LatticeSurgery.StimEmit
