import FormalRV.QParamSys.FromSys

/-!
Focused readback controls for signed symbolic rotations and runtime guard blocks emitted by
the OCaml compiler. These check syntax fidelity; they do not assert a synthesis or scheduling
contract for the operations being represented.
-/

namespace FormalRV.QParamSys.EmittedRoundTrip

open FormalRV.System.SysProg FormalRV.QParamSys.Parser

def negativeRotation : String :=
  "@0 ns  ppm_rotate  angle=-pi/2^j + 1  magic=tSynth[j + 1]  rounds=3  " ++
  "bits=tSynth[j + 1]*24  Z data[(base + q0)*9:(base + q0)*9 + 2]"

#guard (parseOp negativeRotation).map SysOp.pretty == .ok negativeRotation
#guard match parseOp negativeRotation with
  | .ok operation => match operation.kind with
    | .ppmRotateNeg (.add (.var "j") (.lit 1))
        (.arr "tSynth" (.add (.var "j") (.lit 1))) (.lit 3)
        (.mul (.arr "tSynth" (.add (.var "j") (.lit 1))) (.lit 24)) =>
        operation.qubits.length == 1 && (operation.qubits.head?.bind Site.pauli) == some 2
    | _ => false
  | _ => false

def positiveRotation : String := negativeRotation.replace "angle=-" "angle="
#guard (parseOp positiveRotation).map SysOp.pretty == .ok positiveRotation
#guard match parseOp positiveRotation with
  | .ok operation => match operation.kind with | .ppmRotate _ _ _ _ => true | _ => false
  | _ => false
#guard (parseOp negativeRotation).map SysOp.kind != (parseOp positiveRotation).map SysOp.kind

def nestedGuard : String :=
  "when c[0:1], syndrome[2]:\n" ++
  "  for 0 <= i < n every 25 ns:\n" ++
  "    when c[i]:\n" ++
  "      @0 ns  X  data[i]\n" ++
  "@25 ns  H  data[0]"

#guard (parseProg nestedGuard).map SysProg.prettySafe == .ok nestedGuard
#guard match parseProg nestedGuard with
  | .ok (.seq (.guard [first, second]
      (.forRange "i" (.lit 0) (.var "n") period (.guard [inner] (.op operation))))
      (.op afterGuard)) =>
      first == ⟨.lit 0, .lit 1, .c⟩ && second == ⟨.lit 2, .lit 2, .syndrome⟩ &&
      inner == ⟨.var "i", .var "i", .c⟩ && period == ⟨.lit 25, .ns⟩ &&
      operation.kind == .gate1q 2 && afterGuard.kind == .gate1q 0
  | _ => false

-- Guard placement remains observable even when the operation and loop counts agree.
#guard match parseProg nestedGuard with
  | .ok (.seq (.guard records body) last) =>
      structureEvents (.seq (.guard records body) last) !=
        structureEvents (.guard records (.seq body last))
  | _ => false

private def refused : Except String α → Bool
  | .error _ => true
  | .ok _ => false

#guard refused (parseProg "when :\n  @0 ns  X  data[0]")
#guard refused (parseProg "when c[0]:")
#guard refused (parseProg "when c[0]\n  @0 ns  X  data[0]")
#guard refused (parseProg "when c[0]:\n @0 ns  X  data[0]")
#guard refused (parseOp "@0 ns  ppm_rotate  angle=-pi/2^  magic=1  rounds=3  bits=24")

-- Every workspace is a resource obligation; malformed extra clauses must never be discarded.
#guard refused (parseOp
  "@0 ns  ancilla[0] request_magic  state=|T>  with ancilla[1:9]  with ancilla[10:18]")
#guard refused (parseOp
  "@0 ns  ancilla[0] request_magic  state=|T>  ancilla[1]  with ancilla[2:10]")
#guard refused (parseOp
  "@0 ns  request_magic  state=|T>  ancilla[0]  with ancilla[1:9]  with ancilla[10:18]")

def magicWorkspace : String :=
  "@0 ns  ancilla[0] request_magic  state=|T>  with ancilla[1:9]"
#guard (parseOp magicWorkspace).map SysOp.pretty == .ok magicWorkspace
#guard match parseOp magicWorkspace with
  | .ok operation => operation.qubits.length == 1 && operation.work.length == 1 &&
      (operation.work.head?.map Site.idx) == some (.lit 1) &&
      (operation.work.head?.bind Site.hi) == some (.lit 9)
  | .error _ => false

-- Gate names distinguish controlled Y and inverse S from their neighboring table entries.
#guard (parseOp "@0 ns  CY  ancilla[0], data[1]").map SysOp.kind == .ok (.gate2q 2)
#guard (parseOp "@0 ns  Sdg  data[0]").map SysOp.kind == .ok (.gate1q 4)

-- Shor's modular-power arguments keep the executable printer's explicit exponent grouping.
def nestedPowerCall : String := "@0 ns  call oracle(a^(2^(m - 1 - j))%N)"
#guard match parseCall nestedPowerCall with
  | some (name, args, time) => (SysProg.call name args time).prettySafe == nestedPowerCall
  | none => false

end FormalRV.QParamSys.EmittedRoundTrip
