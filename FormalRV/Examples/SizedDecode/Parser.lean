import FormalRV.QParamSys.Parser

namespace FormalRV.Examples.SizedDecode.Parser
open FormalRV.System.SysProg FormalRV.QParamSys
set_option autoImplicit false

def job : SysOp :=
  { kind := .decodeSyndromeInput (.lit 27) (.var "input")
    qubits := []
    startAt := ⟨.lit 2000, .ns⟩
    reads := [⟨.lit 7, .lit 10, .c⟩] }

#guard match Parser.parseOp (SysOp.pretty job) with
  | .ok parsed => SysOp.pretty parsed == SysOp.pretty job
  | .error _ => false

#guard (Parser.parseKind ["decode_syndrome", "rounds=27", "input_ns=1500"]).isNone
#guard (Parser.parseKind ["decode_syndrome", "rounds=27", "input_ns=1500 ms"]).isNone

#guard ((Parser.parseKind
  ["decode_syndrome", "rounds=27", "input_ns=1500 ns", "data[0]"]).map Prod.snd) == some ["data[0]"]

#eval IO.println "PASS: decoder parser roundtrip, two unit refusals, and retained operands"
end FormalRV.Examples.SizedDecode.Parser
