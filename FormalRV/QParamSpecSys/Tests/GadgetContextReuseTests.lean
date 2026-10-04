import FormalRV.QParamSpecSys.Commands.GadgetContextReuse

/-! Executable text-reader controls. The scoped reader intentionally excludes other program
bodies; it must preserve every selected instruction and declaration and refuse ambiguous names.
These controls are parser tests, not resource certificates for the synthetic entry point. -/
namespace FormalRV.QParamSpecSys.GadgetContextReuseTests
open FormalRV.System.SysProg FormalRV.QParamSys.Parser
open GadgetContextReuse

def source : String := "params n
witness n=3
spec leaf:
  resource { qubits: 1 total, runtime: n*50 ns }
  resource_interface { borrows: data[base]; private: none; returns: none; private_qubits: 0 total; reads: none; controls: none; writes: none; pending: none; decodes: none; routing: local }
spec unrelated:
  resource { qubits: 1 total, runtime: other ns }
gadget leaf[data: base+1, ancilla: 0, c: 0, syndrome: 0](base) spans 50 ns:
  @7 ns  H  data[base]
gadget unrelated[data: 0, ancilla: 0, c: 0, syndrome: 0](other) spans other ns:
  skip
program[data: 1, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns  call leaf(0)
"

#eval show IO Unit from do
  let projected ← match selectedSource source ["leaf"] with
    | .ok text => pure text
    | .error error => throw (IO.userError error)
  let file ← match parseFile projected with
    | .ok file => pure file
    | .error error => throw (IO.userError error)
  let some actual := file.gadgets.head? | throw (IO.userError "selected leaf disappeared")
  unless actual.name == "leaf" && file.gadgets.length == 1 && file.body == .skip do
    throw (IO.userError "scoped reader changed selected names or claimed the caller")
  let expected : SysProg := .op {
    kind := .gate1q 0, qubits := [Site.dataAt (.var "base")], startAt := ⟨.lit 7, .ns⟩}
  unless actual.body == expected && actual.formals == ["base"] &&
      actual.span == (⟨.lit 50, .ns⟩ : Time) do
    throw (IO.userError "scoped reader changed instruction or signature")
  unless (GadgetInterfaceSpec.readParsed file projected).toOption.isSome do
    throw (IO.userError "public interface failed canonical validation")
  for (label, text, names) in
      [("missing", source, ["absent"]), ("empty", source, []),
       ("duplicate request", source, ["leaf", "leaf"]),
       ("duplicate definition", source ++ "gadget leaf(base) spans 50 ns:\n  skip\n", ["leaf"])] do
    unless (selectedSource text names).toOption.isNone do
      throw (IO.userError ("scoped reader admitted " ++ label))
  let wrongUnit := projected.replace "private_qubits: 0 total" "private_qubits: 0 ns"
  unless (GadgetInterfaceSpec.readParsed file wrongUnit).toOption.isNone do
    throw (IO.userError "reused parser accepted a wrong unit")
  let wrongScope := projected.replace "runtime: n*50 ns" "runtime: other*50 ns"
  unless (GadgetInterfaceSpec.readParsed file wrongScope).toOption.isNone do
    throw (IO.userError "reused parser captured an unbound caller parameter")
  let orphan := projected ++
    "  resource_interface { borrows: none; private: none; returns: none }\n"
  unless (GadgetInterfaceSpec.readParsed file orphan).toOption.isNone do
    throw (IO.userError "reused parser accepted an orphan interface")
  IO.println "Scoped gadget context: 10 reader controls passed"

#verify_clean source
end FormalRV.QParamSpecSys.GadgetContextReuseTests
