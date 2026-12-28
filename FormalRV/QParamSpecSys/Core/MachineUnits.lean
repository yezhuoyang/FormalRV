import Lean

/-!
# Machine block units

This module reads machine blocks with explicit dimensions, as `MachineSpectable.md` describes,
normalized to nanoseconds and rates per microsecond. `machineUnit` gives the dimension of each key,
`rateScale` the rate scale, and `parseMachineQuantity`, `parseMachineBlock` and `parseMachineUnits`
parse the values.
-/

namespace FormalRV.QParamSpecSys

def machineUnit (key : String) : Option String :=
  if ["qubits", "factories", "decoders", "routes", "max_parallel_gates",
      "decoder_count", "decoder_window_rounds"].contains key then some "total"
  else if ["gate1q_ns", "gate2q_ns", "measure_ns", "reset_ns",
      "route_latency_ns", "decoder_latency_ns", "magic_state_latency_ns",
      "pauli_frame_update_ns", "transport_ns", "ancilla_prep_ns"].contains key then some "ns"
  else if ["classical_data_bandwidth", "decoder_bandwidth", "bandwidth"].contains key then
    some "bits/us"
  else if ["qubit_routing_bandwidth", "ancilla_bandwidth"].contains key then some "qubits/us"
  else if key == "classical_memory" then some "bits"
  -- a factory contract's preset probability that a delivered state is faulty, in parts per 10^15
  else if key == "error_rate" then some "ppq"
  else none

/-- A probability per state written in parts per 10^6, 10^9 or 10^12, kept in parts per 10^15. -/
def rateScale (unit : String) : Option Nat :=
  if unit == "ppm" then some 1000000000 else if unit == "ppb" then some 1000000
  else if unit == "ppt" then some 1000 else none

private def trimUnit (s : String) : String := s.trimAscii.toString

def parseMachineQuantity (key value : String) : Except String Nat := do
  let some expected := machineUnit key | throw s!"machine: unknown field `{key}`"
  let words := ((value.replace "\n" " ").replace "\t" " ").splitOn " "
    |>.map trimUnit |>.filter (· != "")
  match words with
  | [_] => throw s!"machine: missing unit (field `{key}`)"
  | [number, unit] =>
      unless ["total", "ns", "us", "bits", "bits/us", "qubits/us", "ppq"].contains unit ||
          (rateScale unit).isSome do
        throw s!"machine: unknown unit `{unit}` (field `{key}`)"
      unless unit == expected || (expected == "ns" && unit == "us") ||
          (expected == "ppq" && (rateScale unit).isSome) do
        throw s!"machine: wrong dimension `{unit}`; expected {expected} (field `{key}`)"
      let some n := number.toNat? |
        throw s!"machine: expected a nonnegative decimal integer (field `{key}`)"
      return if unit == "us" then n * 1000 else n * (rateScale unit).getD 1
  | _ => throw s!"machine: expected value and explicit unit (field `{key}`)"

private def parseMachineBody (body : String) : Except String (List (String × Nat)) := do
  let mut result := []
  for entry in body.splitOn "," do
    match entry.splitOn ":" with
    | [key, value] =>
        let key := trimUnit key
        if result.any (fun pair => pair.1 == key) then
          throw s!"machine: duplicate field `{key}`"
        result := result ++ [(key, ← parseMachineQuantity key value)]
    | _ => throw s!"machine: malformed field `{entry}`"
  return result

def parseMachineBlock (text : String) : Except String (List (String × Nat)) := do
  let text := trimUnit text
  unless text.startsWith "machine " do throw "machine: expected machine declaration"
  let body := trimUnit (text.drop 8).toString
  unless body.startsWith "{" && body.endsWith "}" do
    throw "machine: expected a closed { key: value unit, ... } block"
  parseMachineBody ((body.drop 1).toString.dropEnd 1).toString

-- One declaration can span lines. Comments never supply fields or unit tokens.
def parseMachineUnits (source : String) : Except String (List (String × Nat)) := do
  let mut pending : Option String := none
  let mut result : Option (List (String × Nat)) := none
  for raw in source.splitOn "\n" do
    let line := trimUnit ((raw.splitOn "#").headD "")
    let candidate ← match pending with
      | some prior => pure (some (prior ++ " " ++ line))
      | none =>
          if line.startsWith "machine " then
            if result.isSome then throw "machine: multiple declarations"
            pure (some line)
          else pure none
    match candidate with
    | none => pure ()
    | some text =>
        if text.contains '}' then
          result := some (← parseMachineBlock text)
          pending := none
        else pending := some text
  if pending.isSome then throw "machine: unclosed declaration"
  return result.getD []

end FormalRV.QParamSpecSys
