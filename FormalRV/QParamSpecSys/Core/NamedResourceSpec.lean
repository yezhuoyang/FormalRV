import FormalRV.QParamSpecSys.Core.MachineUnits

/-!
# Named resource clauses

This module normalizes named resource clauses into the resource certificate's field vocabulary:
`resourceField`, `parseResourceClause` and `parseNamedResourceSpecs`. This is syntax and scope
binding, not a second resource interpreter.
-/
namespace FormalRV.QParamSpecSys

private def trimSpec (s : String) : String := s.trimAscii.toString

def resourceField (scope key : String) : Except String (String × String) := do
  if scope == "factory" then
    match key with
    | "output_qubits" => return ("factory_output_qubits", "qubits")
    | "workspace_qubits" => return ("factory_workspace_qubits", "qubits")
    | "latency" => return ("factory_latency_ns", "gate1q_ns")
    | "gates" => return ("factory_gates", "qubits")
    | "decoders" => return ("factory_decoders", "qubits")
    | "classical_data_bandwidth" => return ("factory_classical_bits_us", key)
    | "qubit_routing_bandwidth" => return ("factory_routing_qubits_us", key)
    | "classical_memory" => return ("factory_classical_memory_bits", key)
    | "error_rate" => return ("factory_error_rate_ppq", key)
    | _ => throw s!"spec factory: unknown resource `{key}`"
  else
    let scopePrefix := if scope == "program" then "" else scope ++ "_"
    match key with
    | "qubits" => return (scopePrefix ++ "peak_qubits_max", "qubits")
    | "runtime" => return (scopePrefix ++ "runtime_ns_max", "gate1q_ns")
    | "qubits_min" => return (scopePrefix ++ "peak_qubits_min", "qubits")
    | "runtime_min" => return (scopePrefix ++ "runtime_ns_min", "gate1q_ns")
    | "pending_syndrome_bits" | "returned_ancilla_qubits" =>
        return (scopePrefix ++ key, "qubits")
    | "classical_memory" => return (scopePrefix ++ "classical_memory_bits_max", key)
    | "gates" | "factories" | "decoders" | "classical_data_bandwidth" |
        "qubit_routing_bandwidth" | "ancilla_bandwidth" =>
        if scope == "program" then throw s!"spec program: unsupported service field `{key}`"
        return (scopePrefix ++ "reserved_" ++ key,
          if ["gates", "factories", "decoders"].contains key then "qubits" else key)
    | _ =>
        -- Preserve previously authored exact reporting obligations in the two system demos.
        unless scope == "program" && ["bandwidth_bits_us", "runtime_ns", "peak_qubits",
          "peak_width", "peak_decoders", "peak_factories", "peak_routes", "peak_gates",
          "overlap"].contains key do throw s!"spec {scope}: unknown resource `{key}`"
        return (key, if key == "runtime_ns" then "gate1q_ns"
          else if key == "bandwidth_bits_us" then "classical_data_bandwidth" else "qubits")

def parseResourceClause (scope text : String) : Except String (List (String × Nat)) := do
  let text := trimSpec text
  unless text.startsWith "resource " do throw s!"spec {scope}: expected resource clause"
  let body := trimSpec (text.drop 9).toString
  unless body.startsWith "{" && body.endsWith "}" do
    throw s!"spec {scope}: expected closed resource block"
  let mut result := []
  for entry in ((body.drop 1).toString.dropEnd 1).toString.splitOn "," do
    match entry.splitOn ":" with
    | [key, value] =>
        let (field, dimension) ← resourceField scope (trimSpec key)
        if result.any (fun pair => pair.1 == field) then
          throw s!"spec {scope}: duplicate resource `{key}`"
        result := result ++ [(field, ← parseMachineQuantity dimension value)]
    | _ => throw s!"spec {scope}: malformed resource field"
  let required := if scope == "factory" then
      ["factory_output_qubits", "factory_workspace_qubits", "factory_latency_ns",
       "factory_gates", "factory_decoders", "factory_classical_bits_us",
       "factory_routing_qubits_us"]
    else let p := if scope == "program" then "" else scope ++ "_"
      [p ++ "peak_qubits_max", p ++ "runtime_ns_max"]
  unless required.all (fun key => result.any (fun pair => pair.1 == key)) do
    throw s!"spec {scope}: incomplete resource contract"
  if scope != "factory" && scope != "program" then
    let services := ["gates", "factories", "decoders", "classical_data_bandwidth",
      "qubit_routing_bandwidth", "ancilla_bandwidth"].map (scope ++ "_reserved_" ++ ·)
    if services.any (fun key => result.any (fun pair => pair.1 == key)) &&
        !services.all (fun key => result.any (fun pair => pair.1 == key)) then
      throw s!"spec {scope}: incomplete service profile"
  return result

def parseNamedResourceSpecs (source : String) : Except String (List (String × Nat)) := do
  let mut pending : Option String := none
  let mut names : List String := []
  let mut gadgets : List String := []
  let mut result := []
  for raw in source.splitOn "\n" do
    let line := trimSpec ((raw.splitOn "#").headD "")
    if line.isEmpty then continue
    if line.startsWith "resource_interface" then
      throw "resource_interface requires explicit public-interface evidence; the legacy resource-only reader cannot certify this declaration"
    if line.startsWith "gadget " then
      let name := (((line.drop 7).toString.splitOn "[").headD "").splitOn "(" |>.headD ""
      let name := trimSpec name
      if ["program", "factory"].contains name then throw s!"reserved specification name `{name}`"
      gadgets := gadgets ++ [name]
    match pending with
    | some name =>
        unless raw.startsWith " " || raw.startsWith "\t" do
          throw s!"spec {name}: resource clause must be indented"
        result := result ++ (← parseResourceClause name line)
        pending := none
    | none =>
        if line.startsWith "spec " then
          let header := trimSpec (line.drop 5).toString
          unless header.endsWith ":" do throw "expected `spec name:`"
          let name := trimSpec (header.dropEnd 1).toString
          if name.isEmpty || name.contains ' ' || name.contains '\t' || name.contains ':' then
            throw "invalid system specification name"
          if names.contains name then throw s!"duplicate spec `{name}`"
          names := names ++ [name]
          pending := some name
        else if (raw.startsWith " " || raw.startsWith "\t") && line.startsWith "resource " then
          throw "orphan resource clause outside a named spec"
  if pending.isSome then throw "spec missing its resource clause"
  for name in names do
    unless ["program", "factory"].contains name || gadgets.contains name do
      throw s!"spec `{name}` has no matching gadget"
  return result

end FormalRV.QParamSpecSys
