(* Factory implementation contract, separate from the machine's physical supply.
   The compiler checks output width, latency and physical workspace; Lean checks the full
   resource contract against requests, allocation/release and service reservations. *)
type t = Contract_fields.t

let base_fields = Contract_fields.(["output_qubits",Count;"workspace_qubits",Count;
  "latency",Time;"gates",Count;"decoders",Count;"classical_data_bandwidth",Bits_per_us;
  "qubit_routing_bandwidth",Qubits_per_us])
let schema = Contract_fields.schema base_fields
(* A contract may also promise an upper bound on its own classical memory. The field is
   optional: a contract that declares it has this schema, with the bound last. *)
let memory_schema = Contract_fields.(schema (base_fields @ ["classical_memory",Bits]))
let declares_memory contents =
  List.exists (fun entry -> match String.split_on_char ':' entry with
    | key :: _ -> String.trim key = "classical_memory" | [] -> false)
    (String.split_on_char ',' contents)
let of_fields = Contract_fields.of_bindings schema
let fields = Contract_fields.bindings
let workspace_qubits contract = Contract_fields.get contract "workspace_qubits"
let declaration contract = "spec factory:\n  " ^ Contract_fields.render contract
let declaration_named name contract = "spec " ^ name ^ ":\n  " ^ Contract_fields.render contract

(* Match the latency part of VerifiedResources.factoryFits before emitting any
   request. The machine hold is not permission to shorten an implementation's
   authored minimum latency. Field completeness/uniqueness is enforced at construction. *)
let check_latency ~hold_ns contract =
  let minimum=Contract_fields.get contract "latency" in
  if minimum > 0 && minimum <= hold_ns then Ok () else Error (Printf.sprintf
      "request_magic hold %d ns cannot satisfy factory latency %d ns (required positive and no greater than the hold)"
      hold_ns minimum)

(* Output width is the whole encoded state: one code block for T, three for CCZ.
   A contract for another width cannot justify this request's resource footprint. *)
let check_request ~output_qubits ~hold_ns contract =
  match check_latency ~hold_ns contract with
  | Error _ as error -> error
  | Ok () ->
      let output=Contract_fields.get contract "output_qubits" in
      let workspace=workspace_qubits contract in
      if output<=0 || output<>output_qubits then
          Error (Printf.sprintf
            "request_magic needs %d output qubits but the factory contract declares %d"
            output_qubits output)
      else if workspace<=0 then Error "request_magic requires positive factory workspace"
      else Ok ()

(* The lowering path supplies a payload, not an independently maintained count.
   Return that same payload so the admitted and emitted output cannot diverge. *)
let admit_request ~(ports : Service_ports.qubits Service_ports.t) ~hold_ns contract =
  let output=Contract_fields.get contract "output_qubits" in
  match check_request ~output_qubits:output ~hold_ns contract with
  | Error _ as error -> error
  | Ok () -> match Service_ports.exact ~expected:(Gexpr.Lit output) ports with
    | Error message -> Error ("request_magic: " ^ message)
    | Ok () -> Ok ports

let of_text_named name text =
  let strip line = String.trim (List.hd (String.split_on_char '#' line)) in
  let lines = List.map strip (String.split_on_char '\n' text) in
  let rec find found = function
    | [] -> found
    | header :: rest when header = "spec " ^ name ^ ":" ->
        if Option.is_some found then Machine_decl.bad "duplicate factory specification";
        let rec body acc = function
          | [] -> Machine_decl.bad "unclosed factory resource specification"
          | line :: rest ->
              let acc = acc ^ " " ^ line in
              if String.contains line '}' then acc, rest else body acc rest in
        let body, rest = body "" rest in
        let body = String.trim body in
        if not (String.starts_with ~prefix:"resource {" body) ||
            not (String.ends_with ~suffix:"}" body) then
          Machine_decl.bad "factory: expected resource { field: value unit, ... }";
        let contents = String.sub body 10 (String.length body - 11) in
        let schema = if declares_memory contents then memory_schema else schema in
        find (Some (Contract_fields.parse schema contents)) rest
    | _ :: rest -> find found rest in
  find None lines

let of_text text = of_text_named "factory" text
