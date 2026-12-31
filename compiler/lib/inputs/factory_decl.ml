(* Factory implementation contract, separate from the machine's physical supply.
   The compiler checks output width, latency and physical workspace; Lean checks the full
   resource contract against requests, allocation/release and service reservations. *)
type t = Contract_fields.t

let base_fields = Contract_fields.(["output_qubits",Count;"workspace_qubits",Count;
  "latency",Time;"gates",Count;"decoders",Count;"classical_data_bandwidth",Bits_per_us;
  "qubit_routing_bandwidth",Qubits_per_us])
let schema = Contract_fields.schema base_fields
(* Two optional fields, after the base fields in this order when declared: an upper bound on the
   contract's own classical memory, and its preset error rate, the probability that a delivered
   state is faulty (parts per 10^15; the resource VM sums it over the requests it runs). *)
let optional_fields = Contract_fields.(["classical_memory",Bits; "error_rate",Ppq;
  (* the supply of `factory-supply` (docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md, rule 2) *)
  "output_period",Time; "delivery",Time])
let declares key contents =
  List.exists (fun entry -> match String.split_on_char ':' entry with
    | k :: _ -> String.trim k = key | [] -> false)
    (String.split_on_char ',' contents)
let schema_of contents =
  Contract_fields.schema (base_fields @ List.filter (fun (k, _) -> declares k contents) optional_fields)
let of_fields = Contract_fields.of_bindings schema
let fields = Contract_fields.bindings
let workspace_qubits contract = Contract_fields.get contract "workspace_qubits"
let error_rate contract = List.assoc_opt "error_rate" (Contract_fields.bindings contract)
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
            "a magic state of this program's code is %d qubits and the machine's factory delivers %d (its `output_qubits`): the machine is for another code"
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
        find (Some (Contract_fields.parse (schema_of contents) contents)) rest
    | _ :: rest -> find found rest in
  find None lines

let of_text text = of_text_named "factory" text
