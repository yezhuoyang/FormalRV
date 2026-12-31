(* The machine of a compile as the listing prints it back: its block, its factories and premises, its input specs. *)

(* The authored machine, as the listing's machine block. *)
let machine_block (m : Sysc_machine.t) : string list =
  let order =
    [
      ("qubits", "qubits");
      ("decoders", "decoders");
      ("factories", "factories");
      ("routes", "routes");
      ("classical_data_bandwidth", "classical_data_bandwidth");
      ("qubit_routing_bandwidth", "qubit_routing_bandwidth");
      ("ancilla_bandwidth", "ancilla_bandwidth");
      ("max_parallel_gates", "max_parallel_gates");
      ("decoder_bandwidth", "decoder_bandwidth");
      ("gate1q", "gate1q_ns");
      ("gate2q", "gate2q_ns");
      ("measure", "measure_ns");
      ("request_ancilla", "reset_ns");
      ("transit", "route_latency_ns");
      ("react", "decoder_latency_ns");
      ("request_magic", "magic_state_latency_ns");
      ("pauli_frame_update", "pauli_frame_update_ns");
      ("classical_memory", "classical_memory");
      ("decoder_window_rounds", "decoder_window_rounds");
    ]
  in
  let fields =
    List.filter_map
      (fun (k, out) ->
        Option.map
          (fun v -> Printf.sprintf "%s: %d %s" out v (Machine_decl.unit_for out))
          (List.assoc_opt k m.Sysc_machine.kvs))
      order
  in
  let model =
    match m.Sysc_machine.decoder_model with
    | Some f -> [ Printf.sprintf "%s: %s ns" Machine_decl.latency_model_key f.Decoder_latency.text ]
    | None -> []
  in
  [ "machine { " ^ String.concat ", " (fields @ model) ^ " }" ]

(* `factory-supply`: the contracts that declare their supply *)
let supply_contracts (m : Sysc_machine.t) : Factory_decl.t list =
  List.filter Sysc_machine.supply_declared
    (List.filter_map Fun.id
       [
         m.Sysc_machine.factory;
         m.Sysc_machine.factory_ccz;
         m.Sysc_machine.factory_autoccz;
         m.Sysc_machine.factory_y;
       ])

(* What the VM carries for a whole run: every factory of every such contract, each keeping one finished
   state until a request takes it, and one latency of warm-up: (the services by the machine's order, the
   factories' qubits, warm-up ns). *)
let supply_load (m : Sysc_machine.t) : int array * int * int =
  let f = m.Sysc_machine.factories and field = Sysc_machine.factory_field in
  List.fold_left
    (fun (v, q, w) c ->
      let held = field c "workspace_qubits" + field c "output_qubits" in
      let per =
        [|
          field c "gates";
          0;
          field c "decoders";
          field c "classical_data_bandwidth";
          field c "qubit_routing_bandwidth";
          Sysc_machine.rate held (field c "latency");
        |]
      in
      ( Array.mapi (fun i x -> if i < Array.length per then x + (f * per.(i)) else x) v,
        q + (f * held),
        max w (field c "latency") ))
    (Sysc_machine.zero_services (), 0, 0)
    (supply_contracts m)

(* The machine's own specs (its factories), as the listing prints them back. *)
let machine_specs (m : Sysc_machine.t) : string list =
  (match m.Sysc_machine.factory with Some x -> [ Factory_decl.declaration x ] | None -> [])
  @ (match m.Sysc_machine.factory_ccz with
    | Some x -> [ Factory_decl.declaration_named "factory_ccz" x ]
    | None -> [])
  @ (match m.Sysc_machine.factory_autoccz with
    | Some x -> [ Factory_decl.declaration_named "factory_autoccz" x ]
    | None -> [])
  @ (match m.Sysc_machine.factory_y with
    | Some x -> [ Factory_decl.declaration_named "factory_y" x ]
    | None -> [])
  @ List.map Premise_decl.declaration m.Sysc_machine.premises

(* The canonical text of a machine input: the machine line in the printer's field order, then
   its specs, one block per line pair, no blank line, LF.  Under `derive-contracts` the input
   file is this text, so the stage's machine member is the input file byte for byte. *)
let canonical_machine ?(inputs : string list = []) (m : Sysc_machine.t) : string =
  String.concat "\n" (machine_block m @ machine_specs m @ inputs) ^ "\n"

(* The `spec inputs.<contract>` blocks of a machine file (the interface of generated specs and
   the VM, maintenance): authored values of the fields of a maintenance contract that no body
   verifies.  They are part of the canonical machine text, in the file's order, and are printed
   back with the machine content; the compiler reads no value from them. *)
let machine_inputs (text : string) : string list =
  let lines = String.split_on_char '\n' (String.concat "" (String.split_on_char '\r' text)) in
  let rec go = function
    | a :: b :: rest when String.length a > 12 && String.sub a 0 12 = "spec inputs." ->
        (a ^ "\n" ^ b) :: go rest
    | _ :: rest -> go rest
    | [] -> []
  in
  go lines
