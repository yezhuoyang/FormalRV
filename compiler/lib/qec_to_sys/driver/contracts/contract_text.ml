(* The text of the derived contracts. *)

(** The services of a contract and their units, in the order of a machine's services. *)
let services =
  [|
    ("gates", "total");
    ("factories", "total");
    ("decoders", "total");
    ("classical_data_bandwidth", "bits/us");
    ("qubit_routing_bandwidth", "qubits/us");
    ("ancilla_bandwidth", "qubits/us");
  |]

let service_name i = fst services.(i)

(** The `spec` block of a gadget from the values of its fields. *)
let gadget name (values : (string * int) list) : string =
  let v k = List.assoc k values in
  Printf.sprintf "spec %s:\n  resource { qubits: %d total, runtime: %d ns, %s%s }" name (v "qubits")
    (v "runtime")
    (Printf.sprintf "service_window: %d .. %d ns, " (v "window_lo") (v "window_hi"))
    (String.concat ", "
       (Array.to_list
          (Array.map (fun (k, unit_name) -> Printf.sprintf "%s: %d %s" k (v k) unit_name) services)))

let program ~qubits ~runtime : string =
  Printf.sprintf "spec program:\n  resource { qubits: %d total, runtime: %d ns }" qubits runtime

(* a printed contract's name and its fields, each with its text *)
let parse (text : string) : (string * (string * string) list) option =
  match String.split_on_char '\n' text with
  | head :: body :: _ when String.length head > 6 && String.sub head 0 5 = "spec " ->
      let name = String.sub head 5 (String.length head - 6) in
      let body = String.trim body in
      let inner = String.sub body 11 (String.length body - 13) in
      let field f =
        Option.map (fun i -> (String.trim (String.sub f 0 i), String.trim f)) (String.index_opt f ':')
      in
      Some (name, List.filter_map field (String.split_on_char ',' inner))
  | _ -> None

(** The fields of the printed maintenance contracts that no body verifies: the VM requires each restated in
    `spec inputs.<contract>` of the machine file. *)
let required_inputs (maintenance : string list) : string list =
  let parsed = List.filter_map parse maintenance in
  let of_a_code (name, _) =
    String.starts_with ~prefix:"maintenance@" name && not (String.contains name '.')
  in
  let codes = List.length (List.filter of_a_code parsed) in
  List.filter_map
    (fun (name, fields) ->
      let input k =
        k = "logical_ancilla" || k = "period" || k = "idle_period"
        || (k = "decoders" && not (List.mem_assoc "decode_batch_rounds" fields))
        || (k = "blocks" && codes > 1)
      in
      match List.filter (fun (k, _) -> input k) fields with
      | [] -> None
      | l ->
          Some
            (Printf.sprintf "spec inputs.%s:\n  resource { %s }" name (String.concat ", " (List.map snd l))))
    parsed
