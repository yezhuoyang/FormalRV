type dimension = Count | Time | Bits_per_us | Qubits_per_us | Bits | Ppq
type schema = (string * dimension) list
type t = { schema : schema; values : int list }

let bad fmt = Printf.ksprintf (fun s -> raise (Machine_decl.Bad ("contract: " ^ s))) fmt

let schema fields =
  ignore (Machine_decl.unique fields);
  List.iter
    (fun (key, _) ->
      if
        key = ""
        || not
             (String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) key)
      then bad "invalid field name")
    fields;
  fields

let of_bindings schema fields =
  ignore (Machine_decl.unique fields);
  List.iter
    (fun (key, value) ->
      if not (List.mem_assoc key schema) then bad "unknown field `%s`" key;
      if value < 0 then bad "negative field `%s`" key)
    fields;
  let values =
    List.map
      (fun (key, _) ->
        match List.assoc_opt key fields with
        | Some value -> value
        | None -> bad "missing required field `%s`" key)
      schema
  in
  { schema; values }

let bindings t = List.map2 (fun (key, _) value -> (key, value)) t.schema t.values

let get t key =
  match List.assoc_opt key (bindings t) with
  | Some n -> n
  | None -> bad "field `%s` is not in this schema" key

let unit = function
  | Count -> "total"
  | Time -> "ns"
  | Bits_per_us -> "bits/us"
  | Qubits_per_us -> "qubits/us"
  | Bits -> "bits"
  | Ppq -> "ppq"

let quantity dimension value =
  Machine_decl.quantity
    (match dimension with
    | Count -> "qubits"
    | Time -> "gate1q_ns"
    | Bits_per_us -> "classical_data_bandwidth"
    | Qubits_per_us -> "qubit_routing_bandwidth"
    | Bits -> "classical_memory"
    | Ppq -> "error_rate")
    value

let parse schema text =
  let fields =
    String.split_on_char ',' text
    |> List.map (fun entry ->
           match String.split_on_char ':' entry with
           | [ key; value ] ->
               let key = String.trim key in
               let dimension =
                 match List.assoc_opt key schema with Some d -> d | None -> bad "unknown field `%s`" key
               in
               (key, quantity dimension value)
           | _ -> bad "malformed resource field")
  in
  of_bindings schema fields

let render t =
  "resource { "
  ^ String.concat ", "
      (List.map2
         (fun (key, dimension) value -> Printf.sprintf "%s: %d %s" key value (unit dimension))
         t.schema t.values)
  ^ " }"
