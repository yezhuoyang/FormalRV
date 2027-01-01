(* A paper's premise, declared in a machine file (docs/design/PREMISE_LAYER.md).

   A premise is a construction a paper relies on and does not demonstrate, priced at the paper's
   own claim: one timed operation that holds the blocks it acts on for `latency`, holds
   `workspace_qubits` more qubits over that time, and charges the five services while it runs.
   It is declared in the machine file and printed back in the listing, with the paper's line it
   comes from:

     spec premise.NAME:
       resource { latency: L ns, workspace_qubits: W total, gates: G total, decoders: D total,
                  classical_data_bandwidth: C bits/us, qubit_routing_bandwidth: R qubits/us,
                  ancilla_bandwidth: A qubits/us }
       source "<paper, section or line: what it claims>"

   The compiler lowers a construction to it only under `premise=NAME`; the VM charges exactly the
   declared cost and lists every premise a verdict used.  A figure that uses one is conditional on
   it: the audited figure is the one without. *)

type t = { name : string; contract : Contract_fields.t; source : string }

let fields =
  Contract_fields.
    [
      ("latency", Time);
      ("workspace_qubits", Count);
      ("gates", Count);
      ("decoders", Count);
      ("classical_data_bandwidth", Bits_per_us);
      ("qubit_routing_bandwidth", Qubits_per_us);
      ("ancilla_bandwidth", Qubits_per_us);
    ]

let schema = Contract_fields.schema fields
let prefix = "spec premise."
let field (p : t) (k : string) : int = Contract_fields.get p.contract k

let valid_name n =
  n <> "" && String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) n

(* The source line: `source "TEXT"`, TEXT without a double quote. *)
let source_of (line : string) : string option =
  let l = String.trim line in
  let n = String.length l in
  if n >= 9 && String.sub l 0 8 = "source \"" && l.[n - 1] = '"' then
    let s = String.sub l 8 (n - 9) in
    if String.contains s '"' || String.trim s = "" then None else Some s
  else None

(* Every premise of a machine text, in the file's order. *)
let of_text (text : string) : t list =
  let lines =
    List.map String.trim (String.split_on_char '\n' (String.concat "" (String.split_on_char '\r' text)))
  in
  let pl = String.length prefix in
  let rec go acc = function
    | header :: rest
      when String.length header > pl + 1
           && String.sub header 0 pl = prefix
           && header.[String.length header - 1] = ':' -> (
        let name = String.sub header pl (String.length header - pl - 1) in
        if not (valid_name name) then Machine_decl.bad "premise: `%s` is not a name" name;
        if List.exists (fun p -> p.name = name) acc then
          Machine_decl.bad "premise: duplicate spec premise.%s" name;
        let rec body text = function
          | [] -> Machine_decl.bad "premise.%s: unclosed resource clause" name
          | line :: rest ->
              let text = text ^ " " ^ line in
              if String.contains line '}' then (text, rest) else body text rest
        in
        let body, rest = body "" rest in
        let body = String.trim body in
        if (not (String.starts_with ~prefix:"resource {" body)) || not (String.ends_with ~suffix:"}" body)
        then Machine_decl.bad "premise.%s: expected resource { field: value unit, ... }" name;
        let contract = Contract_fields.parse schema (String.sub body 10 (String.length body - 11)) in
        if Contract_fields.get contract "latency" <= 0 then
          Machine_decl.bad "premise.%s: latency must be positive" name;
        match rest with
        | line :: rest -> (
            match source_of line with
            | Some source -> go ({ name; contract; source } :: acc) rest
            | None ->
                Machine_decl.bad
                  "premise.%s: the resource clause is followed by `source \"<the paper's line>\"`" name)
        | [] ->
            Machine_decl.bad "premise.%s: the resource clause is followed by `source \"<the paper's line>\"`"
              name)
    | _ :: rest -> go acc rest
    | [] -> List.rev acc
  in
  go [] lines

(* The declaration as the listing prints it back. *)
let declaration (p : t) : string =
  Printf.sprintf "%s%s:\n  %s\n  source \"%s\"" prefix p.name (Contract_fields.render p.contract) p.source

(* The attribution table (docs/design/PREMISE_LAYER.md): a paper's figure and ours without premises, with each
   premise alone and with all of them, as runtime (ns) and peak qubits.  The share of a premise is the part of
   the gap (ours without premises less the paper's) that granting it closes; savings of several premises need not
   add, so the table states each alone and all together.  What is left with every premise granted is ours or the
   paper's own counting. *)
type figure = { runtime_ns : int; qubits : int }

let attribution_table ?(paper : figure option) ~(base : figure) ~(each : (string * figure) list)
    ?(all : figure option) () : string =
  let ms ns = Printf.sprintf "%.3f ms" (float_of_int ns /. 1e6) in
  let share ns =
    match paper with
    | Some p when base.runtime_ns > p.runtime_ns ->
        Printf.sprintf "%.1f%%"
          (100. *. float_of_int (base.runtime_ns - ns) /. float_of_int (base.runtime_ns - p.runtime_ns))
    | _ -> ""
  in
  let row label premises (f : figure) closes =
    Printf.sprintf "| %s | %s | %s | %d | %s |" label premises (ms f.runtime_ns) f.qubits closes
  in
  String.concat "\n"
    ([
       "| Figure | Premises granted | Runtime | Peak qubits | Share of the gap the premises close |";
       "|---|---|---:|---:|---:|";
     ]
    @ (match paper with Some p -> [ row "the paper's" "-" p "" ] | None -> [])
    @ [ row "ours, audited" "none" base "" ]
    @ List.map (fun (name, f) -> row "ours" name f (share f.runtime_ns)) each
    @
    match all with
    | Some f -> [ row "ours" (String.concat ", " (List.map fst each)) f (share f.runtime_ns) ]
    | None -> [])
  ^ "\n"
