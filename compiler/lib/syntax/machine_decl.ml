(* machine_decl — the authored machine, read and never invented.

   The user fills in the machine and the spec; the compiler does not know them.
     A latency typed into the emitter as a literal would make a listing state the
     compiler's opinion of a machine, not the paper's.  This module reads a machine
     the source declares:

       machine { qubits: 9739 total, factories: 1 total,
                 max_parallel_gates: 1 total, decoders: 5 total,
                 classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 16 qubits/us,
                 ancilla_bandwidth: 64 qubits/us,
                 gate1q_ns: 25 ns, gate2q_ns: 50 ns,
                 measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 1000 ns,
                 decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns,
                 pauli_frame_update_ns: 25 ns }

   Every value carries a unit, including fields named `_ns`. Standalone input files
   support multiline blocks. The compatibility `key=value unit` spelling also requires
   explicit units. Microseconds convert exactly to nanoseconds with overflow checked.

   The parser can represent partial declarations for explicit test-record overrides.
   Production lowering calls require_complete: all timing, footprint and canonical
   capacity fields must be authored. A missing machine is a compilation error.

   An unknown key is a refusal, not a skip.  `mesure=550` silently ignored
     would ship a listing at the default 550 while its source says something
     else, and the source is the thing a reviewer reads.  Same reasoning as the
     `.qppm` reader's strict top-level arm (`qppm_parse.ml:696`): a declaration
     that is dropped in silence is worse than one that is refused. *)

exception Bad of string

let bad fmt = Printf.ksprintf (fun s -> raise (Bad s)) fmt
let trim = String.trim
let starts_with p s = String.length s >= String.length p && String.sub s 0 (String.length p) = p

(* The key set is the `.sysprog` header's key set, and that is not a
    coincidence: `cycle`/`react`/`factories` are the two `# cycle` / `# schedule`
    lines, the remaining eight are the `# holds` line, in its own order.
    `d` is deliberately absent — it comes from the `code` line; declaring it twice is the drift
    `FormalRV/System/Machine.lean` (`ge2021_distance_matches_code`) exists to
    forbid. *)
(* The supply half of the machine -- what the hardware has, as opposed to how long
    its operations take.  These reach the `machine { … }` block and nothing else: the
    clock never reads them, so they are carried verbatim and not folded into [machine]. *)
let supply_keys : string list =
  [
    "qubits";
    "decoders";
    "bandwidth";
    "routes";
    "max_parallel_gates";
    "classical_data_bandwidth";
    "qubit_routing_bandwidth";
    "ancilla_bandwidth" (* One decoding job's input rate. *);
    "decoder_bandwidth"
    (* Optional: the capacity on live classical bits, and the
     rounds of syndrome history a decoder keeps per maintained block. *);
    "classical_memory";
    "decoder_window_rounds";
  ]

let keys : string list =
  [
    "react";
    "factories";
    "gate1q";
    "gate2q";
    "measure";
    "transit";
    "request_ancilla";
    "request_magic";
    "decode_syndrome";
    "pauli_frame_update";
  ]

let output_names =
  [
    ("react", "decoder_latency_ns");
    ("decode_syndrome", "decoder_latency_ns");
    ("gate1q", "gate1q_ns");
    ("gate2q", "gate2q_ns");
    ("measure", "measure_ns");
    ("transit", "route_latency_ns");
    ("request_ancilla", "reset_ns");
    ("request_magic", "magic_state_latency_ns");
    ("pauli_frame_update", "pauli_frame_update_ns");
  ]

let output_name key = match List.assoc_opt key output_names with Some name -> name | None -> key

let unit_for key =
  match output_name key with
  | "classical_data_bandwidth" | "decoder_bandwidth" | "bandwidth" -> "bits/us"
  | "qubit_routing_bandwidth" | "ancilla_bandwidth" -> "qubits/us"
  | "qubits" | "factories" | "decoders" | "routes" | "max_parallel_gates" | "decoder_count"
  | "decoder_window_rounds" ->
      "total"
  | "classical_memory" -> "bits"
  (* a factory contract's preset probability that a delivered state is faulty, in parts per 10^15 *)
  | "error_rate" -> "ppq"
  | "gate1q_ns" | "gate2q_ns" | "measure_ns" | "reset_ns" | "route_latency_ns" | "decoder_latency_ns"
  | "magic_state_latency_ns" | "pauli_frame_update_ns" | "transport_ns" | "ancilla_prep_ns" ->
      "ns"
  | key -> bad "machine: unknown field `%s`" key

let words text =
  String.map (function '\n' | '\r' | '\t' -> ' ' | c -> c) text
  |> String.split_on_char ' '
  |> List.filter (fun s -> s <> "")

(* A probability per state in parts per 10^6, 10^9 or 10^12, kept in parts per 10^15. *)
let rate_units = [ ("ppm", 1_000_000_000); ("ppb", 1_000_000); ("ppt", 1_000) ]

let quantity key text =
  let expected = unit_for key in
  match words text with
  | [ _ ] -> bad "machine: missing unit (field `%s`)" key
  | [ value; unit ] ->
      if
        not
          (List.mem unit [ "total"; "ns"; "us"; "bits"; "bits/us"; "qubits/us"; "ppq" ]
          || List.mem_assoc unit rate_units)
      then bad "machine: unknown unit `%s` (field `%s`)" unit key;
      if
        unit <> expected
        && (not (expected = "ns" && unit = "us"))
        && not (expected = "ppq" && List.mem_assoc unit rate_units)
      then bad "machine: wrong dimension `%s`; expected %s (field `%s`)" unit expected key;
      let n =
        match int_of_string_opt value with
        | Some n when n >= 0 && String.for_all (fun c -> c >= '0' && c <= '9') value -> n
        | _ -> bad "machine: expected a nonnegative decimal integer (field `%s`)" key
      in
      (* A decoder works on at least one round of syndrome history; a zero window would
         size every maintained block's buffer to nothing. *)
      if key = "decoder_window_rounds" && n = 0 then
        bad
          "machine: `decoder_window_rounds` must be positive (a decoder keeps at least one round of syndrome \
           history)";
      let scale =
        if unit = "us" then 1000 else match List.assoc_opt unit rate_units with Some s -> s | None -> 1
      in
      if n > max_int / scale then bad "machine: conversion overflow (field `%s`)" key;
      n * scale
  | _ -> bad "machine: expected value and explicit unit (field `%s`)" key

let unique out =
  List.iter
    (fun (k, _) ->
      if List.length (List.filter (fun (k', _) -> k' = k) out) > 1 then
        bad "`machine`: field `%s` declared twice" k)
    out;
  out

(* `decoder_latency_model: F ns`: the decoder's latency as an expression
   in a job's input bits `n` (Decoder_latency).  Not an integer field: [parse_block] leaves it out
   and [latency_model_of_text] reads its text. *)
let latency_model_key = "decoder_latency_model"

(* Canonical source/output syntax. Units are checked before normalization to integers. *)
let parse_block line =
  let t =
    String.split_on_char '\n' line
    |> List.map (fun part ->
           match String.index_opt part '#' with Some i -> String.sub part 0 i | None -> part)
    |> String.concat " " |> trim
  in
  if not (starts_with "machine " t) then bad "not a machine declaration";
  let body = trim (String.sub t 8 (String.length t - 8)) in
  if (not (starts_with "{" body)) || not (String.ends_with ~suffix:"}" body) then
    bad "machine: expected a closed { key: value unit, ... } block";
  let body = String.sub body 1 (String.length body - 2) in
  if trim body = "" then bad "machine declares nothing";
  unique
    (List.filter_map
       (fun entry ->
         match String.split_on_char ':' entry with
         | [ key; _ ] when trim key = latency_model_key -> None
         | [ key; value ] ->
             let key = trim key in
             Some (key, quantity key value)
         | _ -> bad "machine: malformed field `%s`" entry)
       (String.split_on_char ',' body))

let parse_line line =
  let t = trim line in
  if starts_with "machine " t && starts_with "{" (trim (String.sub t 8 (String.length t - 8))) then
    let canonical = parse_block t in
    let fields =
      List.map
        (fun (key, value) ->
          let key =
            match List.find_opt (fun (_, out) -> out = key) output_names with
            | Some (name, _) -> name
            | None -> key
          in
          if not (List.mem key keys || List.mem key supply_keys) then
            bad "machine: unsupported compiler input `%s`" key;
          (key, value))
        canonical
    in
    match List.assoc_opt "react" fields with
    | Some value -> fields @ [ ("decode_syndrome", value) ]
    | None -> fields
  else begin
    if not (starts_with "machine " t) then bad "not a machine declaration";
    if List.exists (fun w -> starts_with latency_model_key w) (words t) then
      bad "machine: `%s` needs the `machine { key: value unit, ... }` form" latency_model_key;
    let rec entries = function
      | [] -> []
      | kv :: unit :: rest -> (
          if String.contains unit '=' then bad "machine: missing unit after `%s`" kv;
          match String.split_on_char '=' kv with
          | [ key; value ] ->
              if not (List.mem key keys || List.mem key supply_keys) then
                bad "machine: unknown field `%s`" key;
              (key, quantity key (value ^ " " ^ unit)) :: entries rest
          | _ -> bad "machine: expected key=value unit")
      | [ kv ] -> bad "machine: missing unit after `%s`" kv
    in
    let body = String.sub t 8 (String.length t - 8) in
    unique (entries (words (String.map (fun c -> if c = ',' then ' ' else c) body)))
  end

(** The declaration as it sits in a file — the root `.prog`'s preamble carries it into the `.qppm`, and this
    reads it back out of the `.qppm` text.

    Top-level only (column 0), because an indented `machine` inside a block is not a header line. At most one:
    two would mean two answers to "what machine is this listing scheduled on", and picking either is
    inventing. *)
let block_of_lines (lines : string list) : string option =
  let strip_comment line =
    match String.index_opt line '#' with Some i -> String.sub line 0 i | None -> line
  in
  let rec collect pending found = function
    | [] -> ( match pending with Some _ -> bad "machine: unclosed declaration" | None -> List.rev found)
    | raw :: rest -> (
        let line = strip_comment raw in
        match pending with
        | Some prior ->
            let joined = prior ^ " " ^ trim line in
            if String.contains line '}' then collect None (joined :: found) rest
            else collect (Some joined) found rest
        | None ->
            if starts_with "machine " line then
              if String.contains line '{' && not (String.contains line '}') then
                collect (Some line) found rest
              else collect None (line :: found) rest
            else collect None found rest)
  in
  let hits = collect None [] lines in
  match hits with
  | [] -> None
  | [ l ] -> Some l
  | _ -> bad "%d `machine` declarations; a listing is scheduled on ONE machine" (List.length hits)

let of_lines (lines : string list) : (string * int) list option = Option.map parse_line (block_of_lines lines)
let of_text (txt : string) : (string * int) list option = of_lines (String.split_on_char '\n' txt)

(** The text `F` of `decoder_latency_model: F ns`, when the machine declares it (Decoder_latency reads it). *)
let latency_model_of_text (txt : string) : string option =
  match block_of_lines (String.split_on_char '\n' txt) with
  | None -> None
  | Some line -> (
      let t = trim line in
      let body =
        match (String.index_opt t '{', String.rindex_opt t '}') with
        | Some i, Some j when j > i -> String.sub t (i + 1) (j - i - 1)
        | _ -> ""
      in
      let found =
        List.filter_map
          (fun entry ->
            match String.split_on_char ':' entry with
            | [ key; value ] when trim key = latency_model_key -> (
                match List.rev (words value) with
                | "ns" :: (_ :: _ as rest) -> Some (String.concat " " (List.rev rest))
                | _ -> bad "machine: `%s` must be an expression followed by its unit `ns`" latency_model_key)
            | _ -> None)
          (String.split_on_char ',' body)
      in
      match found with
      | [] -> None
      | [ f ] -> Some f
      | _ -> bad "`machine`: field `%s` declared twice" latency_model_key)

(** Production lowering needs a complete machine. Partial declarations remain useful only as explicit record
    overrides in internal tests; they are not standalone compiler inputs. *)
let require_complete (kvs : (string * int) list) : (string * int) list =
  let required =
    keys
    @ [
        "qubits";
        "decoders";
        "max_parallel_gates";
        "classical_data_bandwidth";
        "qubit_routing_bandwidth";
        "ancilla_bandwidth";
      ]
  in
  List.iter
    (fun key ->
      if not (List.mem_assoc key kvs) then
        bad "missing required machine input `%s`; lowering never supplies implicit defaults" key)
    required;
  List.iter
    (fun key -> if List.assoc key kvs <= 0 then bad "machine timing `%s` must be positive" key)
    [
      "react";
      "gate1q";
      "gate2q";
      "measure";
      "transit";
      "request_ancilla";
      "request_magic";
      "decode_syndrome";
      "pauli_frame_update";
    ];
  if List.assoc "react" kvs <> List.assoc "decode_syndrome" kvs then
    bad "machine react and decode_syndrome must agree";
  (match List.assoc_opt "bandwidth" kvs with
  | Some value when value <> List.assoc "classical_data_bandwidth" kvs ->
      bad "legacy bandwidth and classical_data_bandwidth disagree"
  | _ -> ());
  kvs

let required_of_text txt =
  match of_text txt with
  | Some kvs -> require_complete kvs
  | None -> bad "missing machine specification; supply --machine FILE or a sibling .machine file"

(** Pretty, for a driver that wants to say which machine it compiled against — a number nobody printed is a
    number nobody checked. *)
let pretty (kvs : (string * int) list) : string =
  String.concat " " (List.map (fun (k, v) -> Printf.sprintf "%s=%d %s" k v (unit_for k)) kvs)
