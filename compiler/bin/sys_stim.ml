(* sys_stim: a noisy Stim circuit from a `.sysprog` gadget under a `.noise` profile
   (docs/design/STIM_LER_EXPORT.md).

     sys_stim memory LISTING --gadget NAME --code CODE --distance D --rounds R --basis Z|X
                     --noise PROFILE [--period NS] [--bind NAME=VALUE]... [--drop TAG]...
                     [-o OUT.stim] [--summary OUT.json]
     sys_stim distance MODEL.dem

   `memory` builds the memory experiment of a round gadget: the data block prepared in the basis, R
   calls at the cadence (default: the gadget's span), every data qubit measured. The circuit is
   checked without noise: every detector is deterministic and the observable is constant, or the
   command fails. `--drop TAG` leaves out the noise of one origin (idle, busy, gate, measure, reset,
   route, spectator, erase), for attribution. The summary records the inputs' digests, the circuit's
   size and the noise instructions per origin. The command fails when the declared detectors do not
   span the detector space, unless --allow-incomplete-detectors.

   `distance` reads `stim analyze_errors --decompose_errors` output and prints its graph-like
   distance. *)

open Formalrv_compile

let usage () =
  prerr_endline "usage: sys_stim memory LISTING --gadget NAME --code CODE --distance D --rounds R \
                 --basis Z|X --noise PROFILE [--period NS] [--bind NAME=VALUE]... [--drop TAG]... \
                 [-o OUT.stim] [--summary OUT.json]";
  exit 2

let json_string s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (fun c -> match c with
    | '"' -> Buffer.add_string b "\\\"" | '\\' -> Buffer.add_string b "\\\\"
    | '\n' -> Buffer.add_string b "\\n"
    | c when Char.code c < 0x20 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c) s;
  Buffer.add_char b '"';
  Buffer.contents b

let () =
  let args = Array.to_list Sys.argv in
  let mode, listing, rest = match args with
    | _ :: mode :: listing :: rest -> (mode, listing, rest)
    | _ -> usage () in
  if mode = "distance" then begin
    (* sys_stim distance MODEL.dem: the graph-like distance of `stim analyze_errors --decompose_errors` *)
    match Dem_distance.parse (Artifact_io.read_file listing) with
    | m ->
        Printf.printf "{\"detectors\": %d, \"observables\": %d, \"components\": %d, \"hyperedges\": %d, \"graphlike_distance\": %s}\n"
          m.detectors m.observables (List.length m.components) m.hyperedges
          (match Dem_distance.distance m with Some d -> string_of_int d | None -> "null");
        exit 0
    | exception Dem_distance.Dem_error e -> Printf.eprintf "sys_stim: %s\n" e; exit 1
  end;
  if mode <> "memory" then usage ();
  let gadget = ref None and code = ref None and distance = ref 0 and rounds = ref 0 and basis = ref None
  and noise = ref None and period = ref None and bindings = ref [] and drop = ref [] and out = ref None
  and summary = ref None and allow_incomplete = ref false in
  let rec parse = function
    | [] -> ()
    | "--gadget" :: v :: r -> gadget := Some v; parse r
    | "--code" :: v :: r -> code := Some v; parse r
    | "--distance" :: v :: r -> distance := int_of_string v; parse r
    | "--rounds" :: v :: r -> rounds := int_of_string v; parse r
    | "--basis" :: "Z" :: r -> basis := Some Memory_harness.Z; parse r
    | "--basis" :: "X" :: r -> basis := Some Memory_harness.X; parse r
    | "--noise" :: v :: r -> noise := Some v; parse r
    | "--period" :: v :: r -> period := Some (int_of_string v); parse r
    | "--bind" :: v :: r ->
        (match String.split_on_char '=' v with
         | [ k; x ] -> bindings := (String.trim k, int_of_string (String.trim x)) :: !bindings
         | _ -> usage ());
        parse r
    | "--drop" :: v :: r ->
        if not (List.mem v Noisy_circuit.tag_names) then
          (Printf.eprintf "sys_stim: unknown tag %s (%s)\n" v (String.concat ", " Noisy_circuit.tag_names); exit 2);
        drop := v :: !drop; parse r
    | "-o" :: v :: r -> out := Some v; parse r
    | "--allow-incomplete-detectors" :: r -> allow_incomplete := true; parse r
    | "--summary" :: v :: r -> summary := Some v; parse r
    | a :: _ -> Printf.eprintf "sys_stim: unknown argument %s\n" a; usage () in
  parse rest;
  let need name = function Some v -> v | None -> Printf.eprintf "sys_stim: %s is required\n" name; exit 2 in
  let gadget = need "--gadget" !gadget and code_name = need "--code" !code
  and basis = need "--basis" !basis and noise_path = need "--noise" !noise in
  if !rounds <= 0 then (prerr_endline "sys_stim: --rounds must be positive"; exit 2);
  try
    let listing_text = Artifact_io.read_file listing in
    let parsed = Sys_text_input.parse listing_text in
    let code = Code.of_name code_name !distance in
    let profile_text = Artifact_io.read_file noise_path in
    let profile = Noise_profile.parse profile_text in
    let bound = Noise_profile.bind profile ~machine:parsed.machine in
    let spec = { Memory_harness.gadget; rounds = !rounds; period_ns = !period; code; basis } in
    let built = Memory_harness.build parsed.file ~machine:parsed.machine ~tables:parsed.tables
        ~bindings:(List.rev !bindings) spec in
    let text, s = Noisy_circuit.build ~drop:!drop bound built.expanded ~observables:built.observables
        ~role_of:built.role_of in
    if s.detectors <> s.detector_space && not !allow_incomplete then begin
      Printf.eprintf "sys_stim: %d detectors declared, the detector space has dimension %d; a decoder \
                      given fewer detectors overstates the logical error rate \
                      (--allow-incomplete-detectors to write it anyway)\n" s.detectors s.detector_space;
      exit 1
    end;
    (match !out with
     | Some path -> Out_channel.with_open_bin path (fun oc -> output_string oc text)
     | None -> print_string text);
    let fields = [
      ("listing", json_string listing); ("listing_md5", json_string (Digest.to_hex (Digest.string listing_text)));
      ("profile", json_string profile.name); ("profile_md5", json_string (Digest.to_hex (Digest.string profile_text)));
      ("gadget", json_string gadget); ("code", json_string code.name); ("distance", string_of_int code.d);
      ("rounds", string_of_int !rounds); ("basis", json_string (if basis = Memory_harness.Z then "Z" else "X"));
      ("span_ns", string_of_int built.span_ns); ("period_ns", string_of_int built.period_ns);
      ("qubits", string_of_int s.qubits); ("operations", string_of_int s.operations);
      ("detectors", string_of_int s.detectors); ("detector_space", string_of_int s.detector_space);
      ("records", string_of_int s.records);
      ("duration_ns", string_of_int s.duration_ns); ("idle_fraction", Printf.sprintf "%.6f" s.idle_fraction);
      ("dropped", "[" ^ String.concat ", " (List.map json_string (List.rev !drop)) ^ "]");
      ("noise_instructions", "{" ^ String.concat ", " (List.map (fun (t, n) -> json_string t ^ ": " ^ string_of_int n) s.channels) ^ "}");
    ] in
    let json = "{\n" ^ String.concat ",\n" (List.map (fun (k, v) -> "  " ^ json_string k ^ ": " ^ v) fields) ^ "\n}\n" in
    (match !summary with
     | Some path -> Out_channel.with_open_bin path (fun oc -> output_string oc json)
     | None -> prerr_string json)
  with
  | Sys_expand.Unsupported m -> Printf.eprintf "sys_stim: unsupported: %s\n" m; exit 1
  | Noise_profile.Profile_error (l, m) -> Printf.eprintf "sys_stim: %s:%d: %s\n" noise_path l m; exit 1
  | Record_tracker.Not_deterministic m -> Printf.eprintf "sys_stim: observable not deterministic: %s\n" m; exit 1
  | Failure m -> Printf.eprintf "sys_stim: %s\n" m; exit 1
