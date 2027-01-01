(* `sys_stim memory` and `sys_stim program`: a noisy Stim circuit of a listing, and a summary of what it holds
   (docs/design/STIM_LER_EXPORT.md). *)

let quoted = Json_text.quoted
let record = Json_text.Spaced.record
let list = Json_text.Spaced.list

type experiment = {
  expanded : Sys_expand.result;
  observables : Noisy_circuit.observable list;
  role_of : site:string -> string * int -> int option;
  fields : (string * string) list; (* what the summary says of it *)
}

let common = [ "--noise"; "--bind"; "--drop"; "--codes-from"; "-o"; "--summary" ]
let switches = [ "--allow-incomplete-detectors" ]
let memory_options = [ "--gadget"; "--code"; "--distance"; "--rounds"; "--basis"; "--period" ] @ common
let program_options = [ "--block"; "--logical"; "--outcome"; "--call"; "--maintain-with" ] @ common
let program_switches = [ "--maintain"; "--no-maintenance" ] @ switches
let basis_name = function Memory_harness.Z -> "Z" | Memory_harness.X -> "X"
let refuse_value option form text = failwith (Printf.sprintf "`%s` takes %s, not `%s`" option form text)

let basis (text : string) : Memory_harness.basis =
  match text with "Z" -> Z | "X" -> X | _ -> refuse_value "--basis" "Z or X" text

(* A list of whole numbers with commas between them. *)
let numbers option form (text : string) : int list =
  let number n =
    match int_of_string_opt (String.trim n) with Some n -> n | None -> refuse_value option form text
  in
  if String.trim text = "" then [] else List.map number (String.split_on_char ',' text)

(* `GADGET(2,0)` is the name and what stands between the brackets. *)
let bracketed option form (opening, closing) (text : string) : string * string =
  match String.index_opt text opening with
  | Some i when text.[String.length text - 1] = closing ->
      (String.sub text 0 i, String.sub text (i + 1) (String.length text - i - 2))
  | _ -> refuse_value option form text

let call (text : string) : string * int list =
  let form = "GADGET(NUMBER,...)" in
  let gadget, arguments = bracketed "--call" form ('(', ')') text in
  (gadget, numbers "--call" form arguments)

let outcome (text : string) : (string * int) list =
  let form = "REG[INDEX],..." in
  let cell text =
    let register, index = bracketed "--outcome" form ('[', ']') text in
    match int_of_string_opt index with Some i -> (register, i) | None -> refuse_value "--outcome" form text
  in
  List.map cell (String.split_on_char ',' text)

(* A code by its name.  One that the registry does not hold is looked up in the `codes:` of a `.qec`. *)
let code_of (given : Command_line.t) : string -> int -> Code.block =
  let declared_in path = (Qec_text_input.parse (Artifact_io.read_file path)).codes in
  let declared = Option.fold ~none:[] ~some:declared_in (Command_line.value given "--codes-from") in
  Code.resolve ~declared

let block (given : Command_line.t) (text : string) : Program_harness.block =
  match String.split_on_char ':' text with
  | [ base; code; distance; (("Z" | "X") as axis) ] -> (
      match (int_of_string_opt base, int_of_string_opt distance) with
      | Some base, Some d -> { base; code = code_of given code d; basis = basis axis }
      | _ -> refuse_value "--block" "BASE:CODE:DISTANCE:Z|X" text)
  | _ -> refuse_value "--block" "BASE:CODE:DISTANCE:Z|X" text

(* A block is prepared in the basis, goes through the rounds of a gadget, and is read out. *)
let memory (given : Command_line.t) (listing : Sys_text_input.t) : experiment =
  let required = Command_line.required given in
  let positive name = Command_line.(demand name "NUMBER" (positive given name)) in
  let gadget = required "--gadget" "NAME" and basis = basis (required "--basis" "Z|X") in
  let code = code_of given (required "--code" "NAME") (positive "--distance") in
  let rounds = positive "--rounds" and period_ns = Command_line.number given "--period" in
  let built =
    Memory_harness.build listing.file ~machine:listing.machine ~tables:listing.tables
      ~bindings:(Command_line.bindings given "--bind")
      { gadget; rounds; period_ns; code; basis }
  in
  {
    expanded = built.expanded;
    observables = built.observables;
    role_of = built.role_of;
    fields =
      [
        ("gadget", quoted gadget);
        ("code", quoted code.name);
        ("distance", string_of_int code.d);
        ("rounds", string_of_int rounds);
        ("basis", quoted (basis_name basis));
        ("span_ns", string_of_int built.span_ns);
        ("period_ns", string_of_int built.period_ns);
      ];
  }

(* The listing, with the round helpers that it lacks taken from another one, compiled for the same code and machine. *)
let with_helpers_of (path : string) (file : Sys_ast.sys_file) : Sys_ast.sys_file =
  let other = (Sys_text_input.parse (Artifact_io.read_file path)).file in
  let have = List.map (fun (g : Sys_ast.gadget) -> g.gname) file.gadgets in
  let is_new_helper (g : Sys_ast.gadget) =
    g.gformals = [ "dbase"; "abase"; "cbase" ] && not (List.mem g.gname have)
  in
  { file with gadgets = file.gadgets @ List.filter is_new_helper other.gadgets }

(* Blocks are prepared, the program's body or one call of a gadget runs, and the blocks are read out.  Idle blocks are
   maintained as the listing declares it, or as told. *)
let program (given : Command_line.t) (listing : Sys_text_input.t) : experiment =
  let values name read = List.map read (Command_line.values given name) in
  let declared = List.mem "maintenance background" (List.map String.trim listing.directives) in
  let spec =
    {
      Program_harness.call = Option.map call (Command_line.value given "--call");
      blocks = values "--block" (block given);
      logicals = values "--logical" (numbers "--logical" "BLOCK,...");
      outcomes = values "--outcome" outcome;
      maintain =
        Command_line.switch given "--maintain"
        || (declared && not (Command_line.switch given "--no-maintenance"));
    }
  in
  if spec.blocks = [] then failwith "`program` needs a `--block BASE:CODE:DISTANCE:Z|X`";
  let file =
    Option.fold ~none:Fun.id ~some:with_helpers_of (Command_line.value given "--maintain-with") listing.file
  in
  let built =
    Program_harness.build file ~machine:listing.machine ~tables:listing.tables
      ~bindings:(Command_line.bindings given "--bind")
      spec
  in
  let block (b : Program_harness.block) =
    record
      [
        ("base", string_of_int b.base);
        ("code", quoted b.code.name);
        ("distance", string_of_int b.code.d);
        ("basis", quoted (basis_name b.basis));
      ]
  in
  let maintained = List.map (fun (block, rounds) -> (block, string_of_int rounds)) built.maintained in
  {
    expanded = built.expanded;
    observables = built.observables;
    role_of = built.role_of;
    fields =
      [
        ("blocks", list (List.map block spec.blocks));
        ("span_ns", string_of_int built.span_ns);
        ("maintenance", if spec.maintain then record maintained else "null");
      ];
  }

let check_detectors (given : Command_line.t) (s : Noisy_circuit.summary) =
  if s.detectors <> s.detector_space && not (Command_line.switch given "--allow-incomplete-detectors") then
    failwith
      (String.concat "\n  a deterministic record no declared detector ends on: "
         (Printf.sprintf
            "%d detectors declared, the detector space has dimension %d; a decoder given fewer detectors \
             overstates the logical error rate (--allow-incomplete-detectors to write it anyway)"
            s.detectors s.detector_space
         :: s.uncovered))

(* Stim qubit k: the qubits of the listing that it stood for, in order (the slot of a released qubit is used again). *)
let stim_qubits (expanded : Sys_expand.result) : string =
  let names slot = Option.value ~default:[] (Hashtbl.find_opt expanded.slot_names slot) in
  let qubit (register, index) = Printf.sprintf "%s[%d]" register index in
  list (List.init expanded.slots (fun k -> quoted (String.concat " " (List.map qubit (names k)))))

let summary_fields (expanded : Sys_expand.result) (s : Noisy_circuit.summary) ~(dropped : string list) =
  let numbers items = list (List.map string_of_int items) in
  [
    ("qubits", string_of_int s.qubits);
    ("operations", string_of_int s.operations);
    ("detectors", string_of_int s.detectors);
    ("detector_space", string_of_int s.detector_space);
    ("records", string_of_int s.records);
    ("observables_read", list (List.map numbers s.observable_reads));
    ("duration_ns", string_of_int s.duration_ns);
    ("moments_ns", Json_text.(list number s.moments_ns));
    ("idle_fraction", Printf.sprintf "%.6f" s.idle_fraction);
    ("dropped", list (List.map quoted dropped));
    ("noise_instructions", record (List.map (fun (tag, n) -> (tag, string_of_int n)) s.channels));
    ("stim_qubits", stim_qubits expanded);
  ]

let write path text = Out_channel.with_open_bin path (fun out -> output_string out text)

(* A refusal of the profile with its file: a probability is computed, and can be refused, where it is used. *)
let naming_profile (path : string) work =
  try work ()
  with Noise_profile.Profile_error (line, message) ->
    failwith (Printf.sprintf "%s:%s %s" path (if line = 0 then "" else string_of_int line ^ ":") message)

(* The values of `--drop`, each the tag of one origin of noise. *)
let dropped (given : Command_line.t) : string list =
  let known tag =
    if not (List.mem tag Noisy_circuit.tag_names) then
      refuse_value "--drop" (String.concat ", " Noisy_circuit.tag_names) tag
  in
  let tags = Command_line.values given "--drop" in
  List.iter known tags;
  tags

let run (kind : string) build (given : Command_line.t) =
  let path = Command_line.source given ~suffix:".sysprog" in
  let noise_path = Command_line.required given "--noise" "PROFILE" and dropped = dropped given in
  let text = Artifact_io.read_file path and noise_text = Artifact_io.read_file noise_path in
  let listing = Sys_text_input.parse text in
  let bound, { expanded; fields; _ }, (circuit, summary) =
    naming_profile noise_path (fun () ->
        let bound = Noise_profile.(bind (parse noise_text)) ~machine:listing.machine in
        let ({ expanded; observables; role_of; _ } as built) = build given listing in
        (bound, built, Noisy_circuit.build ~drop:dropped bound expanded ~observables ~role_of))
  in
  check_detectors given summary;
  Option.fold ~none:print_string ~some:write (Command_line.value given "-o") circuit;
  let md5 text = quoted (Digest.to_hex (Digest.string text)) in
  let fields =
    [
      ("listing", quoted path);
      ("listing_md5", md5 text);
      ("profile", quoted bound.profile.name);
      ("profile_md5", md5 noise_text);
      ("experiment", quoted kind);
    ]
    @ fields
    @ summary_fields expanded summary ~dropped
  in
  let line (name, value) = "  " ^ quoted name ^ ": " ^ value in
  Option.fold ~none:prerr_string ~some:write
    (Command_line.value given "--summary")
    ("{\n" ^ String.concat ",\n" (List.map line fields) ^ "\n}\n")
