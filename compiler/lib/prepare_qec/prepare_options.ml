(* The command line of `prepare_qec`. *)

open Stage_log

type t = {
  source : string; (* the .qppm file *)
  target : string; (* the .qec file *)
  code : string;
  distance : int;
  layout : string option; (* a file, as the next three are *)
  catalogs : string list;
  point : string option;
  bindings : (string * int) list; (* `--specialize`, the last one first *)
  requires : bool;
  entry_contract : bool;
  closed_program : bool;
}

let usage () =
  prerr_endline
    ("Optional passes, off by default (--opt NAME; docs/design/QPPM_TO_QEC_PASSES.md, 8.5):\n"
   ^ Optional_passes.describe ());
  failwith
    "usage: prepare_qec input.qppm --code NAME --distance D [--layout FILE] [--wires-per-block N] \
     [--codes-from FILE.qec|FILE.codes] [--specialize NAME=NAT] [--point FILE] [--opt NAME]... [--r1] \
     [--requires] [--entry-contract] [--closed-program] -o output.qec"

(* Options that are gone (docs/design/QPPM_TO_QEC_PASSES.md, 8.8): the source record register reads every record whose
   latest writer a static lookup cannot name, without a bound on the candidates or an assumed contract. *)
let retired option =
  failwith
    (option
   ^ " is no longer an option: a read whose latest writer is ambiguous or runtime-guarded now reads the \
      source record register, without an option")

let binding (text : string) : string * int =
  match String.split_on_char '=' text with
  | [ name; natural ]
    when name <> "" && natural <> "" && String.for_all (fun c -> c >= '0' && c <= '9') natural -> (
      match int_of_string_opt natural with
      | Some value -> (name, value)
      | None -> failwith (Printf.sprintf "the value of `%s` is above the largest number, %d" name max_int))
  | _ -> failwith "--specialize expects NAME=DECIMAL_NATURAL"

(* `Lowering_context` reads the wires of a block from one variable. *)
let set_wires_per_block (text : string) =
  match int_of_string_opt text with
  | Some n when n >= 1 && !Lowering_context.wires_per_block = None ->
      Lowering_context.wires_per_block := Some n
  | Some _ -> failwith "--wires-per-block is given once, a positive number"
  | None -> failwith "--wires-per-block needs a natural number"

(* The environment variable of a pass still selects it, as a deprecated alias of `--opt`. *)
let say_passes () =
  List.iter
    (fun (o : Optional_passes.t) ->
      say "%s=1 is deprecated: it selects the optional pass %s; use --opt %s" o.alias o.name o.name)
    (Optional_passes.aliases_in_use ());
  match Optional_passes.selected () with
  | [] -> ()
  | passes ->
      say "Optional passes: %s" (String.concat ", " (List.map (fun (o : Optional_passes.t) -> o.name) passes))

let parse (arguments : string list) : t =
  let source, arguments = match arguments with source :: rest -> (source, rest) | [] -> usage () in
  let code = ref None and distance = ref None and target = ref None in
  let layout = ref None and point = ref None and catalogs = ref [] and bindings = ref [] in
  let requires = ref false and entry_contract = ref false and closed_program = ref false in
  let set name cell value =
    if Option.is_some !cell then failwith ("duplicate option " ^ name) else cell := Some value
  in
  let rec options = function
    | [] -> ()
    | "--select-record-writers" :: _ -> retired "--select-record-writers"
    | "--zero-on-skip" :: _ -> retired "--zero-on-skip"
    | "--r1" :: rest ->
        Qec_lowering.force_r1 := true;
        options rest
    | "--requires" :: rest ->
        requires := true;
        options rest
    | "--entry-contract" :: rest ->
        entry_contract := true;
        requires := true;
        options rest
    | "--closed-program" :: rest ->
        closed_program := true;
        options rest
    | name :: value :: rest ->
        (match name with
        | "--code" -> set name code value
        | "--distance" -> set name distance value
        | "-o" -> set name target value
        | "--layout" -> set name layout value
        | "--point" -> set name point value
        | "--codes-from" -> catalogs := !catalogs @ [ value ]
        | "--wires-per-block" -> set_wires_per_block value
        | "--specialize" -> bindings := binding value :: !bindings
        | "--opt" -> (
            match Optional_passes.select value with Ok () -> () | Error message -> failwith message)
        | _ -> usage ());
        options rest
    | [ _ ] -> usage ()
  in
  options arguments;
  say_passes ();
  let required cell = match !cell with Some value -> value | None -> usage () in
  let code = required code and target = required target in
  let distance =
    match int_of_string_opt (required distance) with
    | Some d when d > 0 -> d
    | Some _ -> failwith "code distance must be positive"
    | None -> failwith "--distance needs a natural number"
  in
  if not (Filename.check_suffix source ".qppm" && Filename.check_suffix target ".qec") then
    failwith "input must be .qppm and output must be .qec";
  {
    source;
    target;
    code;
    distance;
    layout = !layout;
    catalogs = !catalogs;
    point = !point;
    bindings = !bindings;
    requires = !requires;
    entry_contract = !entry_contract;
    closed_program = !closed_program;
  }

(* The numbers of the `--point` file: none without one, or a refusal that names the pass which needs it. *)
let point_numbers (o : t) : (string * int) list =
  match o.point with Some path -> Point_file.read_numbers path | None -> []

let needed_point (o : t) (pass : string) : (string * int) list =
  if o.point = None then failwith ("--opt " ^ pass ^ " needs --point FILE");
  point_numbers o
