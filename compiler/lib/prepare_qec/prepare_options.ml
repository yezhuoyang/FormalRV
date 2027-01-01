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

let help () =
  "usage: prepare_qec INPUT.qppm --code NAME --distance D -o OUTPUT.qec [OPTION]...\n\n\
  \  --layout FILE          the code and the block of every wire\n\
  \  --wires-per-block N    the logical qubits of a block that hold wires\n\
  \  --codes-from FILE      more codes, from a .qec or a .codes file; may be given again\n\
  \  --specialize NAME=K    the value of a parameter; may be given again\n\
  \  --point FILE           the value of every parameter, a line NAME=VALUE for each\n\
  \  --opt PASS             an optional pass of the list below; may be given again\n\
  \  --r1                   lower every gadget by the rule table R1\n\
  \  --requires             carry the `requires` lines of the source\n\
  \  --entry-contract       the program as one call that carries its specification; implies --requires\n\
  \  --closed-program       only the gadgets that the program calls\n\n\
   Optional passes, off by default (docs/design/QPPM_TO_QEC_PASSES.md, 8.5):\n" ^ Optional_passes.describe ()
  ^ "\n"

(* Options that are gone (docs/design/QPPM_TO_QEC_PASSES.md, 8.8): the source record register reads every record whose
   latest writer a static lookup cannot name, without a bound on the candidates or an assumed contract. *)
let refuse_retired (words : string list) =
  List.iter
    (fun option ->
      if List.mem option words then
        failwith
          (option
         ^ " is no longer an option: a read whose latest writer is ambiguous or runtime-guarded now reads \
            the source record register, without an option"))
    [ "--select-record-writers"; "--zero-on-skip" ]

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

let select_pass (name : string) =
  match Optional_passes.select name with Ok () -> () | Error message -> failwith message

let parse (words : string list) : t =
  refuse_retired words;
  let given =
    Command_line.parse words
      ~switches:[ "--r1"; "--requires"; "--entry-contract"; "--closed-program" ]
      ~options:
        [
          "--code";
          "--distance";
          "-o";
          "--layout";
          "--point";
          "--codes-from";
          "--wires-per-block";
          "--specialize";
          "--opt";
        ]
  in
  if Command_line.switch given "--r1" then Qec_lowering.force_r1 := true;
  (* `Lowering_context` reads the wires of a block from one variable *)
  Lowering_context.wires_per_block := Command_line.positive given "--wires-per-block";
  List.iter select_pass (Command_line.values given "--opt");
  say_passes ();
  let entry_contract = Command_line.switch given "--entry-contract" in
  {
    source = Command_line.source given ~suffix:".qppm";
    target = Command_line.target given ~suffix:".qec";
    code = Command_line.required given "--code" "NAME";
    distance = Command_line.(demand "--distance" "D" (positive given "--distance"));
    layout = Command_line.value given "--layout";
    catalogs = Command_line.values given "--codes-from";
    point = Command_line.value given "--point";
    bindings = List.rev (Command_line.bindings given "--specialize");
    requires = entry_contract || Command_line.switch given "--requires";
    entry_contract;
    closed_program = Command_line.switch given "--closed-program";
  }

(* The numbers of the `--point` file: none without one, or a refusal that names the pass which needs it. *)
let point_numbers (o : t) : (string * int) list =
  match o.point with Some path -> Point_file.read_numbers path | None -> []

let needed_point (o : t) (pass : string) : (string * int) list =
  if o.point = None then failwith ("--opt " ^ pass ^ " needs --point FILE");
  point_numbers o
