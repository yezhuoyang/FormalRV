(* One run of `qec_sys_staged`: a `.qec` file and a machine to a `.sysprog` listing ([Sysc] compiles; this reads what it
   needs and writes what it returns). *)

open System_options

let refuse fmt = Printf.ksprintf (fun text -> raise (Sysc_ir.Refused text)) fmt
let without_returns text = String.concat "" (String.split_on_char '\r' text)

let canonical (machine : string) : string =
  Machine_text.canonical_machine ~inputs:(Machine_text.machine_inputs machine) (Sysc_machine.of_text machine)

(* R1 prints a `resource { ... }` census line, which is no statement; the reader of .qec refuses it. *)
let read_source (path : string) : string =
  Artifact_io.read_file path |> String.split_on_char '\n'
  |> List.filter (fun line -> not (String.starts_with ~prefix:"resource {" (String.trim line)))
  |> String.concat "\n"

let read_budgets (path : string) : (string * string * int) list =
  let budget line =
    match List.filter (( <> ) "") (String.split_on_char ' ' (String.trim line)) with
    | [] -> None
    | [ name; field; value ] when int_of_string_opt value <> None -> Some (name, field, int_of_string value)
    | _ -> failwith ("--budgets: a line is `<gadget or program> <field> <value>`, not: " ^ String.trim line)
  in
  Artifact_io.read_file path |> without_returns |> String.split_on_char '\n' |> List.filter_map budget

(* The cells of a table that is given entry by entry, `[a, b, ...]`. *)
let cells (value : string) : string list option =
  let n = String.length value in
  if n >= 2 && value.[0] = '[' && value.[n - 1] = ']' then
    Some (List.map String.trim (String.split_on_char ',' (String.sub value 1 (n - 2))))
  else None

(* A table whose cells are all numbers; a bounded table is not one. *)
let number_table (name, value) =
  let numbers = Option.map (List.map int_of_string_opt) (cells value) in
  match numbers with
  | Some numbers when List.for_all Option.is_some numbers ->
      Some (name, Array.of_list (List.map Option.get numbers))
  | _ -> None

(* A synthesised rotation walks its certified word whatever the point declares, so the table `tSynth` must hold the words'
   numbers of |T> states. *)
let check_synthesis_counts (entries : (string * string) list) =
  let count cell =
    match int_of_string_opt cell with
    | Some n -> n
    | None -> refuse "the point's tSynth has the entry `%s`" cell
  in
  match List.assoc_opt "tSynth" entries with
  | None -> ()
  | Some table -> (
      match cells table with
      | None -> refuse "the point's tSynth is not a table `[...]`"
      | Some cells -> (
          match Rotation_synthesis.declared_t_mismatch (Array.of_list (List.map count cells)) with
          | None -> ()
          | Some (depth, declared, word) ->
              refuse
                "the point declares tSynth[%d] = %d, but a rotation of depth %d walks its certified word, \
                 which requests %d |T> states: declare the words' counts (F83)"
                depth declared depth word))

(* `--point FILE`: the obligations that the symbolic checks leave open are decided at this point.  The values that the
   program itself states (`witness n=4`) belong to it. *)
let set_point (witness : (string * int) list) (path : string) =
  let point = Point_file.read path in
  let given = Point_file.numbers point in
  let entries = List.map (fun (e : Point_file.entry) -> (e.name, e.value)) point in
  let is_new (name, n) =
    match List.assoc_opt name given with
    | None -> true
    | Some m when m = n -> false
    | Some m -> refuse "the program states `%s=%d` (its `witness` line) and the point `%s=%d`" name n name m
  in
  Parameter_point.point := Some (given @ List.filter is_new witness);
  Parameter_point.point_texts := entries;
  Parameter_point.point_tables := List.filter_map number_table entries;
  check_synthesis_counts entries

(* The listing prints the machine file itself under `derive-contracts`, so the file must be in canonical form. *)
let check_canonical (options : System_options.t) (machine : string) =
  if derives options && without_returns machine <> canonical machine then
    failwith
      (Printf.sprintf
         "`derive-contracts` prints the machine input itself, which must be in canonical form; the canonical \
          text of %s is:\n\
          %s"
         options.machine (canonical machine))

(* The digests of the inputs: the key of the checkpoints (SYSC_P6_CACHE). *)
let set_checkpoint_key (options : System_options.t) (machine : string) =
  let file path = try Derivation_report.md5 (Artifact_io.read_file path) with _ -> "-" in
  let optional = Option.fold ~none:"-" ~some:file in
  Checkpoints.inputs :=
    String.concat " "
      [
        file options.source;
        Derivation_report.md5 machine;
        optional options.point;
        optional options.budgets;
        maintenance_name options.maintenance;
      ]

let compile_program (options : System_options.t) ~(machine : string) : Compile_output.output =
  let selected pass = List.mem pass options.passes in
  (* a power beyond the native integers stays a power (IonQ's GCD constant 2^256 - K, read bit by bit); the VM evaluates it
     exactly *)
  if selected "seam-layer" || selected "wide-powers" then Gexpr.keep_wide_powers := true;
  let program = Qec_text_input.parse (read_source options.source) in
  let spec_text = Option.fold ~none:"" ~some:Artifact_io.read_file options.system_spec in
  check_canonical options machine;
  Option.iter (set_point program.Qec_ast.witness) options.point;
  set_checkpoint_key options machine;
  Expand_maintenance.explicit_maintenance := options.maintenance = Explicit;
  Sysc.compile ~maintain:(options.maintenance = Background)
    ~keep_ir:(options.dump <> None || options.lean_syscalls <> None)
    ~opts:options.passes
    ~budgets:(Option.fold ~none:[] ~some:read_budgets options.budgets)
    ~machine_inputs:(if derives options then Machine_text.machine_inputs machine else [])
    ~machine:(Sysc_machine.of_text machine) ~spec_text program

let write_dumps (out : Compile_output.output) (directory : string) =
  Artifact_io.write_dumps directory
    (List.map (fun (d : Stage_trace.stage_dump) -> (d.stage, d.text)) out.dumps)

let write_syscalls (options : System_options.t) (out : Compile_output.output) (path : string) =
  let module_doc =
    Printf.sprintf "Translation validation of the system calls of `%s` (generated by qec_sys_staged)."
      (Filename.basename options.source)
  in
  Out_channel.with_open_bin path (fun file -> output_string file (Sysc_lean.export_file ~module_doc out.vsc))

let run (options : System_options.t) =
  (match Compile_profile.heap_budget () with Ok () -> () | Error text -> refuse "%s" text);
  Compile_profile.memprof_live ();
  Canon_emit.enable ();
  let machine = Artifact_io.read_file options.machine in
  let out = compile_program options ~machine in
  Option.iter (write_dumps out) options.dump;
  let listing = Stage_trace.timed "P7 render" (fun () -> Sys_render.render ?layout:out.layout out.file) in
  (* a target that is a folder of a program stage stays one *)
  Artifact_io.write_file options.target listing;
  List.iter print_endline out.report;
  (match (options.report, out.contracts) with
  | Some path, Some contracts -> Derivation_report.(write path (text options ~machine ~listing contracts))
  | _ -> ());
  Option.iter (write_syscalls options out) options.lean_syscalls;
  Printf.printf "Compiled %s -> %s (staged). VM admission and Lean certification are separate checks.\n"
    options.source options.target

(* A refusal is also written to the report, never an unexpected exception. *)
let compile (options : System_options.t) =
  try run options
  with Sysc_ir.Refused text as refusal ->
    let trace = Printexc.get_raw_backtrace () in
    Derivation_report.write_refusal options text;
    Printexc.raise_with_backtrace refusal trace
