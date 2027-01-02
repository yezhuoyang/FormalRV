(* One run of `export_hierarchy --hrs` and everything it reads.

   Everything about the paper comes from its written files: the specification names the stage, its inputs and
   services, and how the stage is cut into units (timed macros, reserved tables, specialized inputs); no paper is
   known here. *)

open Walk_costs

type t = {
  mode : string;  (** generate, check or both *)
  root : string;
  spec_path : string;
  spec_text : string;
  spec : Runtime_spec.spec;
  services_file : string;
  services_text : string;
  services : Runtime_spec.services;
  revision : string;
  uncommitted : string list;
  paper : string;
  overrides : (string * int) list;
  point : (string * int) list;
  arrays : string -> int -> int option;
  unknown_tables : string list;
  certificate : string;  (** the certificate's path *)
  walk : Unit_forms.t;  (** the walk's state: empty, or the certificate to check *)
  started : float;  (** the CPU time before the stage was read *)
  program_text : string;
  program_md5 : string;
}

let layer_name run = match run.spec.layer with Runtime_spec.Prog -> "prog" | Qppm -> "qppm" | Qec -> "qec"

(** Whether the specification's `walk` line names [option]. *)
let walks run option = List.mem option run.spec.walk

let wide_parity run = if walks run "wide-parities" then Some 65_536 else None
let seconds run = Sys.time () -. run.started

(** A number of ticks as time. *)
let time run ticks = Q.mul run.services.tick_ns (Q.of_bigint ticks)

let walk_state mode (spec : Runtime_spec.spec) certificate =
  let walk =
    match mode with
    | "generate" | "both" -> Unit_forms.create `Generate
    | "check" ->
        let walk = Unit_forms.create `Check in
        Longest_path.load walk certificate;
        walk
    | mode -> refuse ("unknown --hrs mode " ^ mode)
  in
  walk.marks_key <- List.mem "marks" spec.walk;
  (* FORMALRV_HRS_CHECK_BESIDE=1: `both` checks in a second domain beside the
     generation (Longest_path.run), one walk's time instead of two. *)
  walk.beside <- mode = "both" && Sys.getenv_opt "FORMALRV_HRS_CHECK_BESIDE" = Some "1";
  walk

let program_text root (spec : Runtime_spec.spec) =
  let path = Filename.concat root spec.program in
  match spec.layer with Runtime_spec.Prog -> Progc.load_prog path | Qppm | Qec -> Artifact_io.read_file path

let read ~mode ~root ~spec_path ~certificate =
  let spec_text = Artifact_io.read_file spec_path in
  let spec = Runtime_spec.parse_spec spec_text in
  let services_file = Filename.concat (Filename.dirname spec_path) spec.services_path in
  let services_text = Artifact_io.read_file services_file in
  let services = Runtime_spec.parse_services services_text in
  (* The revision and the uncommitted sources as the run starts, when the
     executable's MD5 is read too: a walk takes hours, and the tree may move
     on before its report is written. *)
  let revision = Report_files.git_head root in
  let uncommitted =
    Report_files.uncommitted_sources root
      [ "compiler"; "FormalRV/Resource/Runtime"; spec_path; services_file ]
  in
  let paper = Stage_inputs.paper_of spec in
  let overrides, (point, arrays, unknown_tables) = Stage_inputs.spec_inputs root spec in
  let walk = walk_state mode spec certificate in
  let started = Sys.time () in
  let program_text = program_text root spec in
  {
    mode;
    root;
    spec_path;
    spec_text;
    spec;
    services_file;
    services_text;
    services;
    revision;
    uncommitted;
    paper;
    overrides;
    point;
    arrays;
    unknown_tables;
    certificate;
    walk;
    started;
    program_text;
    program_md5 = Program_digest.of_stage spec.layer (Filename.concat root spec.program);
  }

(* The plan cache beside the certificate, keyed by everything planning reads.
   FORMALRV_HRS_PLAN_CACHE=0 neither reads nor writes it: writing marshals the
   whole plan, which for 8.4e6 units (textbook Shor's transform) costs
   gigabytes outside the heap. *)
let plan_cache run =
  if Sys.getenv_opt "FORMALRV_HRS_PLAN_CACHE" = Some "0" then None
  else
    let listed show items = String.concat "," (List.map show items) in
    let read =
      [
        Report_files.producing_executable_md5 ();
        layer_name run;
        run.program_md5;
        Report_files.md5 run.services_text;
        Report_files.file_md5 (Filename.concat run.root run.spec.inputs);
        listed (fun (name, value) -> name ^ "=" ^ string_of_int value) run.point;
        listed Fun.id run.unknown_tables;
        listed Fun.id run.spec.walk;
        listed Fun.id run.spec.decompose;
        listed (fun (gadget, depth) -> gadget ^ ":" ^ string_of_int depth) run.spec.split;
      ]
    in
    Some (run.certificate ^ ".plan", Report_files.md5 (String.concat "\n" read))
