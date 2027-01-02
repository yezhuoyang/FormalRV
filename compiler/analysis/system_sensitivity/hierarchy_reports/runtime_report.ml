(* The runtime report of one stage, as JSON. *)

open Report_files
open Runtime_run

let quantity = Gap_attribution.quantity

let theorems =
  List.map
    (fun name -> "FormalRV.Resource.Runtime." ^ name)
    [
      "longestPath_le_makespan";
      "longestPath_attained";
      "asap_le_start";
      "depsOK_append_frontier";
      "depsOK_shift";
      "valid_of_rename";
      "iter_skip";
      "satisfies_runtime";
    ]

let evidence_scope =
  "The longest path of the exact stage at the selected input is computed unit by unit with per-wire \
   frontiers (no barriers) by the OCaml checker of record, which checks every certified start against its \
   dependencies (entry frontier, the unit's own order, and per record the write mark for a read and the \
   access mark for a write of a record no earlier event of the unit wrote; records are named by the layer: \
   the program's, the Pauli frame of a program wire, a record of a walked gadget's call frame fresh at each \
   call, or bits of a QEC outcome band) and compares the source Toffoli census. The longest-path \
   characterization and the certificate, frontier-composition, translation and renaming rules are proved in \
   Lean (FormalRV.Resource.Runtime.LongestPath, Schedule, Compose); the OCaml run is not a Lean kernel proof \
   of this instance."

let bound_meaning =
  "The longest path of the stage's dependency graph at the inputs, every primitive priced by the written \
   services, times the tick, is at most the bound (Lean: FormalRV.Resource.Runtime.longestPath; the \
   earliest-start certificate attains it, longestPath_attained). Finite limits (caps, factories, batches) \
   are System assumptions."

let artifacts run =
  List.map (fingerprint run.root) ([ run.spec.program; run.spec.inputs ] @ run.spec.specialize)
  @ [ artifact run.spec_path run.spec_text; artifact run.services_file run.services_text ]

let inputs run =
  let integers = List.map (fun (name, value) -> (name, `Int value)) in
  [
    ("scalars", `Assoc (integers run.point));
    ("overrides", `Assoc (integers run.overrides));
    ("unavailable_large_scalars_or_bounded_tables", strings run.unknown_tables);
  ]

let services (s : Runtime_spec.services) =
  let service (x : Runtime_spec.service) =
    `Assoc [ ("name", text x.sname); ("duration", quantity x.duration_ns) ]
  in
  let assumption (a : Runtime_spec.assumption) =
    `Assoc [ ("name", text a.aname); ("source", text a.source); ("text", text a.text) ]
  in
  [
    ("label", text s.label);
    ("tick", quantity s.tick_ns);
    ("services", `List (List.map service s.services));
    ( "finite_limits",
      text "none at this layer: concurrency caps, factories and batches are System assumptions" );
    ("assumptions", `List (List.map assumption s.assumptions));
  ]

(* what every report states before its result *)
let heading run ~status =
  [
    ("schema", text "formalrv-hierarchical-runtime-v1");
    ("status", text status);
    ("evidence_class", text "OCAML_CHECKED_CERTIFICATE_LEAN_PROVED_RULES");
    ("evidence_scope", text evidence_scope);
    ("paper", text run.paper);
    ("layer", text (layer_name run));
    ("label", text run.spec.rlabel);
  ]

let subject run =
  [
    ("source_revision", text run.revision);
    ("uncommitted_sources", strings run.uncommitted);
    ("producing_executable_md5", text (producing_executable_md5 ()));
    ("artifacts", `List (artifacts run));
    ("program_md5", text run.program_md5);
    ("options", text "none: the stage is read as installed; no compiler option applies at this layer");
    ("inputs", `Assoc (inputs run));
    ( "written_specification",
      `Assoc
        [
          ("bound", quantity run.spec.bound_ns);
          ("walk", strings run.spec.walk);
          ("meaning", text bound_meaning);
        ] );
    ("services", `Assoc (services run.services));
    ("theorems", strings theorems);
  ]

let title ~mode run = Printf.sprintf "%s %s %s" mode run.paper (layer_name run)
let hours ns = Q.to_float ns /. 3.6e12

(** The report of a stage that could not be walked. *)
let not_established run ~path reason =
  save path
    (`Assoc
       (heading run ~status:"NOT_ESTABLISHED"
       @ [ ("mode", text run.mode) ]
       @ subject run
       @ [ ("failures", strings [ reason ]); ("cpu_seconds", `Float (seconds run)) ]));
  Printf.eprintf "%s: NOT_ESTABLISHED: %s\n%!" (title ~mode:run.mode run) reason

(* What a walk found: [walk] is the state it left, [engine] its statistics. *)
type finding = {
  ticks : int;
  local_ticks : Z.t;  (** the lifetimes of the wires the units open and close *)
  walk : Unit_forms.t;
  coverage : Yojson.Safe.t;
  engine : Yojson.Safe.t;
}

(** The report of a walked stage. [mode]: what the walk did, generate or check. *)
let write run ~path ~mode ~seconds ?(extra = []) finding =
  let bound = run.spec.bound_ns and runtime = time run (Z.of_int finding.ticks) in
  let within = Q.leq runtime bound in
  let generated = mode = "generate" in
  let status =
    if generated then "CANDIDATE_GENERATED_NOT_CHECKED"
    else if within then "ESTABLISHED"
    else "NOT_ESTABLISHED"
  in
  let certificate =
    [
      ("file", text run.certificate);
      ("md5", text (if Sys.file_exists run.certificate then file_md5 run.certificate else ""));
      ("unit_schedules", `Int (Hashtbl.length finding.walk.certificates));
      ("checked", `Int finding.walk.checked);
    ]
  in
  let result =
    [
      ("runtime", quantity runtime);
      ("within_written_bound", `Bool within);
      ("slack", quantity (Q.sub bound runtime));
      ("local_wire_lifetime", quantity (time run finding.local_ticks));
    ]
  in
  let failures = if within || generated then [] else [ "the longest path exceeds the written bound" ] in
  save path
    (`Assoc
       (heading run ~status @ subject run
       @ [
           ("mode", text mode);
           ("certificate", `Assoc certificate);
           ("result", `Assoc result);
           ("failures", strings failures);
           ("cpu_seconds", `Float seconds);
           ( "detail",
             `Assoc
               [
                 ("longest_path_ticks", `Int finding.ticks);
                 ("coverage", finding.coverage);
                 ("engine", finding.engine);
               ] );
         ]
       @ extra));
  Printf.eprintf "%s: %s ns (%.6f h) against %s ns: %s\n%!" (title ~mode run) (Q.to_string runtime)
    (hours runtime) (Q.to_string bound) status
