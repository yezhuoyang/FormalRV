(* A runtime specification: the plan of its stage, the certificate, and what `both` and `pin` store. *)

open Formalrv_compile
open Walk_costs
open Hierarchy_inputs

(* Everything about the paper comes from its written files: the spec names the
   stage, its inputs and services, and how the stage is cut into units (timed
   macros, reserved tables, specialized inputs); no paper is known here. *)
let hrs mode spec_path root report_path cert_path =
  let spec_text = Artifact_io.read_file spec_path in
  let spec = Runtime_spec.parse_spec spec_text in
  let services_file = Filename.concat (Filename.dirname spec_path) spec.services_path in
  let services_text = Artifact_io.read_file services_file in
  let services = Runtime_spec.parse_services services_text in
  (* The revision and the uncommitted sources as the run starts, when the
     executable's MD5 is read too: a walk takes hours, and the tree may move
     on before its report is written. *)
  let revision = git_head root
  and uncommitted =
    uncommitted_sources root [ "compiler"; "FormalRV/Resource/Runtime"; spec_path; services_file ]
  in
  let paper = paper_of spec in
  let extra = spec.specialize in
  let overrides, (point, arrays, unknown_tables) = spec_inputs root spec in
  let lp =
    match mode with
    | "generate" | "both" -> Unit_forms.create `Generate
    | "check" ->
        let lp = Unit_forms.create `Check in
        Longest_path.load lp cert_path;
        lp
    | m -> refuse ("unknown --hrs mode " ^ m)
  in
  lp.marks_key <- List.mem "marks" spec.walk;
  (* FORMALRV_HRS_CHECK_BESIDE=1: `both` checks in a second domain beside the
     generation (Longest_path.run), one walk's time instead of two. *)
  lp.beside <- mode = "both" && Sys.getenv_opt "FORMALRV_HRS_CHECK_BESIDE" = Some "1";
  let started = Sys.time () in
  let program_text, program_md5 =
    match spec.layer with
    | Runtime_spec.Prog ->
        let t = Progc.load_prog (Filename.concat root spec.program) in
        (t, lf_md5 t)
    | _ ->
        let t = Artifact_io.read_file (Filename.concat root spec.program) in
        (t, lf_md5 t)
  in
  let timed = List.map fst spec.timed in
  let source_path () =
    match spec.source with
    | Some s -> s
    | None -> refuse "a prog or qec stage names its source program (`source <path>`) for the Toffoli census"
  in
  (* An independent census of the source's Toffolis by the source interpreter. *)
  let source_toffolis () =
    let profile : Walk_costs.profile =
      {
        name = "Toffoli census";
        prices = List.map (fun t -> (t, Q.zero)) [ "uncovered_source_toffolis"; "relaxed_source_rotations" ];
        ppm_leaf = (fun _ -> []);
        qec_leaf = (fun _ _ _ -> []);
      }
    in
    let r =
      Layer_program.run ~trip_limit:200000000 ~point ~arrays ~unknown_tables ~profile
        ~macro:(fun ~controls:_ _ _ -> None)
        ~node:(fun _ -> None)
        ~leaf:census_leaf
        (as_compiled (Prog.parse_file (Progc.load_prog (Filename.concat root (source_path ())))))
    in
    Option.value ~default:Z.zero (List.assoc_opt "uncovered_source_toffolis" r.totals.work)
  in
  let file_md5 p = Digest.to_hex (Digest.string (Artifact_io.read_file p)) in
  let layer_name = match spec.layer with Runtime_spec.Prog -> "prog" | Qppm -> "qppm" | Qec -> "qec" in
  let theorems =
    `List
      (List.map text
         [
           "FormalRV.Resource.Runtime.longestPath_le_makespan";
           "FormalRV.Resource.Runtime.longestPath_attained";
           "FormalRV.Resource.Runtime.asap_le_start";
           "FormalRV.Resource.Runtime.depsOK_append_frontier";
           "FormalRV.Resource.Runtime.depsOK_shift";
           "FormalRV.Resource.Runtime.valid_of_rename";
           "FormalRV.Resource.Runtime.iter_skip";
           "FormalRV.Resource.Runtime.satisfies_runtime";
         ])
  in
  let common status =
    [
      ("schema", text "formalrv-hierarchical-runtime-v1");
      ("status", text status);
      ("evidence_class", text "OCAML_CHECKED_CERTIFICATE_LEAN_PROVED_RULES");
      ( "evidence_scope",
        text
          "The longest path of the exact stage at the selected input is computed unit by unit with per-wire \
           frontiers (no barriers) by the OCaml checker of record, which checks every certified start \
           against its dependencies (entry frontier, the unit's own order, and per record the write mark for \
           a read and the access mark for a write of a record no earlier event of the unit wrote; records \
           are named by the layer: the program's, the Pauli frame of a program wire, a record of a walked \
           gadget's call frame fresh at each call, or bits of a QEC outcome band) and compares the source \
           Toffoli census. The longest-path characterization and the certificate, frontier-composition, \
           translation and renaming rules are proved in Lean (FormalRV.Resource.Runtime.LongestPath, \
           Schedule, Compose); the OCaml run is not a Lean kernel proof of this instance." );
      ("paper", text paper);
      ("layer", text layer_name);
      ("label", text spec.rlabel);
      ("mode", text mode);
      ("source_revision", text revision);
      ("uncommitted_sources", strings uncommitted);
      ("producing_executable_md5", text (producing_executable_md5 ()));
      ( "artifacts",
        `List
          (List.map (fingerprint root) ([ spec.program; spec.inputs ] @ extra)
          @ [
              `Assoc
                [
                  ("path", text spec_path);
                  ("joined_bytes_md5", text (Digest.to_hex (Digest.string spec_text)));
                ];
              `Assoc
                [
                  ("path", text services_file);
                  ("joined_bytes_md5", text (Digest.to_hex (Digest.string services_text)));
                ];
            ]) );
      ("program_md5", text program_md5);
      ("options", text "none: the stage is read as installed; no compiler option applies at this layer");
      ( "inputs",
        `Assoc
          [
            ("scalars", `Assoc (List.map (fun (k, v) -> (k, `Int v)) point));
            ("overrides", `Assoc (List.map (fun (k, v) -> (k, `Int v)) overrides));
            ("unavailable_large_scalars_or_bounded_tables", strings unknown_tables);
          ] );
      ( "written_specification",
        `Assoc
          [
            ("bound", Gap_attribution.quantity spec.bound_ns);
            ("walk", strings spec.walk);
            ( "meaning",
              text
                "The longest path of the stage's dependency graph at the inputs, every primitive priced by \
                 the written services, times the tick, is at most the bound (Lean: \
                 FormalRV.Resource.Runtime.longestPath; the earliest-start certificate attains it, \
                 longestPath_attained). Finite limits (caps, factories, batches) are System assumptions." );
          ] );
      ( "services",
        `Assoc
          [
            ("label", text services.label);
            ("tick", Gap_attribution.quantity services.tick_ns);
            ( "services",
              `List
                (List.map
                   (fun (x : Runtime_spec.service) ->
                     `Assoc [ ("name", text x.sname); ("duration", Gap_attribution.quantity x.duration_ns) ])
                   services.services) );
            ( "finite_limits",
              text "none at this layer: concurrency caps, factories and batches are System assumptions" );
            ( "assumptions",
              `List
                (List.map
                   (fun (a : Runtime_spec.assumption) ->
                     `Assoc [ ("name", text a.aname); ("source", text a.source); ("text", text a.text) ])
                   services.assumptions) );
          ] );
      ("theorems", theorems);
    ]
  in
  (* The plan cache beside the certificate, keyed by everything planning reads.
     FORMALRV_HRS_PLAN_CACHE=0 neither reads nor writes it: writing marshals the
     whole plan, which for 8.4e6 units (textbook Shor's transform) costs
     gigabytes outside the heap. *)
  let cache =
    if Sys.getenv_opt "FORMALRV_HRS_PLAN_CACHE" = Some "0" then None
    else
      Some
        ( cert_path ^ ".plan",
          Digest.to_hex
            (Digest.string
               (String.concat "\n"
                  [
                    producing_executable_md5 ();
                    layer_name;
                    program_md5;
                    Digest.to_hex (Digest.string services_text);
                    Digest.to_hex (Digest.string (Artifact_io.read_file (Filename.concat root spec.inputs)));
                    String.concat "," (List.map (fun (k, v) -> k ^ "=" ^ string_of_int v) point);
                    String.concat "," unknown_tables;
                    String.concat "," spec.walk;
                    String.concat "," spec.decompose;
                    String.concat "," (List.map (fun (g, d) -> g ^ ":" ^ string_of_int d) spec.split);
                  ])) )
  in
  let compute () =
    match spec.layer with
    | Runtime_spec.Prog ->
        let macros =
          List.map
            (fun (m, service) ->
              match service with
              | Some s -> (m, s)
              | None ->
                  refuse
                    ("the prog stage prices the Toffolis of each timed macro: `timed " ^ m ^ " <service>`"))
            spec.timed
        in
        let wide_parity = if List.mem "wide-parities" spec.walk then Some 65_536 else None in
        let r =
          Layer_runtime.prog ?cache ?wide_parity ~decompose:spec.decompose ~split:spec.split ~lp ~services
            ~macros ~point ~arrays ~unknown_tables
            (as_compiled (Prog.parse_file program_text))
        in
        let scheduled =
          List.fold_left
            (fun a (_, v) -> Z.add a v)
            Z.zero
            (List.filter (fun (k, _) -> List.mem k (List.map snd macros)) r.counts)
        in
        let census = source_toffolis () in
        if not (Z.equal scheduled census) then
          refuse
            (Printf.sprintf "Toffoli coverage: scheduled %s, source census %s" (Z.to_string scheduled)
               (Z.to_string census));
        ( r,
          `Assoc
            [
              ("toffolis_scheduled", `String (Z.to_string scheduled));
              ("toffolis_in_source_census", `String (Z.to_string census));
              ( "toffolis_by_service",
                `Assoc
                  (List.filter_map
                     (fun (k, v) ->
                       if List.mem k (List.map snd macros) then Some (k, `String (Z.to_string v)) else None)
                     r.counts) );
            ] )
    | Runtime_spec.Qppm ->
        let wide_parity = if List.mem "wide-parities" spec.walk then Some 65_536 else None in
        let free_table_indices = List.mem "free-table-indices" spec.walk in
        let r =
          Layer_runtime.qppm ?cache ?wide_parity ~free_table_indices
            ?one_record:(Runtime_spec.one_record spec) ~decompose:spec.decompose ~split:spec.split ~lp
            ~services ~timed ~point ~arrays ~unknown_tables (Qppm_parse.parse_file program_text)
        in
        (r, `Assoc (List.map (fun (k, v) -> (k, `String (Z.to_string v))) r.counts))
    | Runtime_spec.Qec ->
        if spec.split <> [] then invalid_arg "export_hierarchy: split applies to the prog and qppm layers";
        let wide_parity = if List.mem "wide-parities" spec.walk then Some 65_536 else None in
        let free_table_indices = List.mem "free-table-indices" spec.walk in
        let file = Qec_text_input.parse program_text in
        let census = source_toffolis () in
        (* Coverage, before the walk: one CCZ-type request per source Toffoli, or,
           for a stage whose Toffolis take four |T> states each (Jones), no CCZ-type
           request and four |T> requests per source Toffoli besides a synthesized
           rotation's. *)
        let _, (_, ccz, _) = Shot_count.qec_counts ~free_table_indices ~point ~arrays ~unknown_tables file in
        let four_t =
          if Z.equal ccz census then None
          else
            let magic_t, rotation_t =
              Shot_count.qec_t_split ~free_table_indices ~point ~arrays ~unknown_tables file
            in
            if Z.sign ccz = 0 && Z.equal magic_t (Z.mul (Z.of_int 4) census) then Some (magic_t, rotation_t)
            else
              refuse
                (Printf.sprintf
                   "Toffoli coverage: %s CCZ-type requests and %s |T> requests besides rotations', source \
                    Toffoli census %s"
                   (Z.to_string ccz) (Z.to_string magic_t) (Z.to_string census))
        in
        let wide_inputs = List.mem "wide-inputs" spec.walk in
        let r =
          Layer_runtime.qec ?cache ?wide_parity ~wide_inputs ~decompose:spec.decompose
            ~loop_runs:(List.mem "loop-runs" spec.walk) ~shared_calls:(List.mem "shared-calls" spec.walk) ~lp
            ~services ~timed ~point ~arrays ~unknown_tables file
        in
        let requests = Option.value ~default:Z.zero (List.assoc_opt "magic_requests_ccz" r.counts) in
        let expected = match four_t with None -> census | Some _ -> Z.zero in
        if not (Z.equal requests expected) then
          refuse
            (Printf.sprintf "CCZ request coverage: scheduled %s, expected %s (source Toffoli census %s)"
               (Z.to_string requests) (Z.to_string expected) (Z.to_string census));
        ( r,
          `Assoc
            (("toffolis_in_source_census", `String (Z.to_string census))
             ::
             (match four_t with
             | None -> []
             | Some (magic_t, rotation_t) ->
                 [
                   ( "four_t_toffolis",
                     `Assoc
                       [
                         ("magic_t_requests", `String (Z.to_string magic_t));
                         ("rotation_t_requests", `String (Z.to_string rotation_t));
                       ] );
                 ])
            @ List.map (fun (k, v) -> (k, `String (Z.to_string v))) r.counts) )
  in
  let r, coverage =
    try compute ()
    with Walk_costs.Refused m | Invalid_argument m | Failure m ->
      save report_path
        (`Assoc
           (common "NOT_ESTABLISHED"
           @ [ ("failures", `List [ text m ]); ("cpu_seconds", `Float (Sys.time () -. started)) ]));
      Printf.eprintf "%s %s %s: NOT_ESTABLISHED: %s\n%!" mode paper layer_name m;
      exit 2
  in
  (* One report: [mode] is generate or check; [lp] the walk's state. *)
  let report ?(extra = []) ~mode ~path ~ticks ~local_ticks ~(lp : Unit_forms.t) ~engine ~seconds () =
    let runtime_ns = Q.mul services.tick_ns (Q.of_int ticks) in
    let detail = `Assoc [ ("longest_path_ticks", `Int ticks); ("coverage", coverage); ("engine", engine) ] in
    let within = Q.leq runtime_ns spec.bound_ns in
    let status =
      match (mode, within) with
      | "generate", _ -> "CANDIDATE_GENERATED_NOT_CHECKED"
      | _, true -> "ESTABLISHED"
      | _, false -> "NOT_ESTABLISHED"
    in
    save path
      (`Assoc
         (List.remove_assoc "mode" (common status)
         @ [
             ("mode", text mode);
             ( "certificate",
               `Assoc
                 [
                   ("file", text cert_path);
                   ("md5", text (if Sys.file_exists cert_path then file_md5 cert_path else ""));
                   ("unit_schedules", `Int (Hashtbl.length lp.certificates));
                   ("checked", `Int lp.checked);
                 ] );
             ( "result",
               `Assoc
                 [
                   ("runtime", Gap_attribution.quantity runtime_ns);
                   ("within_written_bound", `Bool within);
                   ("slack", Gap_attribution.quantity (Q.sub spec.bound_ns runtime_ns));
                   ( "local_wire_lifetime",
                     Gap_attribution.quantity (Q.mul services.tick_ns (Q.of_bigint local_ticks)) );
                 ] );
             ( "failures",
               `List
                 (if within || mode = "generate" then []
                  else [ text "the longest path exceeds the written bound" ]) );
             ("cpu_seconds", `Float seconds);
             ("detail", detail);
           ]
         @ extra));
    Printf.eprintf "%s %s %s: %s ns (%.6f h) against %s ns: %s\n%!" mode paper layer_name
      (Q.to_string runtime_ns)
      (Q.to_float runtime_ns /. 3.6e12)
      (Q.to_string spec.bound_ns) status
  in
  let seconds = Sys.time () -. started in
  match mode with
  | "both" ->
      (* Plan once: generate, store the certificate, then check the stored
         certificate over the same plan with a fresh checker; or, beside the
         generation, compare every certificate the check took with the
         stored one. *)
      Longest_path.save lp cert_path;
      let generated_runtime = Q.mul services.tick_ns (Q.of_int r.ticks) in
      Printf.eprintf "generate %s %s: %s ns (%.6f h)\n%!" paper layer_name (Q.to_string generated_runtime)
        (Q.to_float generated_runtime /. 3.6e12);
      let t0 = Sys.time () in
      let checker, (ticks, counts), walk =
        match lp.beside_check with
        | Some (checker, outcome) ->
            let checked = match outcome with Ok c -> c | Error e -> raise e in
            let stored = Runtime_store.load cert_path in
            Hashtbl.iter
              (fun k v ->
                if Hashtbl.find_opt stored k <> Some v then
                  refuse "the check beside the generation took a certificate other than the stored one")
              checker.certificates;
            Longest_path.load checker cert_path;
            (checker, checked, [ ("check_beside_generation", `Bool true) ])
        | None ->
            let checker = Frame_checks.checker_of lp in
            Longest_path.load checker cert_path;
            let checked = Longest_path.run checker r.plan in
            (checker, checked, [ ("walk_cpu_seconds", `Float (Sys.time () -. t0)) ])
      in
      if ticks <> r.ticks then
        refuse (Printf.sprintf "the checked certificate takes %d ticks, the generated %d" ticks r.ticks);
      let _, local_ticks = Unit_forms.split_local counts in
      if not (Z.equal local_ticks r.local_ticks) then
        refuse "the checked certificate gives other local-wire lifetimes";
      report ~mode:"check" ~path:report_path ~ticks ~local_ticks ~lp:checker
        ~engine:(Layer_runtime.summary checker walk)
        ~seconds:(Sys.time () -. started)
        ~extra:
          [
            ( "generation",
              `Assoc
                [
                  ("cpu_seconds", `Float seconds);
                  ("certificate_md5", text (file_md5 cert_path));
                  ("runtime", Gap_attribution.quantity generated_runtime);
                  ("engine", r.json);
                ] );
          ]
        ()
  | _ ->
      if mode = "generate" then Longest_path.save lp cert_path;
      report ~mode ~path:report_path ~ticks:r.ticks ~local_ticks:r.local_ticks ~lp ~engine:r.json ~seconds ()

(* A check report against a bound written after the check: the walk is not
   repeated. The program, inputs, services and certificate must be the ones
   the check read; the bound is compared with the checked runtime. *)
let hrs_settle spec_path root report_path cert_path =
  let open Yojson.Safe.Util in
  let checked = Yojson.Safe.from_string (Artifact_io.read_file report_path) in
  if checked |> member "mode" |> to_string <> "check" then refuse "settle needs a check report";
  let spec_text = Artifact_io.read_file spec_path in
  let spec = Runtime_spec.parse_spec spec_text in
  let file_md5 p = Digest.to_hex (Digest.string (Artifact_io.read_file p)) in
  List.iter
    (fun a ->
      let path = a |> member "path" |> to_string in
      if path <> spec_path then begin
        let recorded = a |> member "joined_bytes_md5" |> to_string in
        let now = Digest.to_hex (Digest.string (Artifact_io.read_file (Filename.concat root path))) in
        if recorded <> now then refuse ("settle: " ^ path ^ " changed since the check")
      end)
    (checked |> member "artifacts" |> to_list);
  let cert = checked |> member "certificate" |> member "md5" |> to_string in
  if file_md5 cert_path <> cert then refuse "settle: the certificate changed since the check";
  let runtime =
    Q.of_string (checked |> member "result" |> member "runtime" |> member "exact_ns" |> to_string)
  in
  let within = Q.leq runtime spec.bound_ns in
  let replace k v fields = (k, v) :: List.remove_assoc k fields in
  let fields =
    to_assoc checked
    |> replace "status" (`String (if within then "ESTABLISHED" else "NOT_ESTABLISHED"))
    |> replace "result"
         (`Assoc
            ([
               ("runtime", Gap_attribution.quantity runtime);
               ("within_written_bound", `Bool within);
               ("slack", Gap_attribution.quantity (Q.sub spec.bound_ns runtime));
             ]
            @
            match checked |> member "result" |> member "local_wire_lifetime" with
            | `Null -> []
            | l -> [ ("local_wire_lifetime", l) ]))
    |> replace "written_specification"
         (`Assoc
            (replace "bound"
               (Gap_attribution.quantity spec.bound_ns)
               (to_assoc (checked |> member "written_specification"))))
    |> replace "failures"
         (`List (if within then [] else [ `String "the longest path exceeds the written bound" ]))
    |> replace "settled"
         (`Assoc
            [
              ("check_report_md5", `String (Digest.to_hex (Digest.string (Artifact_io.read_file report_path))));
              ("spec_md5", `String (Digest.to_hex (Digest.string spec_text)));
              ("source_revision", `String (git_head root));
              ( "meaning",
                `String
                  "the written bound was compared with the checked runtime after the check; the program, \
                   inputs, services and certificate are the ones the check read" );
            ])
  in
  save report_path (`Assoc (List.rev fields));
  Printf.eprintf "settle %s: %s ns against %s ns: %s\n%!" spec.rlabel (Q.to_string runtime)
    (Q.to_string spec.bound_ns)
    (if within then "ESTABLISHED" else "NOT_ESTABLISHED")

(* Write a check report's runtime as the stage's bound, then settle the report
   against it: the tightest bound the check supports. *)
let hrs_pin spec_path root report_path cert_path =
  let open Yojson.Safe.Util in
  let checked = Yojson.Safe.from_string (Artifact_io.read_file report_path) in
  if checked |> member "mode" |> to_string <> "check" then refuse "pin needs a check report";
  let runtime = checked |> member "result" |> member "runtime" |> member "exact_ns" |> to_string in
  if not (String.for_all (fun c -> c >= '0' && c <= '9') runtime) then
    refuse ("pin: a runtime that is not whole ns: " ^ runtime);
  let lines =
    String.split_on_char '\n' (String.concat "" (String.split_on_char '\r' (Artifact_io.read_file spec_path)))
  in
  let bound =
    List.filter
      (fun l -> match String.split_on_char ' ' (String.trim l) with "bound" :: _ -> true | _ -> false)
      lines
  in
  if List.length bound <> 1 then refuse "pin: the spec needs exactly one bound line";
  let text =
    String.concat "\n" (List.map (fun l -> if List.memq l bound then "bound " ^ runtime ^ " ns" else l) lines)
  in
  let ch = open_out_bin spec_path in
  output_string ch text;
  close_out ch;
  hrs_settle spec_path root report_path cert_path
