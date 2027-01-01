open Formalrv_compile
open Layer_walk

let text s = `String s
let strings xs = `List (List.map text xs)

(* Capture at process start, before a concurrent rebuild can replace the path
   while a long-running stage is still using this executable image. *)
let executable_digest = Digest.to_hex (Digest.file Sys.executable_name)
let producing_executable_md5 () = executable_digest

(* This is an analysis projection of the established execution-input syntax:
   native exact cells are retained, large scalars and universally bounded
   tables remain unavailable. They are never replaced by small witnesses. *)
(* An inputs file: its scalars ([overrides] replacing its own values), its
   tables and the names it leaves unavailable. *)
let inputs ?(overrides = []) path =
  let point = ref [] and tables = Hashtbl.create 16 and omitted = ref [] and names = Hashtbl.create 64 in
  let small s =
    let z = Z.of_string (String.trim s) in
    if Z.sign z < 0 then failwith "negative execution input";
    if Z.fits_int z then Some (Z.to_int z) else None
  in
  List.iter
    (fun line ->
      let line = String.trim (List.hd (String.split_on_char '#' line)) in
      if line <> "" then begin
        let k =
          match String.index_opt line '=' with Some k -> k | None -> failwith "invalid execution input"
        in
        let name = String.trim (String.sub line 0 k) in
        let value = String.trim (String.sub line (k + 1) (String.length line - k - 1)) in
        if Hashtbl.mem names name then failwith ("duplicate input: " ^ name);
        Hashtbl.add names name ();
        if String.starts_with ~prefix:"bound[" value then omitted := name :: !omitted
        else if String.starts_with ~prefix:"[" value then begin
          if not (String.ends_with ~suffix:"]" value) then failwith "unclosed input array";
          let cells = String.sub value 1 (String.length value - 2) in
          let cells = if String.trim cells = "" then [] else String.split_on_char ',' cells in
          Hashtbl.add tables name (Array.of_list (List.map small cells))
        end
        else
          match small value with
          | Some n -> point := (name, n) :: !point
          | None -> omitted := name :: !omitted
      end)
    (String.split_on_char '\n' (Artifact_io.read_file path));
  let arrays name i =
    match Hashtbl.find_opt tables name with Some a when i >= 0 && i < Array.length a -> a.(i) | _ -> None
  in
  (overrides @ List.filter (fun (k, _) -> not (List.mem_assoc k overrides)) !point, arrays, List.rev !omitted)

(* The md5 of a text with carriage returns removed: the program a report was
   made for, and a report a later step reads. A checkout's line endings change
   neither, so the md5 is the same from every clone. *)
let lf_md5 t = Digest.to_hex (Digest.string (String.concat "" (String.split_on_char '\r' t)))

let fingerprint root path =
  let content = Artifact_io.read_file (Filename.concat root path) in
  `Assoc [ ("path", text path); ("joined_bytes_md5", text (Digest.to_hex (Digest.string content))) ]

let save path data =
  let channel = open_out_bin path in
  Fun.protect
    ~finally:(fun () -> close_out_noerr channel)
    (fun () ->
      Yojson.Safe.pretty_to_channel channel data;
      output_char channel '\n')

(* The inputs a file of `--specialize name=value` options fixes. *)
let specialize_options path =
  let tokens =
    Artifact_io.read_file path |> String.split_on_char ' ' |> List.map String.trim |> List.filter (( <> ) "")
  in
  let rec loop = function
    | [] -> []
    | "--specialize" :: binding :: tail -> (
        match String.split_on_char '=' binding with
        | [ name; value ] -> (name, int_of_string value) :: loop tail
        | _ -> failwith "invalid source specialization")
    | _ -> failwith "unexpected specialization option"
  in
  loop tokens

(* A stage's inputs: its inputs file with its specialized values. A reserved
   table's entries take both alternatives of everything they decide, so a
   runtime bound holds for every value of the table; counting states reads the
   table itself ([~reserve:false]). *)
let spec_inputs ?(reserve = true) root (spec : Runtime_spec.spec) =
  let overrides = List.concat_map (fun f -> specialize_options (Filename.concat root f)) spec.specialize in
  let point, arrays, unknown_tables = inputs ~overrides (Filename.concat root spec.inputs) in
  let reserved =
    if reserve then List.filter (fun t -> not (List.mem t unknown_tables)) spec.reserve else []
  in
  (overrides, (point, arrays, unknown_tables @ reserved))

(* Hierarchical runtime: a written runtime specification of one program stage
   (Resource/Runtime/<stage>.runtime), checked against its services by a
   start-time certificate of the whole stage. `--hrs generate` proposes the
   certificate and writes it; `--hrs check` reads it, re-extracts every unit
   from the stage and checks every schedule, and judges the written bound.
   The rules checked are those of the Lean module FormalRV.Resource.Runtime. *)

(* The paths under [paths] that differ from the revision a report names: the
   build compiles the working tree, so these are part of what produced it. *)
let uncommitted_sources root paths =
  let out = Filename.temp_file "formalrv-uncommitted" ".txt" in
  let code =
    Sys.command
      (Printf.sprintf "git -C %s diff --name-only HEAD -- %s > %s 2> %s" (Filename.quote root)
         (String.concat " " (List.map Filename.quote paths))
         (Filename.quote out) Filename.null)
  in
  let names =
    if code <> 0 then [ "unknown: git diff failed" ]
    else
      List.filter
        (fun l -> l <> "")
        (List.map String.trim (String.split_on_char '\n' (Artifact_io.read_file out)))
  in
  (try Sys.remove out with _ -> ());
  names

(* The commit the root is at, by git itself: a worktree's .git is a file and a
   branch's ref may be packed, neither of which a read of .git/HEAD follows. *)
let git_head root =
  let out = Filename.temp_file "formalrv-head" ".txt" in
  let code =
    Sys.command
      (Printf.sprintf "git -C %s rev-parse HEAD > %s 2> %s" (Filename.quote root) (Filename.quote out)
         Filename.null)
  in
  let head = if code <> 0 then "unknown" else String.trim (Artifact_io.read_file out) in
  (try Sys.remove out with _ -> ());
  head

(* A source with control blocks (textbook Shor wraps its modular
   exponentiation in `ctrl j:`) is planned as the compiler elaborates it
   ([Progc.elaborate]: control elimination, whose soundness Lean proves for that
   source in Audit/Textbook/Semantic/Compilation/ControlElimination, then
   reversal); a source without one is planned as written, as before. *)
let as_compiled (f : Prog.prog_file) =
  let ctl =
    List.exists (fun (g : Prog.gadget_decl) -> Ctrl_elim.has_ctrl g.dbody) f.fgadgets
    || List.exists (fun (p : Prog.prog_decl) -> Ctrl_elim.has_ctrl p.pbody) f.fprograms
  in
  if ctl then Progc.elaborate ~reserved_slots:true f else f

(* A stage's paper: its spec's `paper`, else the Audit folder of its program. *)
let paper_of (spec : Runtime_spec.spec) =
  match spec.paper with
  | Some p -> p
  | None ->
      let rec after = function
        | "Audit" :: p :: _ -> p
        | _ :: rest -> after rest
        | [] -> refuse ("no paper for program " ^ spec.program)
      in
      after (String.split_on_char '/' spec.program)

(* The source Toffoli census: a Toffoli, a controlled CNOT or a doubly
   controlled X counts once; a rotation is relaxed (synthesized below the
   program layer). A controlled H has no Toffoli count, so it is refused. *)
let census_leaf ~controls (p : Prog.circ) : Layer_walk.charge list =
  let one tag = { Layer_walk.tag; count = Gexpr.Lit 1 } in
  match p with
  | Prog.CCCX _ -> [ one "uncovered_source_toffolis" ]
  | Prog.CCXg _ when controls > 0 -> [ one "uncovered_source_toffolis" ]
  | Prog.CX_ _ when controls > 1 -> [ one "uncovered_source_toffolis" ]
  | Prog.CH _ when controls > 0 -> refuse "a controlled H has no Toffoli count"
  | Prog.CRz _ -> [ one "relaxed_source_rotations" ]
  | _ -> []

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
    let profile : Layer_walk.profile =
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
    with Layer_walk.Refused m | Invalid_argument m | Failure m ->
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

(* Expected attempts, and the expected time, at every row of a paper's runtime
   table.

   The shot count is proved at the .qppm layer. The .qppm prints its shots
   line, E[N] <= 1/(exp(-Λ)·b), with Λ over its own locations at the paper's
   published rates (Shot_count): its printed counts N_L and N_T, and its idle
   locations N_I = V, one logical carrier for one round. The layers below are
   assumed to realise these rates; they supply only the time of an attempt. A
   .qppm has no time, so each row supplies V from its own runtime: every logical
   qubit of the program (the blocks the QEC program assigns them to, each at its
   code's rate) for the row's runtime, in rounds of the paper's code cycle (the
   QEC services' syndrome_round). On the PPM row, the .qppm's own schedule, the
   fresh PPM qubits are charged too, for their lifetimes in its certificate;
   below it their realisation changes and they are not charged. A row's
   expected time is its attempts times its runtime. A layer whose report is
   missing or not established gives that row as not established, with the
   report's blocker, as the System row does; the rows above it still stand.

   A paper is named by its runtime stem FormalRV/Audit/<Paper>/Resource/Runtime/<stem>:
   its stage specifications, its installed reports
   (Resource/Reports/HierarchicalRuntime/<stem>.<layer>.json) and its published
   rates (Shot_count, by the specification's paper) are all that is read. *)

let report_path_of stem layer =
  Filename.concat
    (Filename.concat (Filename.dirname (Filename.dirname stem)) "Reports/HierarchicalRuntime")
    (Filename.basename stem ^ "." ^ layer ^ ".json")

(* A stage's specification, its installed report and its program text. The
   report is [Ok] when it is established for this very program, [Error] with
   its blocker when it is missing or not established (that row of the table is
   then not established); a report made for another program is refused. *)
let installed_stage root stem layer =
  let open Yojson.Safe.Util in
  let name = Filename.basename stem ^ "." ^ layer in
  let spec_path = Filename.concat root (stem ^ "." ^ layer ^ ".runtime") in
  let spec = Runtime_spec.parse_spec (Artifact_io.read_file spec_path) in
  let path = Filename.concat root (report_path_of stem layer) in
  let text =
    match spec.layer with
    | Runtime_spec.Prog -> Progc.load_prog (Filename.concat root spec.program)
    | _ -> Artifact_io.read_file (Filename.concat root spec.program)
  in
  (* The report, or why the row has none: a stage whose runtime is not
     established blocks only its own row. *)
  let report =
    if not (Sys.file_exists path) then Error "no installed report"
    else
      let report = Yojson.Safe.from_file path in
      if report |> member "status" |> to_string <> "ESTABLISHED" then
        Error (match report |> member "blocker" with `String b -> b | _ -> "the report is not established")
      else begin
        if report |> member "program_md5" |> to_string <> lf_md5 text then
          refuse (name ^ ": the report was made for another program");
        Ok report
      end
  in
  (spec_path, spec, report, text)

(* An exact quantity of a report's result, if it has one. *)
let result_ns report key =
  let open Yojson.Safe.Util in
  match report |> member "result" |> member key with
  | `Null -> None
  | q -> Some (q |> member "exact_ns" |> to_string |> Q.of_string)

let receipt root path =
  `Assoc [ ("path", text path); ("md5", text (lf_md5 (Artifact_io.read_file (Filename.concat root path)))) ]

(* [system_runtime], when given, is a System runtime from elsewhere than the
   installed strict report, with its source: the System row is computed from it
   by the same rule as every row, and names the source. *)
let expected_attempts ?system_runtime root stem =
  let open Yojson.Safe.Util in
  let _, _, prog_report, _ = installed_stage root stem "prog"
  and _, qppm_spec, qppm_report, qppm_text = installed_stage root stem "qppm"
  and qec_spec_path, qec_spec, qec_report, qec_text = installed_stage root stem "qec" in
  if qppm_spec.inputs <> qec_spec.inputs || qppm_spec.specialize <> qec_spec.specialize then
    refuse (stem ^ ": the PPM and QEC stages read different inputs");
  let paper = paper_of qec_spec in
  let r = Shot_count.of_paper paper in
  let _, (point, arrays, unknown_tables) = spec_inputs ~reserve:false root qppm_spec in
  let services =
    Runtime_spec.parse_services
      (Artifact_io.read_file (Filename.concat (Filename.dirname qec_spec_path) qec_spec.services_path))
  in
  let round_ns =
    match List.find_opt (fun (s : Runtime_spec.service) -> s.sname = "syndrome_round") services.services with
    | Some s -> s.duration_ns
    | None -> refuse (stem ^ ": the QEC services have no syndrome_round")
  in
  let runtime report =
    match result_ns report "runtime" with
    | Some q -> q
    | None -> refuse (stem ^ ": a report without a runtime")
  in
  let ppm_life report =
    match result_ns report "local_wire_lifetime" with
    | Some q -> q
    | None -> refuse (stem ^ ".qppm: the report records no local-wire lifetime; check the stage again")
  in
  let qec = Qec_text_input.parse qec_text in
  let printed, (m, ccz, t, plain_t, requests) =
    Shot_count.printed_counts
      ~free_table_indices:(List.mem "free-table-indices" qppm_spec.walk)
      ~point ~arrays ~unknown_tables (Qppm_parse.parse_file qppm_text)
  in
  let census =
    match prog_report with
    | Error blocker -> refuse (stem ^ ".prog: the Toffoli census needs the program report: " ^ blocker)
    | Ok report -> (
        match report |> member "detail" |> member "coverage" |> member "toffolis_in_source_census" with
        | `String c -> Z.of_string c
        | _ -> refuse (stem ^ ".prog: the report records no source Toffoli census"))
  in
  (try Shot_count.toffoli_states r ~census ~ccz ~plain_t with Invalid_argument e -> refuse (stem ^ ": " ^ e));
  let r = Shot_count.at_point r ~requests in
  (* A row that rests on the source success is established when that success
     is proved, and conditional on the paper's own value when it is not. *)
  let ours fields =
    match r.assumed_source with
    | None -> ("status", text "ESTABLISHED") :: fields
    | Some why -> ("status", text "CONDITIONAL") :: ("conditional_on", text why) :: fields
  in
  let register = Shot_count.register ~point qec and ancilla_code = Shot_count.ancilla_code qec in
  (* Λ at a row: the .qppm's counts, and the program's qubits for the row's runtime. *)
  let timed_row ~fresh runtime_ns =
    match
      Shot_count.json r ~attempt_ns:runtime_ns
        (Shot_count.of_schedule r ~register
           ~round:(fun _ -> round_ns)
           ~attempt_ns:runtime_ns ~ancilla_ns:fresh ~ancilla_code ~measurements:m ~ccz ~t)
    with
    | `Assoc xs -> `Assoc (ours (("runtime", Gap_attribution.quantity runtime_ns) :: xs))
    | j -> j
  in
  let row ?(fresh = fun _ -> Q.zero) report =
    match report with
    | Error why -> `Assoc [ ("status", text "NOT_ESTABLISHED"); ("blocker", text why) ]
    | Ok report -> timed_row ~fresh:(fresh report) (runtime report)
  in
  let system_path = report_path_of stem "system" in
  let system =
    match system_runtime with
    | Some (ns, source) -> (
        match timed_row ~fresh:Q.zero ns with
        | `Assoc xs -> `Assoc (xs @ [ ("runtime_source", text source) ])
        | j -> j)
    | None -> (
        if not (Sys.file_exists (Filename.concat root system_path)) then
          `Assoc [ ("status", text "NOT_ESTABLISHED"); ("blocker", text "no System report") ]
        else
          let report = Yojson.Safe.from_file (Filename.concat root system_path) in
          if report |> member "status" |> to_string <> "ESTABLISHED" then
            `Assoc
              [
                ("status", text "NOT_ESTABLISHED");
                ("report", text system_path);
                ( "blocker",
                  match report |> member "blocker" with `String b -> text b | _ -> text "not established" );
              ]
          else
            match
              timed_row ~fresh:Q.zero
                (Q.of_string (report |> member "result" |> member "runtime_ns" |> to_string))
            with
            | `Assoc xs -> `Assoc (xs @ [ ("report", text system_path) ])
            | j -> j)
  in
  (* The success hierarchy, one change per row: the paper's estimate; its own
     locations, rates and factors in this bound's form; the proved source success
     in place of its factors; less the synthesis error; the .qppm's logical
     measurements and states in place of its counted locations; then idle
     locations over each row's runtime (the rows above). *)
  let model =
    let path = Filename.concat root (stem ^ ".success") in
    if Sys.file_exists path then Some (Runtime_spec.parse_success (Artifact_io.read_file path)) else None
  in
  let budget (l : Runtime_spec.located) = Q.mul l.count (Q.div l.rate (Q.sub Q.one l.rate)) in
  let authors_idle, authors_other, authors_factor, authors_attempt =
    match model with
    | None -> (Q.zero, Q.zero, None, None)
    | Some md ->
        ( (match md.idle with Some l -> budget l | None -> Q.zero),
          List.fold_left (fun a l -> Q.add a (budget l)) Q.zero md.locations,
          (if md.idle = None && md.locations = [] && md.factors = [] then None
           else Some (List.fold_left (fun a (f : Runtime_spec.cited) -> Q.mul a f.value) Q.one md.factors)),
          Option.map (fun (c : Runtime_spec.cited) -> c.value) md.attempt_ns )
  in
  let counted_exposure : Shot_count.exposure =
    { block_rounds = []; measurements = m; ccz_states = ccz; t_states = t }
  in
  let counted = Shot_count.budget r counted_exposure in
  (* Each row's Λ by source, so every gap can be traced to the locations that open it. *)
  let term label value = `Assoc [ ("kind", text label); ("lambda", `Float (Q.to_float value)) ] in
  let idle_terms = if Q.sign authors_idle > 0 then [ term "paper's idle exposure" authors_idle ] else [] in
  let authors_terms =
    idle_terms @ if Q.sign authors_other > 0 then [ term "paper's other locations" authors_other ] else []
  in
  let counted_terms =
    List.map
      (fun (label, n, rate) ->
        term (".qppm " ^ label) (Q.mul (Q.of_bigint n) (Q.div rate (Q.sub Q.one rate))))
      (Shot_count.terms r counted_exposure)
  in
  let with_terms terms fields = ("lambda_terms", `List terms) :: fields in
  let step id change fields = `Assoc (("row", text id) :: ("change", text change) :: fields) in
  let stated fields = ("status", text "ESTABLISHED") :: fields in
  let not_stated = [ ("status", text "NOT_STATED") ] in
  let hierarchy =
    [
      step "paper" "the paper's estimate"
        (match model with
        | Some { reported = Some p; _ } ->
            stated (Shot_count.attempts_fields ?attempt_ns:authors_attempt ~lambda:Q.zero ~bound:p.value ())
        | _ -> not_stated);
      step "paper_formula" "the paper's own formula, recomputed from its stated inputs"
        (match model with
        | Some ({ reported = Some p; _ } as md) ->
            let raw, printed = Runtime_spec.paper_success md in
            if not (Q.equal printed p.value) then
              refuse
                (Printf.sprintf
                   "%s: the paper's formula gives %s (%.9g before its rounding), not its reported %s" stem
                   (Q.to_string printed) raw (Q.to_string p.value));
            ("reproduced_exactly", `Bool true)
            :: ("before_the_paper_rounding", `Float raw)
            :: stated
                 (Shot_count.attempts_fields ?attempt_ns:authors_attempt ~lambda:Q.zero ~bound:printed ())
        | _ -> not_stated);
      step "authors" "the paper's locations, rates and factors, in this bound's form"
        (match authors_factor with
        | Some f ->
            with_terms authors_terms
              (stated
                 (Shot_count.attempts_fields ?attempt_ns:authors_attempt
                    ~lambda:(Q.add authors_idle authors_other) ~bound:f ()))
        | None -> not_stated);
      step "source"
        (match r.assumed_source with
        | None -> "the proved source success, for the paper's factors"
        | Some _ -> "the paper's own source success (not proved), for the paper's factors")
        (with_terms authors_terms
           (ours
              (Shot_count.attempts_fields ?attempt_ns:authors_attempt
                 ~lambda:(Q.add authors_idle authors_other) ~bound:r.source_success ())));
      step "synthesis" "less the synthesis (approximation) error"
        (with_terms authors_terms
           (ours
              (("synthesis_error", `String (Q.to_string r.synthesis_error))
               ::
               (match r.per_request_error with
               | None -> []
               | Some e ->
                   [
                     ( "synthesis_error_rule",
                       text
                         (Printf.sprintf
                            "%s per synthesized rotation request (CliffordTSpec.ctEps_le) times the .qppm's \
                             %s requests at the point"
                            (Q.to_string e) (Z.to_string requests)) );
                   ])
              @ Shot_count.attempts_fields ?attempt_ns:authors_attempt
                  ~lambda:(Q.add authors_idle authors_other) ~bound:r.bound ())));
      step "qppm_counts" "the .qppm's logical measurements and states, for the paper's counted locations"
        (with_terms (idle_terms @ counted_terms)
           (ours
              (Shot_count.attempts_fields ?attempt_ns:authors_attempt ~lambda:(Q.add authors_idle counted)
                 ~bound:r.bound ())));
    ]
  in
  ( paper,
    `Assoc
      [
        ("stem", text stem);
        ("rates", text r.source);
        ("event", text r.event);
        ("round_ns", Gap_attribution.quantity round_ns);
        ("register", `Assoc (List.map (fun (c, n) -> (c, `Int n)) register));
        ("ancilla_code", text ancilla_code);
        ("printed_qppm_counts", printed);
        ("source_toffoli_census", `String (Z.to_string census));
        ("toffoli_construction", text (Shot_count.toffoli_construction r));
        ("success_model", match model with Some _ -> text (stem ^ ".success") | None -> `Null);
        ("success_hierarchy", `List hierarchy);
        ( "rows",
          `Assoc
            [
              ("program", row prog_report);
              ("ppm", row ~fresh:ppm_life qppm_report);
              ("qec", row qec_report);
              ("system", system);
            ] );
        ( "reports",
          `Assoc
            (List.filter_map
               (fun layer ->
                 let path = report_path_of stem layer in
                 if Sys.file_exists (Filename.concat root path) then Some (layer, receipt root path) else None)
               [ "prog"; "qppm"; "qec" ]) );
      ] )

let () =
  (* SYSC_MEMPROF=FILE[:RATE]: what holds the memory (diagnostics only; Compile_profile.memprof_live) *)
  Compile_profile.memprof_live ();
  if Array.length Sys.argv = 4 && Sys.argv.(1) = "--hrs" && Sys.argv.(2) = "busy" then begin
    (* Each program wire's busy time in a cached plan: the durations of the
       events on it, through every loop and call, in ticks. A wire's events run
       one after another, so the busiest wire bounds the longest path from
       below; when the two are close, that wire is what the stage waits for. *)
    let ch = open_in_bin Sys.argv.(3) in
    let (_ : string) = Marshal.from_channel ch in
    let (s : Longest_path.snapshot) = Marshal.from_channel ch in
    let (p : Layer_runtime.planned) = Marshal.from_channel ch in
    close_in ch;
    (* per form: busy ticks of each of its globals *)
    let form_busy = Hashtbl.create 64 in
    let busy_of id =
      match Hashtbl.find_opt form_busy id with
      | Some b -> b
      | None ->
          let f = Hashtbl.find s.s_forms id in
          let index = Hashtbl.create 64 in
          Array.iteri (fun k c -> Hashtbl.replace index c k) f.globals;
          let b = Array.make (Array.length f.globals) 0 in
          Array.iteri
            (fun i (e : Prog_events.event) ->
              Array.iter
                (fun q ->
                  match Hashtbl.find_opt index q with Some k -> b.(k) <- b.(k) + f.dur.(i) | None -> ())
                e.quantum)
            f.events;
          Hashtbl.add form_busy id b;
          b
    in
    let add acc k v =
      Hashtbl.replace acc k (Z.add v (Option.value ~default:Z.zero (Hashtbl.find_opt acc k)))
    in
    (* How many times each unit and each shared call runs: from the root, then
       through the shared calls with every caller before its callees. *)
    let runs = Hashtbl.create 4096 and calls = Hashtbl.create 1024 and bodies = Hashtbl.create 1024 in
    let rec visit times (n : Layer_walk.execution_plan) =
      match n with
      | Plan_empty -> ()
      | Plan_charges cs ->
          List.iter (fun (tag, v) -> if tag = Unit_keys.id_tag then add runs (Z.to_int v) times) cs
      | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) ->
          visit times a;
          visit times b
      | Plan_repeat (k, b) | Plan_parallel_repeat (k, b) -> visit (Z.mul times k) b
      | Plan_shared (id, b) ->
          add calls id times;
          if not (Hashtbl.mem bodies id) then Hashtbl.add bodies id b
    in
    visit Z.one p.p_plan;
    (* callers before callees: reverse post-order of the call graph *)
    let order = ref [] and seen = Hashtbl.create 1024 in
    let rec callees acc (n : Layer_walk.execution_plan) =
      match n with
      | Plan_empty | Plan_charges _ -> acc
      | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) -> callees (callees acc a) b
      | Plan_repeat (_, b) | Plan_parallel_repeat (_, b) -> callees acc b
      | Plan_shared (id, b) ->
          if not (Hashtbl.mem bodies id) then Hashtbl.add bodies id b;
          id :: acc
    in
    let rec dfs id =
      if not (Hashtbl.mem seen id) then begin
        Hashtbl.add seen id ();
        List.iter dfs (callees [] (Hashtbl.find bodies id));
        order := id :: !order
      end
    in
    List.iter dfs (Hashtbl.fold (fun id _ l -> id :: l) calls []);
    List.iter
      (fun id ->
        match Hashtbl.find_opt calls id with Some times -> visit times (Hashtbl.find bodies id) | None -> ())
      !order;
    (* the unit forms the walk applies most: an application is one unit the walk computes or memoizes *)
    let by_form = Hashtbl.create 64 in
    Hashtbl.iter
      (fun iid times ->
        add by_form (Hashtbl.find s.s_forms (Hashtbl.find s.s_instances iid).form).label times)
      runs;
    let forms =
      List.sort (fun (_, a) (_, b) -> Z.compare b a) (Hashtbl.fold (fun l v acc -> (l, v) :: acc) by_form [])
    in
    Printf.printf "%d unit forms, %s applications; the most applied:\n" (List.length forms)
      (Z.to_string (List.fold_left (fun a (_, v) -> Z.add a v) Z.zero forms));
    List.iteri (fun i (l, v) -> if i < 12 then Printf.printf "  %s: %s\n" l (Z.to_string v)) forms;
    (* D_max, the longest any form takes alone: shared calls and loop bodies
       are memoized only once their wires are past it *)
    let alone =
      Hashtbl.fold
        (fun _ (f : Unit_forms.form) acc ->
          let z = Array.make f.nrecords 0 in
          let _, _, _, _, latest, _ =
            Unit_schedule.schedule f
              ~entry:(Array.make (Array.length f.globals) 0)
              ~seed_w:z ~seed_a:z ~given:None
          in
          (f.label, latest, Array.length f.events) :: acc)
        s.s_forms []
      |> List.sort (fun (_, a, _) (_, b, _) -> compare b a)
    in
    Printf.printf "the longest forms alone (ticks, events):\n";
    List.iteri (fun i (l, t, n) -> if i < 6 then Printf.printf "  %s: %d, %d\n" l t n) alone;
    let total = Hashtbl.create 1024 in
    Hashtbl.iter
      (fun iid times ->
        let i = Hashtbl.find s.s_instances iid in
        let b = busy_of i.form in
        Array.iteri (fun k w -> if b.(k) > 0 then add total w (Z.mul times (Z.of_int b.(k)))) i.wires)
      runs;
    let top =
      List.sort (fun (_, a) (_, b) -> Z.compare b a) (Hashtbl.fold (fun w v l -> (w, v) :: l) total [])
    in
    Printf.printf "%d program wires, %s busy ticks in all; the busiest (ticks):\n" (List.length top)
      (Z.to_string (List.fold_left (fun a (_, v) -> Z.add a v) Z.zero top));
    List.iteri (fun i (w, v) -> if i < 12 then Printf.printf "  wire %d: %s\n" w (Z.to_string v)) top;
    exit 0
  end;
  if Array.length Sys.argv = 4 && Sys.argv.(1) = "--hrs" && Sys.argv.(2) = "count" then begin
    (* Unit applications a cached plan will walk (loops multiplied out). *)
    let ch = open_in_bin Sys.argv.(3) in
    let (_ : string) = Marshal.from_channel ch in
    let (s : Longest_path.snapshot) = Marshal.from_channel ch in
    let (p : Layer_runtime.planned) = Marshal.from_channel ch in
    close_in ch;
    let label iid =
      match Hashtbl.find_opt s.s_instances iid with
      | Some (i : Unit_forms.instance) ->
          let f = Hashtbl.find s.s_forms i.form in
          Printf.sprintf "%s (%d program wires)" f.label (Array.length i.wires)
      | None -> "unknown instance"
    in
    let rec first (n : Layer_walk.execution_plan) =
      match n with
      | Plan_charges ((_, v) :: _) -> Some (label (Z.to_int v))
      | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) -> (
          match first a with None -> first b | x -> x)
      | Plan_repeat (_, b) | Plan_parallel_repeat (_, b) | Plan_shared (_, b) -> first b
      | _ -> None
    in
    let seen = Hashtbl.create 1024 and loops = ref [] in
    let rec count (n : Layer_walk.execution_plan) : Z.t =
      match n with
      | Plan_empty -> Z.zero
      | Plan_charges cs -> Z.of_int (List.length (List.filter (fun (t, _) -> t = Unit_keys.id_tag) cs))
      | Plan_seq (a, b) | Plan_envelope (a, b) | Plan_parallel (a, b) -> Z.add (count a) (count b)
      | Plan_repeat (k, b) | Plan_parallel_repeat (k, b) ->
          let c = count b in
          loops := (Z.mul k c, k, first b) :: !loops;
          if List.length !loops > 4096 then
            loops :=
              List.filteri (fun i _ -> i < 64) (List.sort (fun (a, _, _) (b, _, _) -> Z.compare b a) !loops);
          Z.mul k c
      | Plan_shared (id, b) -> (
          match Hashtbl.find_opt seen id with
          | Some c -> c
          | None ->
              let c = count b in
              Hashtbl.add seen id c;
              c)
    in
    Printf.printf "unit applications: %s\n" (Z.to_string (count p.p_plan));
    (* the repeated bodies with the most applications (once per plan node; a node inside a
       shared call is counted for one visit) *)
    List.sort (fun (a, _, _) (b, _, _) -> Z.compare b a) !loops
    |> List.iteri (fun i (v, k, l) ->
           if i < 20 then
             Printf.printf "  repeat %s x body = %s, first unit %s\n" (Z.to_string k) (Z.to_string v)
               (Option.value ~default:"none" l));
    exit 0
  end;
  if Array.length Sys.argv = 7 && Sys.argv.(1) = "--hrs" then begin
    if Sys.argv.(2) = "settle" then hrs_settle Sys.argv.(3) Sys.argv.(4) Sys.argv.(5) Sys.argv.(6)
    else if Sys.argv.(2) = "pin" then hrs_pin Sys.argv.(3) Sys.argv.(4) Sys.argv.(5) Sys.argv.(6)
    else hrs Sys.argv.(2) Sys.argv.(3) Sys.argv.(4) Sys.argv.(5) Sys.argv.(6);
    exit 0
  end;
  if Array.length Sys.argv = 4 && Sys.argv.(1) = "--state-counts" then begin
    (* The states one artifact asks for at a point: a .qppm's printed counts
       N_L/N_T (and their CCZ-type part), or the states a .qec requests and
       the |T> states a listing compiled from it walks. *)
    let path = Sys.argv.(2) in
    let point, arrays, unknown_tables = inputs Sys.argv.(3) in
    let body = Artifact_io.read_file path in
    let counts =
      if Filename.check_suffix path ".qppm" then
        fst (Shot_count.printed_counts ~point ~arrays ~unknown_tables (Qppm_parse.parse_file body))
      else if Filename.check_suffix path ".qec" then
        let file = Qec_text_input.parse body in
        match fst (Shot_count.qec_counts ~point ~arrays ~unknown_tables file) with
        | `Assoc xs ->
            `Assoc
              (xs
              @ [
                  ( "T_listing",
                    `String (Z.to_string (Shot_count.listing_t_states ~point ~arrays ~unknown_tables file)) );
                  ("declared_tsynth_is_words", `Bool (Shot_count.tsynth_is_words ~arrays));
                ])
        | j -> j
      else refuse "state counts read a .qppm or a .qec"
    in
    print_endline
      (Yojson.Safe.to_string
         (`Assoc
            [
              ("artifact", text path); ("md5", text (Digest.to_hex (Digest.string body))); ("counts", counts);
            ]));
    exit 0
  end;
  if Array.length Sys.argv = 4 && Sys.argv.(1) = "--context-counts" then begin
    (* The volumes of a .qec's noise contexts at a point: merges, merged and gadget block-rounds,
       logical measurements, magic states (Shot_count.qec_context_counts), for `sys_stim fit --term`. *)
    let path = Sys.argv.(2) in
    let point, arrays, unknown_tables = inputs Sys.argv.(3) in
    let body = Artifact_io.read_file path in
    if not (Filename.check_suffix path ".qec") then refuse "context counts read a .qec";
    let counts = Shot_count.qec_context_counts ~point ~arrays ~unknown_tables (Qec_text_input.parse body) in
    print_endline
      (Yojson.Safe.to_string
         (`Assoc
            [
              ("artifact", text path);
              ("md5", text (Digest.to_hex (Digest.string body)));
              ("counts", `Assoc (List.map (fun (k, v) -> (k, `String (Z.to_string v))) counts));
            ]));
    exit 0
  end;
  if Array.length Sys.argv >= 4 && Sys.argv.(1) = "--expected-attempts" then begin
    let root = Sys.argv.(2) and output = Sys.argv.(3) in
    (* `--system-runtime STEM NS SOURCE` gives STEM's System row a runtime and its source. *)
    let rec parse stems given = function
      | "--system-runtime" :: stem :: ns :: source :: rest ->
          parse stems ((stem, (Q.of_string ns, source)) :: given) rest
      | stem :: rest -> parse (stem :: stems) given rest
      | [] -> (List.rev stems, given)
    in
    let stems, given = parse [] [] (Array.to_list (Array.sub Sys.argv 4 (Array.length Sys.argv - 4))) in
    save output
      (`Assoc
         [
           ("schema", text "expected-attempts-v2");
           ("producing_executable_md5", text (producing_executable_md5 ()));
           ("source_revision", text (git_head root));
           ( "scope",
             text
               "The shot count is proved at the .qppm layer: its printed shots line E[N] <= 1/(exp(-Λ)·b), \
                with Λ over its own locations at the paper's published rates (its printed counts N_L and \
                N_T, and its idle locations N_I = V, one logical carrier for one round). The layers below \
                are assumed to realise these rates and supply only time: each row's V is every logical qubit \
                of the program for the row's runtime, in rounds of the paper's code cycle, and on the PPM \
                row also every fresh PPM qubit for its lifetime in the row's certificate. A row's expected \
                time is its attempts times its runtime. Conditional on the rates." );
           ( "papers",
             `Assoc
               (List.map
                  (fun stem -> expected_attempts ?system_runtime:(List.assoc_opt stem given) root stem)
                  stems) );
         ]);
    Printf.eprintf "Expected attempts saved to %s\n%!" output;
    exit 0
  end;
  prerr_endline
    "usage: export_hierarchy --hrs (generate|check|both|settle|pin) STAGE.runtime ROOT REPORT.json CERT\n\
    \       export_hierarchy --hrs (busy|count) CERT.plan\n\
    \       export_hierarchy --expected-attempts ROOT OUTPUT.json [--system-runtime STEM NS SOURCE] \
     RUNTIME_STEM...\n\
    \       export_hierarchy --state-counts ARTIFACT INPUTS\n\
    \       export_hierarchy --context-counts ARTIFACT.qec INPUTS";
  exit 2
