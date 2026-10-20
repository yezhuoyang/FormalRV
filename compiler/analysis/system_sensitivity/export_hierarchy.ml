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
let inputs ?(overrides=[]) path =
  let point=ref [] and tables=Hashtbl.create 16 and omitted=ref []
  and names=Hashtbl.create 64 in
  let small s =
    let z=Z.of_string (String.trim s) in
    if Z.sign z < 0 then failwith "negative execution input";
    if Z.fits_int z then Some (Z.to_int z) else None in
  List.iter (fun line ->
    let line=String.trim (List.hd (String.split_on_char '#' line)) in
    if line<>"" then begin
      let k=match String.index_opt line '=' with Some k -> k | None -> failwith "invalid execution input" in
      let name=String.trim (String.sub line 0 k) in
      let value=String.trim (String.sub line (k+1) (String.length line-k-1)) in
      if Hashtbl.mem names name then failwith ("duplicate input: "^name);
      Hashtbl.add names name ();
      if String.starts_with ~prefix:"bound[" value then omitted:=name::!omitted
      else if String.starts_with ~prefix:"[" value then begin
        if not (String.ends_with ~suffix:"]" value) then failwith "unclosed input array";
        let cells=String.sub value 1 (String.length value-2) in
        let cells=if String.trim cells="" then [] else String.split_on_char ',' cells in
        Hashtbl.add tables name (Array.of_list (List.map small cells))
      end else match small value with
      | Some n -> point:=(name,n)::!point
      | None -> omitted:=name::!omitted
    end) (String.split_on_char '\n' (Artifact_io.read_file path));
  let arrays name i = match Hashtbl.find_opt tables name with
    | Some a when i>=0 && i<Array.length a -> a.(i)
    | _ -> None in
  overrides@List.filter (fun (k,_) -> not (List.mem_assoc k overrides)) !point,arrays,List.rev !omitted

let fingerprint root path =
  let content=Artifact_io.read_file (Filename.concat root path) in
  `Assoc ["path",text path;"joined_bytes_md5",text (Digest.to_hex (Digest.string content))]

let save path data =
  let channel=open_out_bin path in
  Fun.protect ~finally:(fun()->close_out_noerr channel)
    (fun()->Yojson.Safe.pretty_to_channel channel data;output_char channel '\n')

(* The inputs a file of `--specialize name=value` options fixes. *)
let specialize_options path =
  let tokens=Artifact_io.read_file path |> String.split_on_char ' ' |> List.map String.trim
    |> List.filter ((<>) "") in
  let rec loop = function
    | [] -> []
    | "--specialize"::binding::tail ->
        (match String.split_on_char '=' binding with
        | [name;value] -> (name,int_of_string value)::loop tail
        | _ -> failwith "invalid source specialization")
    | _ -> failwith "unexpected specialization option" in
  loop tokens

(* A stage's inputs: its inputs file with its specialized values. A reserved
   table's entries take both alternatives of everything they decide, so a
   runtime bound holds for every value of the table; counting states reads the
   table itself ([~reserve:false]). *)
let spec_inputs ?(reserve=true) root (spec : Runtime_spec.spec) =
  let overrides=List.concat_map (fun f -> specialize_options (Filename.concat root f)) spec.specialize in
  let point,arrays,unknown_tables=inputs ~overrides (Filename.concat root spec.inputs) in
  let reserved=if reserve then List.filter (fun t -> not (List.mem t unknown_tables)) spec.reserve else [] in
  overrides,(point,arrays,unknown_tables@reserved)

(* ------------------------------------------------------------------------ *)
(* Hierarchical runtime: a written runtime specification of one program stage
   (Resource/Runtime/<stage>.runtime), checked against its services by a
   start-time certificate of the whole stage. `--hrs generate` proposes the
   certificate and writes it; `--hrs check` reads it, re-extracts every unit
   from the stage and checks every schedule, and judges the written bound.
   The rules checked are those of the Lean module FormalRV.Resource.Runtime. *)

(* The paths under [paths] that differ from the revision a report names: the
   build compiles the working tree, so these are part of what produced it. *)
let uncommitted_sources root paths =
  let out=Filename.temp_file "formalrv-uncommitted" ".txt" in
  let code=Sys.command (Printf.sprintf "git -C %s diff --name-only HEAD -- %s > %s 2> %s" (Filename.quote root)
    (String.concat " " (List.map Filename.quote paths)) (Filename.quote out) Filename.null) in
  let names=if code<>0 then ["unknown: git diff failed"] else
    List.filter (fun l -> l<>"") (List.map String.trim
      (String.split_on_char '\n' (Artifact_io.read_file out))) in
  (try Sys.remove out with _ -> ());
  names

let git_head root =
  let read p = try Some (String.trim (Artifact_io.read_file (Filename.concat root p))) with _ -> None in
  match read ".git/HEAD" with
  | Some h when String.starts_with ~prefix:"ref: " h ->
      let r=String.sub h 5 (String.length h-5) in
      (match read (".git/"^r) with Some c -> c | None -> "unresolved "^r)
  | Some c -> c
  | None -> "unknown"

(* A stage's paper: its spec's `paper`, else the Audit folder of its program. *)
let paper_of (spec : Runtime_spec.spec) = match spec.paper with
  | Some p -> p
  | None ->
      let rec after = function "Audit"::p::_ -> p | _::rest -> after rest | [] -> refuse ("no paper for program "^spec.program) in
      after (String.split_on_char '/' spec.program)

(* The source Toffoli census: a Toffoli, a controlled CNOT or a doubly
   controlled X counts once; a rotation is relaxed (synthesized below the
   program layer). A controlled H has no Toffoli count, so it is refused. *)
let census_leaf ~controls (p : Prog.circ) : Layer_walk.charge list =
  let one tag = {Layer_walk.tag;count=Gexpr.Lit 1} in
  match p with
  | Prog.CCCX _ -> [one "uncovered_source_toffolis"]
  | Prog.CCXg _ when controls>0 -> [one "uncovered_source_toffolis"]
  | Prog.CX_ _ when controls>1 -> [one "uncovered_source_toffolis"]
  | Prog.CH _ when controls>0 -> refuse "a controlled H has no Toffoli count"
  | Prog.CRz _ -> [one "relaxed_source_rotations"]
  | _ -> []

(* Everything about the paper comes from its written files: the spec names the
   stage, its inputs and services, and how the stage is cut into units (timed
   macros, reserved tables, specialized inputs); no paper is known here. *)
let hrs mode spec_path root report_path cert_path =
  let spec_text=Artifact_io.read_file spec_path in
  let spec=Runtime_spec.parse_spec spec_text in
  let services_file=Filename.concat (Filename.dirname spec_path) spec.services_path in
  let services_text=Artifact_io.read_file services_file in
  let services=Runtime_spec.parse_services services_text in
  let paper=paper_of spec in
  let extra=spec.specialize in
  let overrides,(point,arrays,unknown_tables)=spec_inputs root spec in
  let lp=match mode with
    | "generate" | "both" -> Longest_path.create `Generate
    | "check" -> let lp=Longest_path.create `Check in Longest_path.load lp cert_path; lp
    | m -> refuse ("unknown --hrs mode "^m) in
  let started=Sys.time () in
  let program_text,program_md5=match spec.layer with
    | Runtime_spec.Prog -> let t=Progc.load_prog (Filename.concat root spec.program) in t,Digest.to_hex (Digest.string t)
    | _ -> let t=Artifact_io.read_file (Filename.concat root spec.program) in t,Digest.to_hex (Digest.string t) in
  let timed=List.map fst spec.timed in
  let source_path () = match spec.source with
    | Some s -> s
    | None -> refuse "a prog or qec stage names its source program (`source <path>`) for the Toffoli census" in
  (* An independent census of the source's Toffolis by the source interpreter. *)
  let source_toffolis () =
    let profile : Layer_walk.profile = {name="Toffoli census";
      prices=List.map (fun t -> t,Q.zero) ["uncovered_source_toffolis";"relaxed_source_rotations"];
      ppm_leaf=(fun _ -> []);qec_leaf=(fun _ _ _ -> [])} in
    let r=Layer_program.run ~trip_limit:200000000 ~point ~arrays ~unknown_tables ~profile
      ~macro:(fun ~controls:_ _ _ -> None) ~node:(fun _ -> None)
      ~leaf:census_leaf
      (Prog.parse_file (Progc.load_prog (Filename.concat root (source_path ())))) in
    Option.value ~default:Z.zero (List.assoc_opt "uncovered_source_toffolis" r.totals.work) in
  let file_md5 p = Digest.to_hex (Digest.string (Artifact_io.read_file p)) in
  let layer_name=match spec.layer with Runtime_spec.Prog -> "prog" | Qppm -> "qppm" | Qec -> "qec" in
  let theorems=`List (List.map text [
    "FormalRV.Resource.Runtime.longestPath_le_makespan";
    "FormalRV.Resource.Runtime.longestPath_attained";
    "FormalRV.Resource.Runtime.asap_le_start";
    "FormalRV.Resource.Runtime.depsOK_append_frontier";
    "FormalRV.Resource.Runtime.depsOK_shift";
    "FormalRV.Resource.Runtime.valid_of_rename";
    "FormalRV.Resource.Runtime.iter_skip";
    "FormalRV.Resource.Runtime.satisfies_runtime"]) in
  let common status =
    ["schema",text "formalrv-hierarchical-runtime-v1";
     "status",text status;
     "evidence_class",text "OCAML_CHECKED_CERTIFICATE_LEAN_PROVED_RULES";
     "evidence_scope",text "The longest path of the exact stage at the selected input is computed unit by unit with per-wire frontiers (no barriers) by the OCaml checker of record, which checks every certified start against its dependencies (entry frontier, the unit's own order, and per record the write mark for a read and the access mark for a write of a record no earlier event of the unit wrote; records are named by the layer: the program's, the Pauli frame of a program wire, a record of a walked gadget's call frame fresh at each call, or bits of a QEC outcome band) and compares the source Toffoli census. The longest-path characterization and the certificate, frontier-composition, translation and renaming rules are proved in Lean (FormalRV.Resource.Runtime.LongestPath, Schedule, Compose); the OCaml run is not a Lean kernel proof of this instance.";
     "paper",text paper;"layer",text layer_name;"label",text spec.rlabel;
     "mode",text mode;
     "source_revision",text (git_head root);
     "uncommitted_sources",strings (uncommitted_sources root ["compiler";"FormalRV/Resource/Runtime";
       spec_path;services_file]);
     "producing_executable_md5",text (producing_executable_md5 ());
     "artifacts",`List (List.map (fingerprint root) ([spec.program;spec.inputs]@extra) @
       [`Assoc["path",text spec_path;"joined_bytes_md5",text (Digest.to_hex (Digest.string spec_text))];
        `Assoc["path",text services_file;"joined_bytes_md5",text (Digest.to_hex (Digest.string services_text))]]);
     "program_md5",text program_md5;
     "options",text "none: the stage is read as installed; no compiler option applies at this layer";
     "inputs",`Assoc["scalars",`Assoc (List.map (fun (k,v) -> k,`Int v) point);
       "overrides",`Assoc (List.map (fun (k,v) -> k,`Int v) overrides);
       "unavailable_large_scalars_or_bounded_tables",strings unknown_tables];
     "written_specification",`Assoc["bound",Gap_attribution.quantity spec.bound_ns;
       "meaning",text "The longest path of the stage's dependency graph at the inputs, every primitive priced by the written services, times the tick, is at most the bound (Lean: FormalRV.Resource.Runtime.longestPath; the earliest-start certificate attains it, longestPath_attained). Finite limits (caps, factories, batches) are System assumptions."];
     "services",`Assoc["label",text services.label;"tick",Gap_attribution.quantity services.tick_ns;
       "services",`List (List.map (fun (x:Runtime_spec.service) -> `Assoc["name",text x.sname;
         "duration",Gap_attribution.quantity x.duration_ns]) services.services);
       "finite_limits",text "none at this layer: concurrency caps, factories and batches are System assumptions";
       "assumptions",`List (List.map (fun (a:Runtime_spec.assumption) ->
         `Assoc["name",text a.aname;"source",text a.source;"text",text a.text]) services.assumptions)];
     "theorems",theorems] in
  (* The plan cache beside the certificate, keyed by everything planning reads. *)
  let cache=(cert_path^".plan",Digest.to_hex (Digest.string (String.concat "\n"
    [producing_executable_md5 ();layer_name;program_md5;Digest.to_hex (Digest.string services_text);
     Digest.to_hex (Digest.string (Artifact_io.read_file (Filename.concat root spec.inputs)));
     String.concat "," (List.map (fun (k,v) -> k^"="^string_of_int v) point);
     String.concat "," unknown_tables]))) in
  let compute () = match spec.layer with
    | Runtime_spec.Prog ->
        let macros=List.map (fun (m,service) -> match service with
          | Some s -> m,s
          | None -> refuse ("the prog stage prices the Toffolis of each timed macro: `timed "^m^" <service>`")) spec.timed in
        let r=Layer_runtime.prog ~cache ~lp ~services ~macros ~point ~arrays ~unknown_tables (Prog.parse_file program_text) in
        let scheduled=List.fold_left (fun a (_,v) -> Z.add a v) Z.zero
          (List.filter (fun (k,_) -> List.mem k (List.map snd macros)) r.counts) in
        let census=source_toffolis () in
        if not (Z.equal scheduled census) then
          refuse (Printf.sprintf "Toffoli coverage: scheduled %s, source census %s" (Z.to_string scheduled) (Z.to_string census));
        r,`Assoc["toffolis_scheduled",`String (Z.to_string scheduled);"toffolis_in_source_census",`String (Z.to_string census)]
    | Runtime_spec.Qppm ->
        let r=Layer_runtime.qppm ~cache ~lp ~services ~timed ~point ~arrays ~unknown_tables (Qppm_parse.parse_file program_text) in
        r,`Assoc (List.map (fun (k,v) -> k,`String (Z.to_string v)) r.counts)
    | Runtime_spec.Qec ->
        let r=Layer_runtime.qec ~cache ~lp ~services ~timed ~point ~arrays ~unknown_tables
          (Qec_text_input.parse program_text) in
        let requests=Option.value ~default:Z.zero (List.assoc_opt "magic_requests_ccz" r.counts) in
        let census=source_toffolis () in
        if not (Z.equal requests census) then
          refuse (Printf.sprintf "CCZ request coverage: scheduled %s, source Toffoli census %s" (Z.to_string requests) (Z.to_string census));
        r,`Assoc (("toffolis_in_source_census",`String (Z.to_string census))
          :: List.map (fun (k,v) -> k,`String (Z.to_string v)) r.counts) in
  let r,coverage=try compute () with
    | (Layer_walk.Refused m | Invalid_argument m | Failure m) ->
        save report_path (`Assoc (common "NOT_ESTABLISHED" @ ["failures",`List [text m];
          "cpu_seconds",`Float (Sys.time ()-.started)]));
        Printf.eprintf "%s %s %s: NOT_ESTABLISHED: %s\n%!" mode paper layer_name m;
        exit 2 in
  (* One report: [mode] is generate or check; [lp] the walk's state. *)
  let report ?(extra=[]) ~mode ~path ~ticks ~local_ticks ~(lp:Longest_path.t) ~engine ~seconds () =
    let runtime_ns=Q.mul services.tick_ns (Q.of_int ticks) in
    let detail=`Assoc["longest_path_ticks",`Int ticks;"coverage",coverage;"engine",engine] in
    let within=Q.leq runtime_ns spec.bound_ns in
    let status=match mode,within with
      | "generate",_ -> "CANDIDATE_GENERATED_NOT_CHECKED"
      | _,true -> "ESTABLISHED"
      | _,false -> "NOT_ESTABLISHED" in
    save path (`Assoc (List.remove_assoc "mode" (common status) @ [
      "mode",text mode;
      "certificate",`Assoc["file",text cert_path;"md5",text (if Sys.file_exists cert_path then file_md5 cert_path else "");
        "unit_schedules",`Int (Hashtbl.length lp.certificates);"checked",`Int lp.checked];
      "result",`Assoc["runtime",Gap_attribution.quantity runtime_ns;"within_written_bound",`Bool within;
        "slack",Gap_attribution.quantity (Q.sub spec.bound_ns runtime_ns);
        "local_wire_lifetime",Gap_attribution.quantity (Q.mul services.tick_ns (Q.of_bigint local_ticks))];
      "failures",`List (if within || mode="generate" then [] else
        [text "the longest path exceeds the written bound"]);
      "cpu_seconds",`Float seconds;
      "detail",detail] @ extra));
    Printf.eprintf "%s %s %s: %s ns (%.6f h) against %s ns: %s\n%!" mode paper layer_name (Q.to_string runtime_ns)
      (Q.to_float runtime_ns /. 3.6e12) (Q.to_string spec.bound_ns) status in
  let seconds=Sys.time ()-.started in
  match mode with
  | "both" ->
      (* Plan once: generate, store the certificate, then check the stored
         certificate over the same plan with a fresh checker. *)
      Longest_path.save lp cert_path;
      let generated_runtime=Q.mul services.tick_ns (Q.of_int r.ticks) in
      Printf.eprintf "generate %s %s: %s ns (%.6f h)\n%!" paper layer_name (Q.to_string generated_runtime)
        (Q.to_float generated_runtime /. 3.6e12);
      let checker=Longest_path.checker_of lp in
      Longest_path.load checker cert_path;
      let t0=Sys.time () in
      let ticks,counts=Longest_path.run checker r.plan in
      if ticks<>r.ticks then refuse (Printf.sprintf "the checked certificate takes %d ticks, the generated %d" ticks r.ticks);
      let _,local_ticks=Longest_path.split_local counts in
      if not (Z.equal local_ticks r.local_ticks) then refuse "the checked certificate gives other local-wire lifetimes";
      report ~mode:"check" ~path:report_path ~ticks ~local_ticks ~lp:checker
        ~engine:(Layer_runtime.summary checker ["walk_cpu_seconds",`Float (Sys.time ()-.t0)]) ~seconds:(Sys.time ()-.started)
        ~extra:["generation",`Assoc["cpu_seconds",`Float seconds;"certificate_md5",text (file_md5 cert_path);
          "runtime",Gap_attribution.quantity generated_runtime;"engine",r.json]] ()
  | _ ->
      if mode="generate" then Longest_path.save lp cert_path;
      report ~mode ~path:report_path ~ticks:r.ticks ~local_ticks:r.local_ticks ~lp ~engine:r.json ~seconds ()

(* A check report against a bound written after the check: the walk is not
   repeated. The program, inputs, services and certificate must be the ones
   the check read; the bound is compared with the checked runtime. *)
let hrs_settle spec_path root report_path cert_path =
  let open Yojson.Safe.Util in
  let checked=Yojson.Safe.from_string (Artifact_io.read_file report_path) in
  if checked |> member "mode" |> to_string <> "check" then refuse "settle needs a check report";
  let spec_text=Artifact_io.read_file spec_path in
  let spec=Runtime_spec.parse_spec spec_text in
  let file_md5 p = Digest.to_hex (Digest.string (Artifact_io.read_file p)) in
  List.iter (fun a ->
    let path=a |> member "path" |> to_string in
    if path<>spec_path then begin
      let recorded=a |> member "joined_bytes_md5" |> to_string in
      let now=Digest.to_hex (Digest.string (Artifact_io.read_file (Filename.concat root path))) in
      if recorded<>now then refuse ("settle: "^path^" changed since the check")
    end) (checked |> member "artifacts" |> to_list);
  let cert=checked |> member "certificate" |> member "md5" |> to_string in
  if file_md5 cert_path<>cert then refuse "settle: the certificate changed since the check";
  let runtime=Q.of_string (checked |> member "result" |> member "runtime" |> member "exact_ns" |> to_string) in
  let within=Q.leq runtime spec.bound_ns in
  let replace k v fields = (k,v)::List.remove_assoc k fields in
  let fields=to_assoc checked
    |> replace "status" (`String (if within then "ESTABLISHED" else "NOT_ESTABLISHED"))
    |> replace "result" (`Assoc(["runtime",Gap_attribution.quantity runtime;"within_written_bound",`Bool within;
         "slack",Gap_attribution.quantity (Q.sub spec.bound_ns runtime)]
         @ (match checked |> member "result" |> member "local_wire_lifetime" with `Null -> [] | l -> ["local_wire_lifetime",l])))
    |> replace "written_specification" (`Assoc (replace "bound" (Gap_attribution.quantity spec.bound_ns)
         (to_assoc (checked |> member "written_specification"))))
    |> replace "failures" (`List (if within then [] else [`String "the longest path exceeds the written bound"]))
    |> replace "settled" (`Assoc["check_report_md5",`String (Digest.to_hex (Digest.string (Artifact_io.read_file report_path)));
         "spec_md5",`String (Digest.to_hex (Digest.string spec_text));"source_revision",`String (git_head root);
         "meaning",`String "the written bound was compared with the checked runtime after the check; the program, inputs, services and certificate are the ones the check read"]) in
  save report_path (`Assoc (List.rev fields));
  Printf.eprintf "settle %s: %s ns against %s ns: %s\n%!" spec.rlabel (Q.to_string runtime) (Q.to_string spec.bound_ns)
    (if within then "ESTABLISHED" else "NOT_ESTABLISHED")

(* Write a check report's runtime as the stage's bound, then settle the report
   against it: the tightest bound the check supports. *)
let hrs_pin spec_path root report_path cert_path =
  let open Yojson.Safe.Util in
  let checked=Yojson.Safe.from_string (Artifact_io.read_file report_path) in
  if checked |> member "mode" |> to_string <> "check" then refuse "pin needs a check report";
  let runtime=checked |> member "result" |> member "runtime" |> member "exact_ns" |> to_string in
  if not (String.for_all (fun c -> c >= '0' && c <= '9') runtime) then refuse ("pin: a runtime that is not whole ns: "^runtime);
  let lines=String.split_on_char '\n' (String.concat "" (String.split_on_char '\r' (Artifact_io.read_file spec_path))) in
  let bound=List.filter (fun l -> match String.split_on_char ' ' (String.trim l) with "bound"::_ -> true | _ -> false) lines in
  if List.length bound<>1 then refuse "pin: the spec needs exactly one bound line";
  let text=String.concat "\n" (List.map (fun l -> if List.memq l bound then "bound "^runtime^" ns" else l) lines) in
  let ch=open_out_bin spec_path in
  output_string ch text; close_out ch;
  hrs_settle spec_path root report_path cert_path

(* ------------------------------------------------------------------------ *)
(* Expected attempts at every row of a paper's runtime table.

   The printed shots line of the paper's .qppm, E[N] <= 1/(exp(-Λ)·b), is
   evaluated (Shot_count) at the exposure of each row's certified schedule:
   every block of the QEC program's register for the row's runtime, at the
   round its QEC services assume (syndrome_round); the qubits private to a
   unit (the fresh qubits of the PPM program, the logical ancilla blocks of the
   QEC program) for their lifetimes in that schedule, as blocks of the ancilla
   code; and the states the QEC program requests (one CCZ-type state per source
   Toffoli, as the QEC row's census checks). The program row's units have no
   private qubits. The last row evaluates the PPM program's own printed counts
   on the PPM row's schedule instead. The System row reads the VM location
   block of the listing its report validates.

   A paper is named by its runtime stem FormalRV/Audit/<Paper>/Resource/Runtime/<stem>:
   its stage specifications, its installed reports
   (Resource/Reports/HierarchicalRuntime/<stem>.<layer>.json) and its published
   rates (Shot_count, by the specification's paper) are all that is read. *)

let report_path_of stem layer =
  Filename.concat (Filename.concat (Filename.dirname (Filename.dirname stem)) "Reports/HierarchicalRuntime")
    (Filename.basename stem^"."^layer^".json")

(* A stage's specification, its installed report (established, for this very
   program) and its program text. *)
let installed_stage root stem layer =
  let open Yojson.Safe.Util in
  let name=Filename.basename stem^"."^layer in
  let spec_path=Filename.concat root (stem^"."^layer^".runtime") in
  let spec=Runtime_spec.parse_spec (Artifact_io.read_file spec_path) in
  let path=Filename.concat root (report_path_of stem layer) in
  if not (Sys.file_exists path) then refuse (name^": no installed report");
  let report=Yojson.Safe.from_file path in
  if report |> member "status" |> to_string <> "ESTABLISHED" then refuse (name^": the report is not established");
  let text=match spec.layer with
    | Runtime_spec.Prog -> Progc.load_prog (Filename.concat root spec.program)
    | _ -> Artifact_io.read_file (Filename.concat root spec.program) in
  if report |> member "program_md5" |> to_string <> Digest.to_hex (Digest.string text) then
    refuse (name^": the report was made for another program");
  spec_path,spec,report,text

(* An exact quantity of a report's result, if it has one. *)
let result_ns report key =
  let open Yojson.Safe.Util in
  match report |> member "result" |> member key with
  | `Null -> None
  | q -> Some (q |> member "exact_ns" |> to_string |> Q.of_string)

let receipt root path =
  `Assoc ["path",text path;"md5",text (Digest.to_hex (Digest.string (Artifact_io.read_file (Filename.concat root path))))]

let expected_attempts root stem =
  let open Yojson.Safe.Util in
  let _,_,prog_report,_=installed_stage root stem "prog"
  and _,qppm_spec,qppm_report,qppm_text=installed_stage root stem "qppm"
  and qec_spec_path,qec_spec,qec_report,qec_text=installed_stage root stem "qec" in
  if qppm_spec.inputs<>qec_spec.inputs || qppm_spec.specialize<>qec_spec.specialize then
    refuse (stem^": the PPM and QEC stages read different inputs");
  let paper=paper_of qec_spec in
  let r=Shot_count.of_paper paper in
  let _,(point,arrays,unknown_tables)=spec_inputs ~reserve:false root qec_spec in
  let services=Runtime_spec.parse_services (Artifact_io.read_file
    (Filename.concat (Filename.dirname qec_spec_path) qec_spec.services_path)) in
  let round_ns=match List.find_opt (fun (s : Runtime_spec.service) -> s.sname="syndrome_round") services.services with
    | Some s -> s.duration_ns | None -> refuse (stem^": the QEC services have no syndrome_round") in
  let runtime report=match result_ns report "runtime" with Some q -> q | None -> refuse (stem^": a report without a runtime") in
  let lifetime layer report=match result_ns report "local_wire_lifetime" with
    | Some q -> q | None -> refuse (stem^"."^layer^": the report records no local-wire lifetime; check the stage again") in
  (match result_ns prog_report "local_wire_lifetime" with
   | Some q when Q.sign q > 0 -> refuse (stem^".prog: program units hold private qubits")
   | _ -> ());
  let qec=Qec_text_input.parse qec_text in
  let printed=Shot_count.printed_counts ~point ~arrays ~unknown_tables (Qppm_parse.parse_file qppm_text) in
  let requested=Shot_count.qec_counts ~point ~arrays ~unknown_tables qec in
  let register=Shot_count.register ~point qec and ancilla_code=Shot_count.ancilla_code qec in
  let row ~attempt ~ancilla (m,ccz,t) =
    Shot_count.json r ~attempt_ns:attempt
      (Shot_count.of_schedule ~register ~round:(fun _ -> round_ns) ~attempt_ns:attempt ~ancilla_ns:ancilla
         ~ancilla_code ~measurements:m ~ccz ~t) in
  let prog_ns=runtime prog_report and ppm_ns=runtime qppm_report and qec_ns=runtime qec_report in
  let ppm_life=lifetime "qppm" qppm_report and qec_life=lifetime "qec" qec_report in
  let qec_md5=Digest.to_hex (Digest.string qec_text) in
  let system_path=report_path_of stem "system" in
  let system,executed=
    if not (Sys.file_exists (Filename.concat root system_path)) then
      `Assoc ["status",text "NOT_ESTABLISHED";"blocker",text "no System report"],`Null
    else
    let report=Yojson.Safe.from_file (Filename.concat root system_path) in
    if report |> member "status" |> to_string <> "ESTABLISHED" then
      `Assoc ["status",text "NOT_ESTABLISHED";"report",text system_path;
        "blocker",(match report |> member "blocker" with `String b -> text b | _ -> text "not established")],`Null
    else begin
      let vm_path=match report |> member "vm_report" with
        | `String p -> p | _ -> refuse (stem^": the System report names no vm_report") in
      let vm=Yojson.Safe.from_file (Filename.concat root vm_path) in
      let listing=report |> member "listing_md5" |> to_string in
      let vm_listing=match vm |> member "listing_md5" with
        | `String m -> m | _ -> vm |> member "provenance" |> member "listing_md5" |> to_string in
      if vm_listing<>listing then refuse (stem^": the VM report names another listing than the System report");
      if vm |> member "status" |> to_string <> "RESOURCE_VALIDATED" then refuse (stem^": the VM report is not RESOURCE_VALIDATED");
      if report |> member "qec_md5" |> to_string <> qec_md5 then
        refuse (stem^": the System listing compiles another QEC program than the QEC row");
      let vm_ns=Q.of_string (Yojson.Safe.to_string (member "runtime_upper_bound_ns" vm)) in
      let e=Shot_count.of_location r (member "location" vm) in
      (match Shot_count.executed_json r ~arrays ~t:(Shot_count.listing_t_states ~point ~arrays ~unknown_tables qec)
         ~attempt_ns:vm_ns e with
       | `Assoc xs -> `Assoc (("status",text "ESTABLISHED") :: xs @ ["report",text system_path;"vm",receipt root vm_path])
       | j -> j),
      `Assoc ["CCZ_type",`String (Z.to_string e.ccz_states);"T",`String (Z.to_string e.t_states);
        "Y_plus",`String (Z.to_string e.measurements)]
    end in
  paper,`Assoc [
    "stem",text stem;
    "rates",text r.source;"event",text r.event;
    "round_ns",Gap_attribution.quantity round_ns;
    "register",`Assoc (List.map (fun (c,n) -> c,`Int n) register);
    "ancilla_code",text ancilla_code;
    "counts",`Assoc ["printed_qppm",fst printed;"requested_by_qec",fst requested;"executed_by_system",executed];
    "rows",`Assoc [
      "program",row ~attempt:prog_ns ~ancilla:Q.zero (snd requested);
      "ppm",row ~attempt:ppm_ns ~ancilla:ppm_life (snd requested);
      "qec",row ~attempt:qec_ns ~ancilla:qec_life (snd requested);
      "system",system;
      "printed_counts_on_ppm_schedule",row ~attempt:ppm_ns ~ancilla:ppm_life (snd printed)];
    "reports",`Assoc (List.map (fun layer -> layer,receipt root (report_path_of stem layer)) ["prog";"qppm";"qec"])]

let () =
  if Array.length Sys.argv=4 && Sys.argv.(1)="--hrs" && Sys.argv.(2)="busy" then begin
    (* Each program wire's busy time in a cached plan: the durations of the
       events on it, through every loop and call, in ticks. A wire's events run
       one after another, so the busiest wire bounds the longest path from
       below; when the two are close, that wire is what the stage waits for. *)
    let ch=open_in_bin Sys.argv.(3) in
    let (_ : string)=Marshal.from_channel ch in
    let (s : Longest_path.snapshot)=Marshal.from_channel ch in
    let (p : Layer_runtime.planned)=Marshal.from_channel ch in
    close_in ch;
    (* per form: busy ticks of each of its globals *)
    let form_busy=Hashtbl.create 64 in
    let busy_of id = match Hashtbl.find_opt form_busy id with
      | Some b -> b
      | None ->
          let f=Hashtbl.find s.s_forms id in
          let index=Hashtbl.create 64 in
          Array.iteri (fun k c -> Hashtbl.replace index c k) f.globals;
          let b=Array.make (Array.length f.globals) 0 in
          Array.iteri (fun i (e:Source_events.event) -> Array.iter (fun q ->
            match Hashtbl.find_opt index q with Some k -> b.(k)<-b.(k)+f.dur.(i) | None -> ()) e.quantum) f.events;
          Hashtbl.add form_busy id b; b in
    let add acc k v = Hashtbl.replace acc k (Z.add v (Option.value ~default:Z.zero (Hashtbl.find_opt acc k))) in
    (* How many times each unit and each shared call runs: from the root, then
       through the shared calls with every caller before its callees. *)
    let runs=Hashtbl.create 4096 and calls=Hashtbl.create 1024 and bodies=Hashtbl.create 1024 in
    let rec visit times (n : Layer_walk.execution_plan) = match n with
      | Plan_empty -> ()
      | Plan_charges cs -> List.iter (fun (tag,v) -> if tag=Unit_keys.id_tag then add runs (Z.to_int v) times) cs
      | Plan_seq (a,b) | Plan_envelope (a,b) | Plan_parallel (a,b) -> visit times a; visit times b
      | Plan_repeat (k,b) | Plan_parallel_repeat (k,b) -> visit (Z.mul times k) b
      | Plan_shared (id,b) -> add calls id times; if not (Hashtbl.mem bodies id) then Hashtbl.add bodies id b in
    visit Z.one p.p_plan;
    (* callers before callees: reverse post-order of the call graph *)
    let order=ref [] and seen=Hashtbl.create 1024 in
    let rec callees acc (n : Layer_walk.execution_plan) = match n with
      | Plan_empty | Plan_charges _ -> acc
      | Plan_seq (a,b) | Plan_envelope (a,b) | Plan_parallel (a,b) -> callees (callees acc a) b
      | Plan_repeat (_,b) | Plan_parallel_repeat (_,b) -> callees acc b
      | Plan_shared (id,b) -> if not (Hashtbl.mem bodies id) then Hashtbl.add bodies id b; id::acc in
    let rec dfs id =
      if not (Hashtbl.mem seen id) then begin
        Hashtbl.add seen id ();
        List.iter dfs (callees [] (Hashtbl.find bodies id));
        order:=id :: !order
      end in
    List.iter dfs (Hashtbl.fold (fun id _ l -> id::l) calls []);
    List.iter (fun id -> match Hashtbl.find_opt calls id with
      | Some times -> visit times (Hashtbl.find bodies id)
      | None -> ()) !order;
    let total=Hashtbl.create 1024 in
    Hashtbl.iter (fun iid times ->
      let i=Hashtbl.find s.s_instances iid in
      let b=busy_of i.form in
      Array.iteri (fun k w -> if b.(k)>0 then add total w (Z.mul times (Z.of_int b.(k)))) i.wires) runs;
    let top=List.sort (fun (_,a) (_,b) -> Z.compare b a) (Hashtbl.fold (fun w v l -> (w,v)::l) total []) in
    Printf.printf "%d program wires, %s busy ticks in all; the busiest (ticks):\n" (List.length top)
      (Z.to_string (List.fold_left (fun a (_,v) -> Z.add a v) Z.zero top));
    List.iteri (fun i (w,v) -> if i < 12 then Printf.printf "  wire %d: %s\n" w (Z.to_string v)) top;
    exit 0
  end;
  if Array.length Sys.argv=4 && Sys.argv.(1)="--hrs" && Sys.argv.(2)="count" then begin
    (* Unit applications a cached plan will walk (loops multiplied out). *)
    let ch=open_in_bin Sys.argv.(3) in
    let (_ : string)=Marshal.from_channel ch in
    let (s : Longest_path.snapshot)=Marshal.from_channel ch in
    let (p : Layer_runtime.planned)=Marshal.from_channel ch in
    close_in ch;
    let label iid = match Hashtbl.find_opt s.s_instances iid with
      | Some (i : Longest_path.instance) ->
          let f=Hashtbl.find s.s_forms i.form in Printf.sprintf "%s (%d program wires)" f.label (Array.length i.wires)
      | None -> "unknown instance" in
    let rec first (n : Layer_walk.execution_plan) = match n with
      | Plan_charges ((_,v)::_) -> Some (label (Z.to_int v))
      | Plan_seq (a,b) | Plan_envelope (a,b) | Plan_parallel (a,b) -> (match first a with None -> first b | x -> x)
      | Plan_repeat (_,b) | Plan_parallel_repeat (_,b) | Plan_shared (_,b) -> first b
      | _ -> None in
    let seen=Hashtbl.create 1024 and loops=ref [] in
    let rec count (n : Layer_walk.execution_plan) : Z.t =
      match n with
      | Plan_empty -> Z.zero
      | Plan_charges cs -> Z.of_int (List.length (List.filter (fun (t,_) -> t=Unit_keys.id_tag) cs))
      | Plan_seq (a,b) | Plan_envelope (a,b) | Plan_parallel (a,b) -> Z.add (count a) (count b)
      | Plan_repeat (k,b) | Plan_parallel_repeat (k,b) ->
          let c=count b in
          loops:=(Z.mul k c,k,first b) :: !loops;
          if List.length !loops > 4096 then loops:=List.filteri (fun i _ -> i < 64)
            (List.sort (fun (a,_,_) (b,_,_) -> Z.compare b a) !loops);
          Z.mul k c
      | Plan_shared (id,b) -> (match Hashtbl.find_opt seen id with
          | Some c -> c | None -> let c=count b in Hashtbl.add seen id c; c) in
    Printf.printf "unit applications: %s\n" (Z.to_string (count p.p_plan));
    (* the repeated bodies with the most applications (once per plan node; a node inside a
       shared call is counted for one visit) *)
    List.sort (fun (a,_,_) (b,_,_) -> Z.compare b a) !loops
    |> List.iteri (fun i (v,k,l) -> if i < 20 then Printf.printf "  repeat %s x body = %s, first unit %s\n"
         (Z.to_string k) (Z.to_string v) (Option.value ~default:"none" l));
    exit 0
  end;
  if Array.length Sys.argv=7 && Sys.argv.(1)="--hrs" then begin
    if Sys.argv.(2)="settle" then hrs_settle Sys.argv.(3) Sys.argv.(4) Sys.argv.(5) Sys.argv.(6)
    else if Sys.argv.(2)="pin" then hrs_pin Sys.argv.(3) Sys.argv.(4) Sys.argv.(5) Sys.argv.(6)
    else hrs Sys.argv.(2) Sys.argv.(3) Sys.argv.(4) Sys.argv.(5) Sys.argv.(6);
    exit 0
  end;
  if Array.length Sys.argv>=5 && Sys.argv.(1)="--listing-attempts" then begin
    (* Expected attempts of VM-validated listings compiled from a paper's QEC
       stage (named by its runtime stem), one VM receipt per argument, as the
       System row of --expected-attempts evaluates them. *)
    let stem=Sys.argv.(2) and root=Sys.argv.(3) in
    let spec=Runtime_spec.parse_spec (Artifact_io.read_file (Filename.concat root (stem^".qec.runtime"))) in
    let r=Shot_count.of_paper (paper_of spec) in
    let _,(point,arrays,unknown_tables)=spec_inputs ~reserve:false root spec in
    let t=Shot_count.listing_t_states ~point ~arrays ~unknown_tables
      (Qec_text_input.parse (Artifact_io.read_file (Filename.concat root spec.program))) in
    let rows=List.map (fun path ->
      let vm=Yojson.Safe.from_file path in
      let ns=Q.of_string (Yojson.Safe.to_string (Yojson.Safe.Util.member "runtime_upper_bound_ns" vm)) in
      `Assoc ["vm",text path;
        "attempts",Shot_count.listing_json r ~arrays ~t ~attempt_ns:ns (Yojson.Safe.Util.member "location" vm)])
      (Array.to_list (Array.sub Sys.argv 4 (Array.length Sys.argv-4))) in
    print_endline (Yojson.Safe.to_string (`List rows));
    exit 0
  end;
  if Array.length Sys.argv=4 && Sys.argv.(1)="--state-counts" then begin
    (* The states one artifact asks for at a point: a .qppm's printed counts
       N_L/N_T (and their CCZ-type part), or the states a .qec requests and
       the |T> states a listing compiled from it walks. *)
    let path=Sys.argv.(2) in
    let point,arrays,unknown_tables=inputs Sys.argv.(3) in
    let body=Artifact_io.read_file path in
    let counts,_=if Filename.check_suffix path ".qppm" then
        Shot_count.printed_counts ~point ~arrays ~unknown_tables (Qppm_parse.parse_file body)
      else if Filename.check_suffix path ".qec" then
        let file=Qec_text_input.parse body in
        (match Shot_count.qec_counts ~point ~arrays ~unknown_tables file with
         | `Assoc xs,c -> `Assoc (xs @ [
             "T_listing",`String (Z.to_string (Shot_count.listing_t_states ~point ~arrays ~unknown_tables file));
             "declared_tsynth_is_words",`Bool (Shot_count.tsynth_is_words ~arrays)]),c
         | j -> j)
      else refuse "state counts read a .qppm or a .qec" in
    print_endline (Yojson.Safe.to_string (`Assoc ["artifact",text path;
      "md5",text (Digest.to_hex (Digest.string body));"counts",counts]));
    exit 0
  end;
  if Array.length Sys.argv>=4 && Sys.argv.(1)="--expected-attempts" then begin
    let root=Sys.argv.(2) and output=Sys.argv.(3) in
    let stems=Array.to_list (Array.sub Sys.argv 4 (Array.length Sys.argv-4)) in
    save output (`Assoc ["schema",text "expected-attempts-v2";
      "producing_executable_md5",text (producing_executable_md5 ());
      "source_revision",text (git_head root);
      "scope",text "The printed shots line E[N] <= 1/(exp(-Λ)·b) of each paper's .qppm, with Λ evaluated at the paper's published rates on the exposure of each row of its runtime table: the QEC program's register for the row's runtime at the QEC services' syndrome round, the qubits private to a unit (fresh PPM qubits, logical ancilla blocks) for their lifetimes in the row's certified schedule, and the states the QEC program requests; the System row reads the VM location block of its validated listing, whose |T> states are those of the certified words it walks. The last row evaluates the .qppm's own printed counts N_L and N_T on the PPM row's schedule. Surgery regions and factory workspace are charged only at the System layer. Conditional on the rates and on the listing realising the artifact.";
      "papers",`Assoc (List.map (expected_attempts root) stems)]);
    Printf.eprintf "Expected attempts saved to %s\n%!" output;
    exit 0
  end;
  prerr_endline "usage: export_hierarchy --hrs (generate|check|both|settle|pin) STAGE.runtime ROOT REPORT.json CERT\n\
\       export_hierarchy --hrs (busy|count) CERT.plan\n\
\       export_hierarchy --expected-attempts ROOT OUTPUT.json RUNTIME_STEM...\n\
\       export_hierarchy --listing-attempts RUNTIME_STEM ROOT VM.json...\n\
\       export_hierarchy --state-counts ARTIFACT INPUTS";
  exit 2
