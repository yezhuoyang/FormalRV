(* The staged .qec -> .sysprog compiler (docs/design/QEC_TO_SYS_PASSES.md).

   qec_sys_staged input.qec --machine M --system-spec K -o out.sysprog [--dump DIR] [--opt a,b]

   The machine and the system specification are required inputs.  `--dump DIR`
   writes each intermediate program (VPC, VSC, ASC) for inspection.

   With `--opt derive-contracts` every printed contract is derived at the parameter point
   (`--point`, required) and the schedule depends on the machine file, the point and the
   options only: `--system-spec` is refused; the machine file must be in canonical form
   (`--canonical-machine` prints that form of `--machine M` and exits); `--budgets FILE`
   gives requirements, one `<gadget or program> <field> <value>` per line, each checked
   against the derived contract after scheduling (derived above budget: refused) and read by
   nothing before; `--report FILE` writes what was derived as JSON, and for a refused compile
   the record a refused machine point keeps (`"status": "REFUSED"`, the refusal, the inputs' md5). *)

open Formalrv_compile

(* --report FILE on a refused compile: the record a refused machine point keeps
   (docs/design/PROGRAM_STAGE_FOLDERS.md, "Machine points"): the status, the refusal and the md5 of the
   machine and point inputs, as the report of a compile names them; no listing is written.  Only a
   refusal (`Sysc_ir.Refused`) writes it, never an unexpected exception. *)
let refusal_report (message : string) : unit =
  let args = Array.to_list Sys.argv in
  let get flag =
    let rec go = function f :: v :: _ when f = flag -> Some v | _ :: rest -> go rest | [] -> None in
    go args
  in
  match get "--report" with
  | None -> ()
  | Some path -> (
      let md5 p = try Some (Digest.to_hex (Digest.string (Artifact_io.read_file p))) with _ -> None in
      let str = function Some x -> "\"" ^ x ^ "\"" | None -> "null" in
      let escape s =
        let b = Buffer.create (String.length s + 8) in
        String.iter
          (fun c ->
            match c with
            | '"' -> Buffer.add_string b "\\\""
            | '\\' -> Buffer.add_string b "\\\\"
            | c when Char.code c < 0x20 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
            | c -> Buffer.add_char b c)
          s;
        Buffer.contents b
      in
      let doc =
        Printf.sprintf
          "{\"status\": \"REFUSED\", \"message\": \"%s\", \"machine_md5\": %s, \"point_md5\": %s}%s"
          (escape message)
          (str (Option.bind (get "--machine") md5))
          (str (Option.bind (get "--point") md5))
          (String.make 1 (Char.chr 10))
      in
      try
        let oc = open_out_bin path in
        output_string oc doc;
        close_out oc
      with Sys_error _ -> ())

let () =
  Printexc.record_backtrace (Sys.getenv_opt "SYSC_BACKTRACE" = Some "1");
  Compile_profile.gc_defaults ();
  try
    (match Compile_profile.heap_budget () with Ok () -> () | Error m -> raise (Sysc_ir.Refused m));
    Compile_profile.memprof_live ();
    let args = Array.to_list Sys.argv in
    let get flag =
      let rec go = function f :: v :: _ when f = flag -> Some v | _ :: rest -> go rest | [] -> None in
      go args
    in
    (* --canonical-machine: the canonical text of the machine input, and nothing else *)
    if List.mem "--canonical-machine" args then begin
      (match get "--machine" with
      | Some m ->
          let text = Artifact_io.read_file m in
          print_string
            (Machine_text.canonical_machine ~inputs:(Machine_text.machine_inputs text)
               (Sysc_machine.of_text text))
      | None -> failwith "--machine is required");
      exit 0
    end;
    let source =
      match List.filter (fun a -> Filename.check_suffix a ".qec") args with
      | [ s ] -> s
      | _ ->
          failwith "usage: qec_sys_staged input.qec --machine M --system-spec K -o out.sysprog [--dump DIR]"
    in
    let machine_path = match get "--machine" with Some m -> m | None -> failwith "--machine is required" in
    (* --opt a,b: optional passes, each off by default *)
    let opts =
      match get "--opt" with None -> [] | Some s -> List.filter (( <> ) "") (String.split_on_char ',' s)
    in
    let derive = List.mem "derive-contracts" opts in
    let spec_path =
      if not derive then
        match get "--system-spec" with Some s -> Some s | None -> failwith "--system-spec is required"
      else if get "--system-spec" <> None then
        failwith
          "`derive-contracts` derives every printed contract and schedules from the machine, the point and \
           the options only: --system-spec is not an input (requirements on the derived contracts: \
           --budgets)"
      else None
    in
    if get "--budgets" <> None && not derive then failwith "--budgets needs --opt derive-contracts";
    if derive && get "--limits" <> None then
      failwith
        "`derive-contracts`: there is no --limits; a requirement on a derived contract is a line of --budgets";
    let budgets =
      match get "--budgets" with
      | None -> []
      | Some path ->
          List.filter_map
            (fun line ->
              match List.filter (( <> ) "") (String.split_on_char ' ' (String.trim line)) with
              | [] -> None
              | [ name; field; value ] when int_of_string_opt value <> None ->
                  Some (name, field, int_of_string value)
              | _ ->
                  failwith
                    ("--budgets: a line is `<gadget or program> <field> <value>`, not: " ^ String.trim line))
            (String.split_on_char (Char.chr 10)
               (String.concat "" (String.split_on_char (Char.chr 13) (Artifact_io.read_file path))))
    in
    let target = match get "-o" with Some t -> t | None -> failwith "-o is required" in
    if not (Filename.check_suffix target ".sysprog") then failwith "output must be .sysprog";
    Canon_emit.enable ();
    (* R1 prints a `resource { ... }` census line that the .qec text reader
       refuses; it is descriptive metadata, not a statement, so it is dropped. *)
    let text =
      Artifact_io.read_file source |> String.split_on_char '\n'
      |> List.filter (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
      |> String.concat "\n"
    in
    (* `wide-powers`: a power beyond the native integers stays a power (IonQ's GCD constant 2^256 - K,
       read bit by bit; the VM evaluates it exactly), as under `seam-layer` *)
    if List.mem "seam-layer" opts || List.mem "wide-powers" opts then Gexpr.keep_wide_powers := true;
    let input = Qec_text_input.parse text in
    let machine_text = Artifact_io.read_file machine_path in
    let machine = Sysc_machine.of_text machine_text in
    let spec_text = match spec_path with Some path -> Artifact_io.read_file path | None -> "" in
    (* `derive-contracts`: the listing's machine member is the machine input byte for byte *)
    let lf text = String.concat "" (String.split_on_char (Char.chr 13) text) in
    let machine_inputs = Machine_text.machine_inputs machine_text in
    if derive && lf machine_text <> Machine_text.canonical_machine ~inputs:machine_inputs machine then begin
      Printf.eprintf
        "staged compilation refused: `derive-contracts` prints the machine input itself, which must be in \
         canonical form; the canonical text of %s is:%s%s"
        machine_path
        (String.make 1 (Char.chr 10))
        (Machine_text.canonical_machine ~inputs:machine_inputs machine);
      exit 1
    end;
    (* background: the VM's maintenance service; explicit: rounds on idle blocks during each
       extraction, for machines without that service; none: no maintenance *)
    let maintain =
      match get "--maintenance" with
      | None | Some "background" -> true
      | Some "none" -> false
      | Some "explicit" ->
          Expand_maintenance.explicit_maintenance := true;
          false
      | Some m -> failwith ("--maintenance must be background, explicit or none, not " ^ m)
    in
    let keep_ir = get "--dump" <> None || get "--lean-syscalls" <> None in
    (* --point FILE: a parameter point (`name=value` lines, the VM's execution inputs); the
       checks that only a point decides (the data register against the machine's qubits) are
       decided there.  Its `tSynth` table must be the certified words' |T> states: a synthesized
       rotation walks its word whatever the table declares (F83). *)
    (match get "--point" with
    | Some path -> (
        let entries =
          List.filter_map
            (fun l ->
              match String.split_on_char '=' (String.trim l) with
              | [ k; v ] -> Some (String.trim k, String.trim v)
              | _ -> None)
            (String.split_on_char (Char.chr 10) (Artifact_io.read_file path))
        in
        let given =
          List.filter_map (fun (k, v) -> Option.map (fun n -> (k, n)) (int_of_string_opt v)) entries
        in
        (* the values that the program itself states (`witness n=4`) belong to the point *)
        let stated =
          List.filter
            (fun (k, n) ->
              match List.assoc_opt k given with
              | None -> true
              | Some m when m = n -> false
              | Some m ->
                  raise
                    (Sysc_ir.Refused
                       (Printf.sprintf "the program states `%s=%d` (its `witness` line) and the point `%s=%d`"
                          k n k m)))
            input.Qec_ast.witness
        in
        Parameter_point.point := Some (given @ stated);
        Parameter_point.point_texts := entries;
        (* a table given entry by entry, `T=[a, b, ...]` (`set-bits`); a bounded table is not one *)
        Parameter_point.point_tables :=
          List.filter_map
            (fun (k, v) ->
              if String.length v >= 2 && v.[0] = '[' && v.[String.length v - 1] = ']' then
                let cells =
                  List.map
                    (fun c -> int_of_string_opt (String.trim c))
                    (String.split_on_char ',' (String.sub v 1 (String.length v - 2)))
                in
                if cells <> [] && List.for_all Option.is_some cells then
                  Some (k, Array.of_list (List.map Option.get cells))
                else None
              else None)
            entries;
        match List.assoc_opt "tSynth" entries with
        | Some v when String.length v >= 2 && v.[0] = '[' && v.[String.length v - 1] = ']' -> (
            let cells = String.split_on_char ',' (String.sub v 1 (String.length v - 2)) in
            let declared =
              Array.of_list
                (List.map
                   (fun c ->
                     match int_of_string_opt (String.trim c) with
                     | Some n -> n
                     | None ->
                         raise (Sysc_ir.Refused ("the point's tSynth has the entry `" ^ String.trim c ^ "`")))
                   cells)
            in
            match Rotation_synthesis.declared_t_mismatch declared with
            | None -> ()
            | Some (e, d, w) ->
                raise
                  (Sysc_ir.Refused
                     (Printf.sprintf
                        "the point declares tSynth[%d] = %d, but a rotation of depth %d walks its certified \
                         word, which requests %d |T> states: declare the words' counts (F83)"
                        e d e w)))
        | Some _ -> raise (Sysc_ir.Refused "the point's tSynth is not a table `[...]`")
        | None -> ())
    | None -> ());
    (* the inputs' digests: the key of the P6 checkpoints (SYSC_P6_CACHE) *)
    (let digest p = try Digest.to_hex (Digest.string (Artifact_io.read_file p)) with _ -> "-" in
     Checkpoints.inputs :=
       String.concat " "
         [
           digest source;
           Digest.to_hex (Digest.string machine_text);
           (match get "--point" with Some p -> digest p | None -> "-");
           (match get "--budgets" with Some p -> digest p | None -> "-");
           (match get "--maintenance" with Some m -> m | None -> "-");
         ]);
    let out =
      Sysc.compile ~maintain ~keep_ir ~opts ~budgets
        ~machine_inputs:(if derive then machine_inputs else [])
        ~machine ~spec_text input
    in
    (match get "--dump" with
    | Some dir ->
        Artifact_io.write_dumps dir
          (List.map
             (fun (d : Stage_trace.stage_dump) -> (d.Stage_trace.stage, d.Stage_trace.text))
             out.Compile_output.dumps)
    | None -> ());
    let text =
      Stage_trace.timed "P7 render" (fun () ->
          Sys_render.render ?layout:out.Compile_output.layout out.Compile_output.file)
    in
    (* keeps the target's form: a stage folder is rewritten as a folder, a file stays a file *)
    Artifact_io.write_file target text;
    List.iter (fun l -> Printf.printf "%s\n" l) out.Compile_output.report;
    (* --report FILE (`derive-contracts`): the inputs, the listing and every derived value *)
    (match (get "--report", out.Compile_output.contracts) with
    | Some path, Some c ->
        let md5 x = Digest.to_hex (Digest.string x) in
        let q x = "\"" ^ x ^ "\"" in
        let obj kvs = "{" ^ String.concat ", " (List.map (fun (k, v) -> q k ^ ": " ^ v) kvs) ^ "}" in
        let arr l = "[" ^ String.concat ", " l ^ "]" in
        let ints kvs = obj (List.map (fun (k, v) -> (k, string_of_int v)) kvs) in
        let file_md5 = function Some p -> q (md5 (Artifact_io.read_file p)) | None -> "null" in
        let nl = String.make 1 (Char.chr 10) in
        let doc =
          obj
            [
              ("options", arr (List.map q opts));
              ("maintenance", q (Option.value ~default:"background" (get "--maintenance")));
              ("qec_md5", q (md5 (Artifact_io.read_file source)));
              ("machine_md5", q (md5 machine_text));
              ("point_md5", file_md5 (get "--point"));
              ("budgets_md5", file_md5 (get "--budgets"));
              ("budgets_checked", string_of_int c.Compile_output.c_budgets);
              ("listing_md5", q (md5 text));
              ("program", ints c.Compile_output.c_program);
              ("unreached", arr (List.map q c.Compile_output.c_unreached));
              ( "capacity_fallback",
                arr
                  (List.map
                     (fun (u, sv, what) -> obj [ ("unit", q u); ("service", q sv); ("operation", q what) ])
                     c.Compile_output.c_fallback) );
              ("qubits_at_machine", arr (List.map (fun (u, _) -> q u) c.Compile_output.c_at_machine));
              ( "qubits_at_machine_why",
                obj (List.map (fun (u, why) -> (u, q why)) c.Compile_output.c_at_machine) );
              ("qubits_rule", q c.Compile_output.c_qubits_rule);
              ( "qubits_per_instance",
                obj (List.map (fun (u, _, w) -> (u, string_of_int w)) c.Compile_output.c_per_instance) );
              ( "required_machine_inputs",
                arr
                  (List.map
                     (fun b ->
                       q (String.concat " " (List.map String.trim (String.split_on_char (Char.chr 10) b))))
                     c.Compile_output.c_required_inputs) );
              ( "round_room",
                match c.Compile_output.c_round_room with Some r -> string_of_int r | None -> "null" );
              ( "root_precheck",
                obj
                  (List.map
                     (fun (sv, x, cap, exact, basis) ->
                       ( sv,
                         obj
                           [
                             ("program_plus_maintenance", string_of_int x);
                             ("capacity", string_of_int cap);
                             ("exact", if exact then "true" else "false");
                             ("made_of", q basis);
                           ] ))
                     c.Compile_output.c_root) );
              ( "contracts",
                "{" ^ nl
                ^ String.concat ("," ^ nl)
                    (List.map (fun (g, vs) -> "  " ^ q g ^ ": " ^ ints vs) c.Compile_output.c_gadgets)
                ^ nl ^ "}" );
            ]
        in
        let oc = open_out_bin path in
        output_string oc (doc ^ nl);
        close_out oc
    | _ -> ());
    (match get "--lean-syscalls" with
    | Some path ->
        let doc =
          Printf.sprintf "Translation validation of the system calls of `%s` (generated by qec_sys_staged)."
            (Filename.basename source)
        in
        let oc = open_out_bin path in
        output_string oc (Sysc_lean.export_file ~module_doc:doc out.Compile_output.vsc);
        close_out oc
    | None -> ());
    Printf.printf "Compiled %s -> %s (staged). VM admission and Lean certification are separate checks.\n"
      source target
  with
  | Sysc_ir.Refused m ->
      Printf.eprintf "staged compilation refused: %s\n" m;
      refusal_report m;
      exit 1
  | e ->
      (* SYSC_BACKTRACE=1: where an unexpected exception (a stack overflow) came from *)
      let trace = Printexc.get_backtrace () in
      Printf.eprintf "staged compilation refused: %s\n" (Refusal.message e);
      if Sys.getenv_opt "SYSC_BACKTRACE" = Some "1" then prerr_string trace;
      exit 1
